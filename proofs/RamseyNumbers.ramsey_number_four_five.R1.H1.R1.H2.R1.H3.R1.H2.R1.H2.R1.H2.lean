import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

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
  0x9ca194352f744258043c2d44200123a4207d39c0004108139a718009ba1682f05f626f7c004dd9bc8bd1bad695c618afce04aef7d2a8655a20026ecde5992b8c302f061382332554a41983285c0ba95d85b1c0b680c73be60500b168ad65ae5381f2429c63aa72ae49cc0e42a19f78e3fde29f89cebde74c41102215802850d426e22028000219052af9d20026f4e75ed3a220a0a10caba738001022144627f9d00010aa1e1169d95f88110a9fe738008871144c89e144a3e7300009d385d629c78e734cead58c1150b7ce5000608be3ae758e4452bac001375d1b9395c595d180013c28a144e4000ef270ce28871150f0a2132a3e71800072151654e20013782304e44ea701d06188687a142f610f384004dd95c61c18bbe8ce73968a4208210221c4513cb440003e07eb9a2184013d115688005988c9688405980026ecde0b417985ce0000b3d6884059e0026eacc5ad2b8184df001376574979312664dc9b,
  0x9cc0e42a2297e457504ac958c3c1eb800300f5e730390a8fc904ac79c43c0c00009bcfc9fa0885ec9c04188155cfc80004609c89c1d443442b496a0f87ae001eb98008c139692d41f0600004de9cc0e42a19f75841d0d2ca5ec825fa270106205573d7000ef1e39ce7580026f1809cc0e42a19f348898b02ca1da3a904bd77e88697b270106205571800013782304e9c289dde29c0743b4750e91d818621a9b78f390350d333abdde188610e7e216c287f2580442d57f6b45099822f8b6dd7180300002304542deb44004dd9bc0a2571d23a272d7195f5c8118274e144ea701d061886a6e722210d4bdde3bbc10c21cce8ed85b0a1d6160129152303f92ca2a04433b0500026f2d65a25381422188310e728900721517bb0044a2143504650b1104d828000230490a04ff394004de41cbdd7b09e44200110ce6072151131605880a0768280013766f05a08c13a70cae44ea71de02d074184768ea52f10d4dce4,
  0xb817483aa30b416c32a577cc0b0e58009bb37948a4b95c61497b0b20e0026ecde1ef2b8839807ba8bc2d1707b04bcc2ce07be300600009bb378039707b48b82e24b7bc9582d04d0caa54c00009bb378204ae062f782e05e4a2a54379700013766f232460f72570070108cc1884a312135ed222486194c298a52af7c838009bb37a5703305a88dec22200e0242d05b4aa9703105c52c1041fa3044e1107b8009bb3785f0c31884ba573df4aa621294667ba1702e8650cc0c0c302f616c712b85b40639df300905939e71a3807cf9414107396748e88f7301399eb84644e5c172ad91f80a0004dd9bd3842304e074a6d4e443778f1e570680c23b46999d9c82917bc540f421c431702cacfdc80a82e00026e9822f92b9c8bae2ca59052368148000af8f75ca3dc004439cc884232e55b23b9eb80007215113bf208c82563980000600afbd720f3982304e5a4b507c10700067c1c854758fc883a0958841c003d7,
  0x138f5def45488221cc289e8c00f41f4445771b20886a0c2ca4700df1b066a70b1c6485327515f2c05390721e778f10e70ed3a2ea4939257126f0ddc6124e0026eba995cd29c9164752000dd9c0250ea5c838914cea4003d279874675000426869e73bf39f3840009e0caf95e6bdc43a86909adb0791103525f0c2ca4700df1b0f39df9cf8c0001e62e33a2f700015f41c879f5bdc06f1b11d861078c0994c110d43806f8d82c0c99de14c1daf35e71d1426b91e6800450ab81e4540009bd368897bc001f4beb576a781303c0dc915f00230d539e169607a03806f8d8758ef0cf0ed79af38e8ae44269b5378897b80026ecde13a270338680d4175ed4ae52a748e882f5c91090eadb1f03f1e2ae77a0679e8000788eede18e97b40013b278114f5c0015f2bab79729da75c000e58070108f921a4809472c004dd9bd39d1724295c170e58310948dd1f00905692d2b2580c472c004dd9bc9492505a45c0026ecde,
  0x2be58165109001394760009bc2797b8874fe221fda6f07811904c4488a7781cac418e000484688824c00a89e04c869098d907811a222bb0d40dd2faae0c2ea504b2918e37c6c3ce3beb196390c02a001692d93a2364002d65c6744130009ba878afce195c054130d978c614751053a48956203c02a00270826758f186a1d27883640019d1a4b91e21d104c0026ea1395c054c2a25078119132ae2c08256501500137670ba995c97c354426040f02a01518437cc4bda5b6744af0ec212f01e10e102a0026ec600ceeb013015778f22572db1b2348cf19d4ba738769cd066606733ce8cc80c71a071c10b5ed1603a3160db1b28ae0540016f2fa605d018100083910bd79c2000af0ec783180000616523806f8d89c2ea4004de832ea54288410a21d5fa8500024048c4110ea3e1407d0c2a701baae44e0f1d48009bb3782084095c61c189070b416df32558cc024988650cd19d2c3e94aec6c4a09b0564c27307e,
  0x10b105e700001001df4aca0013766f05b0c0a452505d3960026ecde3960565700701036093a4b4ac1683125804e8d4c383162cfa42e8150013754b85d0cb1a1f6235058b2a1d890138c022186a0a8fb51a8009bcb1c4f09f8d506a158461021aa322ca00137a0c88110d0703542b8d62301e3f858e00103a9707ca85148640740dd2029e0781b91c8e01208d61da3500137a0cc2810a8e4004de13c3817a88146a0011ca3507881c004dd0b40f863a9f18e0026ecde0b817a5729762c61c938009bb3782d860496360004dd9bc8b82e05d24e8dc049314ac92c310650b416d2c31b8cc95c1623807ca15f289b128054638e08831a01e04613c4c2212bb0d40dd2faae44c1843f2f32120990d0d802a001fc3fb110380004425761a8270374beab830a09652430700df1b03f0aebce58e77c6c000592b94ef10c00137a7289c5ee2153f8887f69bc1e046889398350396008988482641286d631d118e31c004e9,
  0xb8175488f70003dc1418001001d18243466128600009bb379eea2e4648be5705a0bc10418a960c819926a530ce0a0004dd0503025702f0606180a82d067180e5a2e0b8175fc01500002003a2b8c00026ecde20eb2a5705a4aa948310657e895c04c697d88d0151877f10f84fc570880f14e2bb0c2251e73f8000f851d06a07b10a2b8009bcf5d7bc1c0013791b3f89ca2717b88710c9fde241a44eff41f3f80001101e29c0c2b260f06a8d7110ae046590b9ce741a0013797b2f713cbd8004de830f384386151ca703e8447e6fe0004de1022420c2360008d11b0444680026ecde4569611446795c0ac1e044538185e725f7d426c4a06a07d1ad5daa11383b0482f78882142327f7fe221fa07d8d24c5fc187788b24b02de5ca769fa00041a8450dbc47880016fac939ab24003f8834b79729da7f00026f211436b51e61da184f498e0d1834000b02c41d47356ead5422fe0002c4592845620009bd09a0c087,
  0x811183ea477fe7841584549d190370e24028bc948009bc330f40f532c5c8eba1a2b856e753cc3347498c2e61c438cb1c4c7704a86e393252388004dd35469e5737c2cc5c8001292e4df5bd8af2520026f2043dac2cf40009bc7a119b1d618758eb8c85d0b9de30f23ae0016dada2c68cc004de28637185b1c3da320f41d63a4f28f400078eba1738f23d00026f232638c4ca618c654658004de32cc318e98c1ac531950f5000644f89f2464c4cc632a198530f421a1eb3a8cb0cc0007a0eb2da75e77cf40005d0b9cefa1b7a47a0004dd434570ad89013826c3705c0ba1142104304009413b29772eda572a348e9082d8780e83d4b18ff05c0fd89ae679eae075a0d13c7a1781242547b1c08a715f171ce1721ea000f41792e4e98f40009bb12dcdcae2c87a0001e843c785741e1000511953143188c8004dd4007b02d05e0bec4d178004fca104418000110a1f09613e26d468960013765703305b1824f22e,
  0x380d8c810009ba446571646dedc8dd900001378791436393806494c194634c63a65d278dd9bba898408801c0376d89b2b9016a3c8004dd222442571652c8dd9a49c074c0026ecde0e81957405d2b8168200385d32b868c6a064e6e20c688941e8e016c67ad2492ae9001374d3b7395c595cd8009ba698b8c4a2b80026f30c63a634c60c9194530a3a7a652794f195c408f55e33d61e43c8003b3774ee08127a00027a72c3e4ee0004b4e58888fc004de824bd83f2200013783f8878248180007412c4a603a1f80a9e82008740ca391f82a2520003e89a132bc10f8009bc58e2008d1429dd4143f10c2041546b888f795b24e1321b96028b4a856ccb20640ac75030003227c8f8990464c4cc69ee64cdecad94b44075cad8006f652ceb95b43ef59ea1d642cec4ad8005d0759d83af3bedec003b776a77d740003a4759e528d000ee5db2163ae0004f89e88858c0009c1211b62018013e2517b09e8891ac43af0,
  0x1bd12ddb3af1fc3e5d99e77a8f2cf88e63a6c74730009bb3784a2000e32ba0283148cfb2342965341d0b91db1381f622ba62e26ece39c27f0664c6b7c676c34d81e50010fa1fc40142284004de827048409db0007ec4428128912ddb3b51f4411d799020c32864a7a7a4794650009bcc74edbb3768418830003b4779d9c4b0002204582b0549ca3687e8120026ecde0b40ac1524c95c9863687e79e9c9fc3a62cc591a1c050006ece39c27acfe0004de666c69990ce666001021fb70ef58001f740080d933d500022045a7279e0026f3a637671ce1387328645be31a2e27ed9d171000ce19e9b874c000949bb38ecedaf1256cc0026eb9b95c599b1000670cf4b59256924a4001de76aebc7d8fb001378330654984a5f73ec8d20ad032474ef026360404411144309c0fcf7a08a3f87c238352bb49a1b8791913e47bd93947298ca4c610062050d749bb380409b03643fe2b59b8f2000ce19fb6616aba4001bb,
  0x7fe7841584549d190370f21ec7b4c61ec198c60cb31b1ea3206e28d1f5128881656ec200001b337c6bdbd0fa00137985b133e23d8004de40050d8d8cc1e40026ecde1e494d5186708093437064532284730f630101e3489013625234096576a004408b8131b040111354d6daf1b61000007d366101115d31bb38ecedaf125100001e7c6a81e2007d4101f4001d31bb254ced9c9b81f4000b93a637671ce133b6f86c07c80013e2790346c88c24c7b000666634ccb101cc001020e61271a01540812880202893001378ed87d82e24c4082a0570220f87e1260026ebec95c3e545c083f6220499435025107f0de896ed8b8bb52cc69cd51651ec3e8823548b4ebdd20b23205d5ba093000ba6249bb2e20026ebf895cba4b31a7354d4daabd61643f8004dd3b62510007e3cb2ba229943e85c4b31a7354e1cdd9b66a63e4004de332654f2c082860a9f64683b61f60ba8b3f622049a81288399fc1725d2398004de,
  0x73ce90ba097001374308044befaa5706a07c0de16aa175c918b1c4508e2703f3547bd3850f35343a444759a52cab91a49da42c4a9d1b9e7442d1c800043a84d6da1d00094c9517d2dec41a9b53000578ed1d55b2d50002de5c0578af00066ecf0df0b216ae41c9a166a60010bba08942e8ffb9f89c87588000114220df28f000cfd9eb3816a94c0004008cfe4700881204122121e41c580e39e71d68283e94448c000e144a37c85cf380033c675dc1c70005f4be3923840019bb3a36c6f8004dd2232b8b296468cd245b8b62fae89d03951d63ac0020a0fa510d39928985f59d33736c6bc004de07815113aa1886c701baf6298a7043c4c0dca3cb797d2553907933767c2d0d38009ba446571652c8e59ca97c168d68a20001b20990990400087910c531e400220c43138370004dd9bc92d48cae0129111b83d07e0f8403e68cc9543a0650cc2592b89c121102368941366023596313c8197b21f080bc223247,
  0x3804a5a49110700001c1292546ed090a72e8c419b8380013766f1a6224694888870e21d43a0650b41002083806e0100400995cd252c257062594dd82b04702dcf3469cce81c91fc174e89c2838001379f28e3636520a2b2e652668ef8003e4640c8b241c60004ba532504a8dd9c04242bcba33770e7f19d92568c6b5c61df71e866270e33fed944b80089ae4471a1989ce300038770a7f5c38007507f19db3a24ad18d6b8d3bee3dc6212424001c6b91424e34004de3f67f0f831c3f8001b0363332ea0004dd34c448d291195cd24b292a376701a339274482d0b39e12e295c9ba042a25c00195332635b5ba2000748e739473c001dac52322e4c0009742a8697189700082d063a84160005797442cd687e392000654feb7c1f80026ecde10625c330650b81742d04608ea55d5cae5c60ec7e03187d109d406a15e5d10b3d66b47fcccb2612e001bab853e0858001d142c25c4487e728e89a19ce174e7c74a13,
  0x8d511636405058ce59b25e36501c00443570af202b3966c5d203800392718d73386e26de028009ba6a4d437195c591ff8009bcf50cab22642c5867be50013798cb2c322f500044488c281b0800283130e49c46c2ed0a0800406325003396dc5adda0009ba6a4d44ae2c8599a49c936ae89881f7400db9c08c975600100a003d8dc5c60009bcc65961f06200010721e414e55278004da9bc442460002383e0944e08d40043b8790f4510a20013766f05c0bab2934a4f95c0c43305a4b08d413a120013766f22e95c1702e8380628dc048d84969582d49e0ca18a332574b00b11c4e707ca141d0377ca2504d8dc8cafe44f06e1110712f8870d50b4404e62c61f84e3de08e9c4823ae9c2879a98eb174000230e07f2410480882bf00d230800013766f0800b416e4f2558ccf983286201295d2c3e98ce0a84a09b9ce0e46e27783821dc829e06e8e23623b9c61001e07e138f78b1c110d4f54ef8979c28781c16c,
  0xc46dd2f43b13e27a1e06f0d09814d25b4b409c1e02c81e368002351369793287e1389c53a40013009c1bc6c7dcfc01625e0011162189e4ca000378684c096d2d3e004e0b01e28181e22d2f00081519c3786d53e0f851235120271382868871141387d1189ed4088636e0026ecde4ac1bc36a9f4ca0f9f283d1448d46d40a4022404e3fc4e0a18f6027481134d49a57fe6a0729b76e41fdf7c6c5031ac4646a88a0b0e4a5e6b06d46d0008d26dc893596ba5d0db80080f05e219b71ca80a02c6b89a0003f87d8164ad9e3352eb05c0033966c5d2038009bc268434177de00234c4335c719b91c97defc4161b70008004dc07512aed44027479020f607e0fb03a36c138985d0db96b6dc368fbb7166c7186d000670ce4941c66b7130004dd3526a08935b7ff2b8ba16b2cadb9b48cb8260010027148c220479f74d5112350848d80b1f725e75694ce49c436aed1c0c08000805b08901381b5231ec7ff01c4f07f,
  0x84108540bf70fa1a8442be8c88d88f8009ba96a2d25d0881304a09b0b819540c6b7ee22c4406a7c2a66320591210e95f4b70fb2e2104b98b8ce19e9ab24a48c8fb717147ac260000fa6ece00740d406e3e809676e3e0e925246769c538e3ec7ac569ab6dd1700042684821e2d0009bb37a4805292214c20a2d52c0a8318660c8cce4a493924c1dfe308612215fe000136fde35a707f800183c2410ec1c000940fca04458886088d842c1e4a6724dab364e00026e9a695c59cb537c4bc0012d42612826e00a5a0013793306452c1581f84144e8a5518440ca8c1eda570c20a928a5a8d90982c8941370051fabb04a1a91b09c83e96c0008710b0904a09b5769680043e46c2157f46c0d41651f886106a11288009bb2725749a92f261090009bb26e4ecae93325e4c1b700137641c841b40026e81595d26e4bc989332747b8ba00e0206c0da4908f92184a1740026ecde42492928cae0b527830a97072100188da,
  0x9069f8004de85e2497baf513921000085103074492463001f44fab488c2203526104aa2c3e25337c702418004fc21440c1d124918c046a84a1f04f89c4a70b09533667c5d93f00087e1854e86a5ff07446886569074004de85e24a12af71389f80008c13c2493f0920013794a31a33f170004dd9bc170304ae4b801515832068a48300009bb3782d05e521080004dd9bc88e31bd895c024038050b416e4f25c7ba888db85c0ba9681a25d25e848c398b3100800e25e458131fe0009bc9992d86403ca592b8410caa512e8009bc14c2b29452c1892d0009bb379fe1305292b83106596ca592b85607e0a82643e9ca8d842a7f11abfc3546b10c20e1228724648430c3f0b30e95687c37c49a5b91e970ced9a4b915ae3dc71da0980019b3393644980011e24c5ccbfb8a676df05e0bc0006cc90b362420026f3db6061103e3f32460026f04c0c2f6c2211f84827c43c6b7eea083507d1111915f0810980004a09b,
  0x95c1a98007d162698869a52d45a459c568bc845bd0009bc89829a940c41954b2950a016024a3801e909338186f4f8e17c2913e0284a00a0013784809c5ee230502b07c6001bd3e31202155b37a0010a4430874e8b003ebe30013744d8940152b84e09010aac04588879f0ac353000fa2c4d310d34a5a8b48b38bc8350da119bede80020e43ce79680b300094ce01bb6742c4004de8529d144c2a0fa1fc4f07e0d50b14c8616527b89d135638500d180a4a6700c1b3c66ecf85a80a001374d310d34a1d02e81901401001cae8529d0b51690fa2c545b5a7142f859b75014000e01166b8de88d8d1700dfc588b1000da1b93691a22d9b7a8b001378618df6367b8004dd9bc96a570343108ad1600525e0341025c4529982e8648d0a598e05107f171128650892104288183a9f8c009248c434b396a34a4404f87d6d293d5a1ee8b622241c2551607812be383e1b8354460a200104a1b434b22418004fc079f186e,
  0x852c044f07d7ec980004de639172150009bc4b402a698ce8d4090131368b4072670c8a59300580d109614b0113c1f5fb2600013784e3035e627842bf65681f4443d26f494e23120376cea128009ba698869a56d12b85f16a2d2f11be45e14a93de90004a64819d33c378de8004dd9bc971494ae00a0c915a7e0013766f0650bb2b94a8430a416515c6800ade89789090899d14b1c10a1401f99c45889422a7e83a698869a52205a923180166da6418be8b6f498dcea14c7446ac5e9be834ce00001e071f42620c2de800043092895140050860026ecde01a02915a2c00a14d2e2940ba18832a9652a1402ca2901e071f42620c2028004dd9bd2b81918a5241740500525b19c4a09b6f4a51348530a40611680a0013783106552aa5829059092dea14a745121f44f07e0fe05e0fc2c48e0892128c0a02215a37a001374483e31381740308556022c4441f48e03d212670a0de9bd00003004e1641f001375fbc6b,
  0x920340b2620c2fa94c80f0d40061ec2e10e216148010013766f09413617402001512f8d2846b95c2404e0850c21415842d11022d55c2b0a6060a59a621e144b490d2d5008610d26ea6703eb1c3663cd453593464ac5cc618be3d10da11738004000f3216415e38f300116e2f21b3380009325330614c004dd9bca518ca6995c14c2948f520a564880d01c0953386452c9842c42a33e1a06132b4c4144fc81f9290ba49c9260221440c3d56622045b7a5082180f8009ba69887cae6f85a8288001369802881203e671f501f0008b51301252000214b010fa26557a600013784809c124918c02f30fe1f53f8887a4de8ce00084b0a58089e0fafd8288009bb3783029095c16e4f1b725862c28a7e8cc174052604564be16062338a58050009bb3782ea940a68b0072670c8a5a1542c0013766f04352b2b832832314a5029a6044c894072670c8a5a1505818430c97a3863319d34a3533267c4db270d09880fc25,
  0x318dec2230b72780480700a6dd0925c7ba888c392f3166202e05d0689692f050014194311304ae0a80f01b4b608007c2410c21dfb87d51d2d64784c0020026ecde446f75ec2555292b8048050b696a5ac8f0a40d12e2227f88900501b0a00026f29607e1054a0654ae0a80f01b4b603d8e05087c26e3580d0d47bd9300f0002727423610a0353f8861067cd8012350e1a830bf10b30e95687c24c478b99842fecd1be9b23663359bb8503e7ad0c20841eef82800071ce3ced01f00003e1f09b1291ac06aae802a043507e08822045a6123f0e55f13d0c2f88d23253ec07d9eb3824a5e8db17870cdf45580f0006ece00bc70ace4bc01f0002704088501b3a043083136c009186187e164d22ad0f8498b99842fedf4078007ef1ac3e06a8031902200d0013766f05d45808114a6707e1914b00a0013766f00400602a570078c00d0192920b8175ecc670b7278db92c25c62cc501f0c41954b31b52a16021852,
  0x4cca8647840922070102240360a89fa775071b21342d096f901a8487c21a197b1b3e066c263f3120c1249493928698d2967222df5a317b0140026e87d612c12574834e06988816722315508a108ba1300040155e1f01a8009bca582b04107ea51508654ae06c1501e4ee02a2d06153811113be10401aa3580a001374050201812b91d0250889913086e0d51b2220961202701a9a634a440b39116e22fdbe0a36e613137a463e0d14281b341ce796839f59a404050000986082885241a86caeba10980016f2e53b41480020a41ce596110a0a20027521b5bcb94ed050000131be8cd0980002607d6aed7cd984c00120c59cea0980026ecde01a19c2482e0845ccbf824033356302298c46100305b93ccfdbeb354b8919331b716e690d11760b8191fa92f638e2066835000cd99f17605c000c233f66a2dcd901f01e0003e87c24c94cc21206780340000d506fdc4807d87caf84400a0013766f4ae0600d417420,
  0x3e0c158309011821611bfd03a2fc004de4b004c13a690caa542b8491791ac353e28c82fcb0ad35ae84c5e0005a4f31098bf0012cc4d89d122bfc5f8ab84e5851c8bc0013766f3db95c184410660c89a549b3291e0924a4910a124e4909b106c11848851040026ecde4b0044098274d21403289b10427441a955ff09c2b8494722155802c1192c5394b20f82f05f9611040026e90f224699be0d20012cc932d82284890e45517e0026e8ab95c846599692251785e0005a4b50ea8ab0013794f8644b0044098274d21954a857092135138160ce8c1ed8a30dc21843a0e87a1402a29b15673565ace2a228c002c13a254562ace3aa2ac000968761402a4430fc2713a0a300020841ab512c0006c8262a819c0025324c2e495b3c0b200200bf70f8140004de068fb027a2c04e0912c2690cc130004de452a84088644b00d0004dd9bcf76570340666211192f012015f64694444c04308730e028318660c89554a332,
  0x95c0280380825c88c1883331288a5792d0992c0c50a309413c4108710c06824a580cc18d2b43d02415d1200a0013780881304e9a635bf70d41943ea950ae1255a43d0c2f6c0b46410309d460880920026ecde1792b92c0640cc18d2b29366523c0949144815c2499d5691b22301a86424213888609088fb1fd64acb89e01a0000680b01d46a99c988d2048fdc3e87e61222c442538446d4e489066c068004dd9bc18deda310a12b83405803409197b1b8d88d5338cd3e0304358906092483ec9392843cd316934adf5a311d0340026e86b0d01702d863010895f9b2e95c9a43e87e024c1184bfe118162118bf8d84f0879a62d25a0d2b7d6f82a9278ab4228422e86b000499299c917e0026f01102609e35bf74d21403e87c0d41940b2b252a1263209084ea30440bc0013766f43b8d24c46908202c8d558c36962186594b317819832269526cc997024046a40ce8570922fc3446412109d830881040026f31b,
  0x1041ac2b03d7dca84519010d31012ba6511006c2004e7fa2055f2ac0fa140004dd11a224450cd51d2b95f4818fd2023f901001374d34ae2ca59db98f40012099e33a378334004de0560a9f7259082195518aa000190330634cca855182007a0f82022d8d80a82c0009bcc702803c0ac0f54d3ee1460ac3486a0b095c0d81e474082168617c90842708e7fa140004de4aacc8a00a30013792b81b4ee8ea228200fca0d568890b00026f082538160308405461952b81b05428c0f46c4ee1a82803e88408040a274ff069e20500013782c0a345a95c100654549541f8257dc1600001b03c984280250422e8518009bc11035858080139518690d495e2101b054205fe882001379f0a9a0361052baa30ca1ac004de0aefb820aa30d21252b82a0b00026f02b092955991400ae0026f0690d495e214440363b0248009bb37a31bd893c1682d9b70140691180900a01d2e00a00137657033062a5c0d0009bb3782e05d,
  0x1378328664ae9600d82a4501202229c0c297de706a46a26e2146b0923b042a361380b92992a0900026ecde8d2f99f64ae10c21cc40062600ce3389e18a190330634cca8551a5507a0fa3602b05407482a3444c0648280008210120a2d0880651e9050013792c02b2164280da570caa8d2ab1904a4d88294044c314613271e81a1949f91be94cbf16f6eedccd80c50013791410a0901107a226538308108250c2c712b25f7d50982b86a07c8d423442564234443f28041f4850009bb37a571871e84280da570caa8d2ab190800949b10528103c62b270d0ca4fc8df4a65f8b7b776e66c0858004501202229c0c297df542607c8d550abb4a68d84e27f24c220950b937cfdc3e90a0013766f00501201d174697cd2b82e05d10c21c7b8337d86dd4898830c4c09785020295c32aa3664414322665420801ea260a00026f31c14667df710500006c0f2342020026ecde0b02a98e4ae30e3d02845a5041854e044,
  0x42a852b2420ca95c0da287e4054230494be1854e329606660f713913c58c84b1b04c31904a1a218ef1df8ee0900026ecde95c61c242a34aa1001182445a120004dd9bc1952bcae03608d144e348f39c1f47d042a8635bf70d497c30a9c652c0ccc1ee10e2783eb27506120440c61ce2c4d316534a445458480001f84e2ae0ac0026ec118d6fdd41cae07c1a83f088116a852fce30c29094e3296066603eb2757c2c49ec8334c594d2cea6e693c528480013766f4ae31042c222260781581e90a44aa840d8644ae9614d8650561a151a55632ca647940922c70610df3f23d24a493924c0442a8311894cbf16f6eedccd8044001378122560ca198242576369607a11122406c108c2450fd18e0442723454e383712cb8db0440013766f1312612b8c38f4090a8d2ab190821024782304925248a5745b24e4903c07a429508644b0a68159400d0c71949f91bec0442a8311894cbf16f6eedccd810b00027c4b10a,
  0x49727a571b730c414988448d08ad1b0850660c4c4c661384243206653e95427824458110004de4b0c7084a55634500848009bb37832cae4ae0b0242a14520d010a3844c0f068a2550605c460ee12822155ab50fa2f830a63162698b416534a3c9b48261b232104a1b1fadd9631c03a2e5c848009bb37a168b195c1a8b416534aa6db49a417cc958d93717c0011caff0c21a9318ee0002184b0d10001281f29c7d0184240009bb3780313095c11019831313198240640cca7d2a83d048898220009bc9618e0e70561951c25707c06c11aa146a8941e2260429094281508c26c2b8564befc830a9c652c0ccc13913c58c84b1b04c31904a1a218ef1df8ee0900026f4670891984d8940900f01ea2854206c322574b019415a551cea8c120c21861506e29a10e278342834ea1f580c831a2110004de146c7073800788f710f20a590344004de0ac120332a34aa08c1222d44c100240009bc960158484708981f024,
  0x4aebdc1608c9ca9d80b85e0013789802b0b0194342681ce97c61b192804d99385a0013792baf75ec06e20ce50b00026ecde8d2f9a0cbec95c0ccc407b13e278031300561412e2f75e6314328610d01fd2aa5f4d80600c0009bb378028094b92b8283e68d21702e8331eefb1489b730c4bc980540c819950a6607a081130580fefdc4d89a5e8150004de5ecc720d8651461500009d0fc1584e26a07a225560500013766f05a0bc17e5724b522014048070620cd1b84f0013766f0500892b8044600340cc1885c0ba13125bec8d12784288136e618c484e0c81994fa5609e0911304e0013792c31c04e5091603c07a89550a2902c19c1104e632958a004e0001946884e5070ec4688c1dd0f04404d556a703e86157b0b42a06a536138004dd1383b868cae128a0c46088556ad43ea1e41c829de0c878e568e92c33aca6c2a23e80c13a350be0c298c589682ca3c8270009bc1100d252456018220009bb3782e05d,
  0x2beee00c0009c73991c04607c0dcc9be0542a703535475c18616a2143c084401601c07bc40c4238e649dd3b81da4e5d99da3aaebcf81e72883ac3e81600091e738370740854e0dc0c221d2fc2d0d4028004dd9bc02a5702f09e06003c60010360188330341382e05d83292c264687d9278211b74b06189718963805a1d89e5ea1952b31a28001c000941380580b0009bc188322565421081e84200137a0db1c04e8b01e22502c9d8462f70ca9598c94002c0026e81895c360028093960c419a370300026ecde09d2ba0c0540681702ea4b8332784a1b730c0600c0000348b9158060680026f0180c61892b05000cfa5f601a0480d11603d0300026f0504a41915083d07c109f605a0a00001182445a89821040546108004dd8d2f9a5709e066fa81582a4fa168004dd9bc9600c4ae26216803013022fa52aa29066068328484ae0b00c0009bb379290505e72b83085a7d31a0c485e6381958d256280168004de,
  0x7b8b95049d1030f287e82f00137873b1c28e050004dd9bd2ba4b98693126401aa34aa0e4120231b895c4f0873e49d54187d1100511c0375381a14d83c08d03c0180008103c2399207aa6950a450d0a79808373e28ed9498c02835c6f00866428cca82f414879dfbc12aa050004dd5c6744ac82f34c44a2b02f00094e2717d16ece8178000291f4110097d4374fa0df02d3a8ad20a43c0bcec1e95b4050004dd7a72b8e8959772500ae4502c85b22502f000ef9dc1d30300010da1a412f01e11591fab6c0b000010cc89b1957b88290f3c177e5540a00043686904bc10100026f0654ae08c0d80a0723704f08702c7c84e07e0071095d86a06ea6d1c04603000c004dd0786481e8230280200100336f2b94da3b5428b87b86a06e64d810616a8eba1696041c87810b53770ee81c16534a4488893928a3b5cb3957062d0018002c6125542bb36ea6d2f83106e64030c1164e0850194c28e77d2303865225c9c960,
  0x4be0dc1f06a53f0b5d702148c2415d8476a8838b00500988782f85a0a885dda9fb3ce3ac178003a2769e185f000150a21c23cecdcfd9b6892168002e49cc8742a00031a675e6ce60a0000751cd766ec8cf04c001378dbb1c28e13027021070918482bb06efa91c0619c680d8d948272ca41c0008231ac1b86a53897c3084e0013742383d36f2b94d23b5423dc35037538eb830b5485a8390f0212c0531c83b8272ecce6bbc31af1d0b84234c594d2b9e098001a99a70840003e87e9cd38c232385340f81b86a542a71d706e6a90b510a0a43c084b00e0103108a21c73ce708d39fb678cddb18b205e0026f255546050128230728012b8dc63221c4f204280635418334ea7d02399e07a1f54d2a105e1a09832b53cc046e8377888e02024502d3a90520e780eece881600137417cae93325e4c02f0010460783708ca714d068066000cf04707aa6950868656a79808df06ef111d93605e829073bd77674c17800
]

private def stream0_1 : List Nat := [
  0x2c0878a701605e614c4bac778c70720d34143a8769cd0706049cc582346ada501600137417cae342ee09c9a0099399a996534a5a1ca82f0013766f31c95c531dc139098ef0c6bc742e108b29688a60bc004dd3de64a571867704e5d99da3aaebcf80169cc71cf39a01d66bc0b0006a61f875816001378118244ae1a14d83c08d03c0a8009bb37a33cae12826c018160ca95c1181b0140e46e27710e0bc9893030a1402702102a150f73290c31b12f837092aec2009018e00c004de07239e5a3e61b8c70010870a81863625f06e15d5d84012031c2a0009bc0e594a9e2720dd8da3840738c2a0009bc11c1ea3b53ea6c1b86a53c185aa3ae85a838b021e29c0840a850400308f731b7b41502f9d233a101e33c51c084ce6adb210f45e10e10a0002733d00a80026f31c778eb0a620a1d43b469a460706749c8540be140004de636b45018a49cc0e0004dd9bd2ba4bc989320bc1c200408c6ca28d41beca430c6c,
  0x7a8c686f016000664c69950a901cd71b16d0dacb6855001374d34ae2c8595b40540011ca23850000ca59819a09c000f899165acc09f04c0013766f07a10e2781580981e9d5550460801f64ba3c532ad180c9802805902200632cb8ce9361ba3859493028d2653d1ea3b2ec16e16102c0019999d27c63417838084058983296606680b0009ba2144087902ca964cc97930058001d83a6b48210004208696b0380000580b00041c879053bc05e0000b20d05eee0723b93a87416b2d85a4f047c1033eaed9e599a02c000f50ef5b60bc003bd3a0f216d8e43b2ee00b0003e27c8c8b300280026ecde4b12b8158030621211c29f06e0e94e0dc0c221c434e48502500a0164aa1940525703600c004de04695c340654bea6c178144088018c94026cc9c0a0003267c8c832564e800a033105e0026ecde02a9a25706505a95dd701b4be1aa168211740595d89018e058004dd9bc1b82385503409c702682092b84820e,
  0x538372730610f53904323943c5391095f1281ed1f00a02e1ec0004654ca6c3542d042580518e02d0594b201772afe4e68880f6b556fa110f60012992625428c003957405b04f80076aebceb09a000744ed2d51000026e87b10025e573ac78e614e71e72d0594b23950f60026f1a0400c6c4b8009bc634ce99e63ab45de8d31d43b452080001374c999295c619dd1c73ce3b4b41652c8e543d80004c1490d87a001378120234ae05832a9c0d01c1802ff1362782f87954486c1d0265365681e2e17da744ed1de5aa058000522b4b75711da0f20001c8150be0002683747091411016001378018630c495832024046a7d2b83d07cfa15103902d19c2529c0d015620b0810c1f44ca75006000428815fc1540009b1291ac0b0680b41302ab337a88000b000882aec4f04a81ea642305a0002144e08186411a0788c13cad15e0550aa000c8b2466032c2b8009bc0194e04a02d1044084c138ae022c0f118fe82ab17,
  0x15e2edac0e10013766f05c0cafa52b84d0593986b8009bc2504d87b570c0c1e045190be8460881969543ac4488c1a439afd0f60026f09e0f63214b840196954310755f62206b82c7d01cd5081407b11034aec1c0c28fa9946221ec001ed3187b197320328380002532304719a0df00104008c0449c0f439c461ae0001181382032c004dd0b8191f4aa1094320004dd9bd1b6570130229543d81a52efa4204450d30cc1e0a418e660c60c8059044619652c8598d43686d24d1023270f60026ea4581eaa0628c32ca590d43691900026f3156304d0638004082dd002fb6421c4ca32e18a00203a5325430c004dd2da5ba573342ca308004dd35070cdd33b17c000fa204400c845b8003207c98f327268290004dd0ca171f4a6509a1ec004dd9bc8ba5705c0ba92c01be98d00c44809c10a1ec1e83e0941214e02c0c295c328684aaa8a192fe0481184dbfa81e22c018009bca7c3225802c9a432a570588e01b83a,
  0x202f8612720f8030b211204ed58ba175052630c6b740180026f3696143406a1f532adc1c30b0052000de9776ba09c001f13e6ca98a18c0200026ecde97e0ec138100520301624a49693203cae9741bc9592a0601106bb15614630060003207cd8f0cf182d9c6b8009bc2186b8c8034ade05c0c08e08809a550c41d5274460e6088004dd9bd2ea36cae0260452a8d752e06a4304056f02df4847058915f386914831cc61983343787388c1323b57c8ea25a6549a1fa1eec9ca50d70003bc753640f85b97536a1c23dc001c837ed94778009bb37a5d31695c7e07516521c591b40ed00101c95914678d44ba8ea0013766f0de07f03d548c392e7e03e49862c49d3948932a4d24cc8864f21ca52f95d43847216d2dcdb4738001c8eddda9cf1e313c720003c473a27a0d418f01db0d51c8000b61ad6ca384004dd3512ea5710e2c8595b43691a86549a0de6d4c9cdf8e86ea298709f55f2721abb5515e37800372,
  0x1374f81f23201d65732763cc90c30d32042a4004dd9bd22810cae4b01c54f8c591638c071642cc6a0b2b426d25d0ba98c31add0070009ba94ce011c3880387c3762da3099ac8c153235c548e75049c6200e000664fe9ff64e3e0004dd01c0087c3376792b803c8c2e85ace2c8d91cea0c29276de310070009ba224454ae5183e0b21a968cd248e0fd00094ce011c6743e0004de4ae1d9f42f979e2280ea881ce0026f06a0d858d7da570782281623b51005c6b8004cb1b6218760d8044098877d0be41608879ea303e8b00013766f09c10b2ea36c4395c044098864aa11034876536089f42f907831c1608c90e630cc40f48b220cd07b2ca438b21a96d07d49a36f64e525b912a16cde0fa4671ce1ec004de187224fc3160f60026f2579cc0b022000148a6c110009bb3794e46895c0dd1b09c10a1ec110dc5703201e04652e069f4c0b8180b0098117ce955228690c41d57c24e4a02325e07397b11a5f083,
  0x9bc1d92b8b54e240c1924b0e29340ba5418e660c60d361e0c8004de2380852c2540e2a7c718b562ac6099a036362d4004de3306309c938188c305a8b500111a2207620a0026ecde4cb2e954c6d0ec1b0088227d0a6c6382c08e630cc24581a668739642ca439b413464e8118e3693503f400253254ce59f16b2ee2b5b68e70013766f28895c4e83db1f2c85949a327408c71b49a818c001299c066ecf08d87b0013783dc0a1602504d87e4e80912a80e5f422c4488a57e9c54403d0420752c3e80ed110350715fa038004dd9bc278438d71cea6e5702c08efa03b1631fa039752712060c8b2166352595a13432e85d457b5a1f0dd5ba0c6406da18e93301c0026f1f03e4290c83244b01c4818009bc94ce00a9064c558c133406c6c190009bb3786989e3301146218c95c2d4191bb8d0c903b148878cbd8ea03064000fe19a0e2a7c6980016ad8c7c0b500137498cae63c61c62000510cdd9e13916a6b5b80b5,
  0x6e80a4001913e2dbdc318d1ae0026f407912704de8b5614c58f60b5001374c89f361d2b8c298d6c62d40043720a0dc488009ba26e5d0055f92b801004116220180d811c06808c10058fa01bc378ca0f00ba3c11c0001903e06e9161bc6507805dfd88e0011b22302c07a9141900002632e0608c13cbe8108009bb3794f4ae06e0384889011d028194435f41f8458891149d138abf0480845a83d4aaa21f40767e111063164352d19a491c01c000549c0670cf48d0c6000cdd9d1191520026ecde10e2787ecae0fc9d0122551aea6c23905064590b290e352d24e00a94e240c632583881c54f8c56d2dd8c683200137863998318da09a327408c71b49c418c0026f011238d192c1033881c54f8c56d2dd8c68a9001379299c0064fa0160b54e2914548c64b0950e20c50f63e1bb16d2dc34d8a92d328ea01900033034db00c41a600063998318318698c41f0409b1b2416c2a10237618c0026f01103a9505a800,
  0x760026ecde10a2044e02946b2b83e09493f1ba4bc67818ade37c9802204c1e2550ea1881d88c5f8be4418868e01b250c148e2932510b505928cd4966350594893e86a05d6399089484249a19525a4cdbb49994b1d0860d075e780148001fb1c85a8009ba2d41dcd400d2b841c978289ca4c10305805cd49a82ca591f434506e45d203472306f485990326618f99f1932c8c9a133218588f345f076001dcbb12ac430004dd941284844a294928c840002124cdbc9342160026f31662a7e0848009ba640c99f33e32b991c9730c4d0cac98933295c53b11a07804d1080003f48bb3e6766f48180066ccd0de8fd00137635aa888d1117e03e0d921d228b5911224b21a868a45c8c34a16a0026f08e62cc54fc0b5000640c9b1f11c0026f0214aa1d43108e496ade060470220a4462fa5f8218148009bb37848aa91062195e2fa06f21df44880589152ba721841b17e8b517c590891a904ed58ba1751ae0a4c698c,
  0x16e2209127517c1f48ca457f647cb290e2245912791e14ce9d0da09434b95caae71e254d6d029000845081505ce48800253306ce59f17923e0000eaa71a08ecb290e2245912791e2322988ea1b41286973b982a6464004de228e318b36932e6318c11e0004588a91914c4750dae529e55dd2919000b8dd394f23a0026f38c228dd98b132232000f91f16e2ca4c611400094c548b915ccd8680009bcfa52c04a02204d210290011b40881349090c2500e0013766f0390192b82ea970341024300e0ee0a60509407626c6807e4e80912a8750c4bed780881149c54410f1525b0dfb47694470060009ba6a657164692d188e10f0013766f0cb4aa3403a862022bec444875189c601c880fa0f55d40d8881b08410f352449adb5e2ee340004de913130bbb3b15a4358b30a3d843c004dd3227bdb04ae30c434004dd5faae0841a922409daf1080003f4ba44c2100020802c7d00dd5dc0007805d1e0d000027845afa,
  0x7624d8004de2644cc742013eac58740008bd17c740e8001375b4b7695c6166e1330007c4f9c5f2640022ec533e24c00039441ae69729dd25c0009621b5c2b98ac12d000b9d711dd2580026ecb980e3f4de9c63825b4ba12c41a731d039d71e3fc7f800754eb4ee92c0013766f11e4eb2b83e4368ca1f61a0620ea92e3583c07b19219298075030440be22a594b224f24654ca92e05ba7988a8005b2b70f01230003f48b11566e454000375450c83a83c88c478004de5391a01b8811383c54f83d07efb60607512826c262a20420ed3a86308aae07030a3284c988b19402464000730e4a89280621e20026e85d190a70388009bb3781485d52e069240120260912ba580d81d878c0a12826c1da7581a1f81e03d606a604387d0e2af97e088052000408851391b58003f0742194fc320e20f2230f10013766f29c8d12b81b8291022144e05c01ca5c0d03f490a7c090130481c52ba547da0f15b0d1128c0d7d83b,
  0x7aa8a192b4072118460cb0960026ecde7d21703786d52e95d5083f0460b01f03d4909563640b9c61003107512826cb1c444a09395e2b8118be17580c21c449a93502e80c0004dd9bc4982583d5692b8e503f060cfd9aab82504705d8a72e8d48898ac0181b0149486eec30f600c00137900a056361b000383712668148003e2645980c1290d900600071ce44ee00b001378060290e2a5c0d24896b3581202302695c8c86c0ec012050941370353a03c07aa60392fb110afd5f07d0080026e88510227001af995c018461151062184dafd8621560628617c0f01d03f7d0a89604b69af2de6c4b89b20103e27225a074f21e2431368a815a2a6900b290e224590d4cdb748458ba3a5428474578e83988349b1338a265c6a3c90080026e8040168ba1b4ae1fe114b290e224590d4a4525b36d0c1502b454cf11e425ce908b17474ad747491d1763a0e620d26c4ce289971a8f24020009ba7c4f999095cdc8c318f,
  0x7aacb89894a932c88ca9346cad8e2544e1648659b8ac00020c570ac058fa12f83702f000418009bc1c83125504808c09c6b4e80f03f29906e0e95e07d13cae60804015c0026ecde4b012e570110260f41fa55490aee068ac11627a21af80fc23d38a881092997e4a79512a655337670700560009bce98950860fcf3d390843f8be57e3d514ec898b32119e2b0004dd32a40a5718714e0019cb3e370218004de10a2044e2f9118221d30830460b12aa488d897c3103906e05d2c29a0790049511866c20c004de106c012c01102612de7a5507c0f43ec4616220c004de1fa1c8310ae4aa6f81246b4ea0f01e87d56a20c00011026921228400960026ecde8d12b8428811380c01881a0b892c3084b4ae08c162568d81211c86606e0e94f8941369952c4430f40444f21e44290c2329b0d50b4519602ca438b216872a93dcf1cd7405f0d9b4a6846056fad54220c0004de0d01965d0065fc9a44d8134b01915083e,
  0x1f038dba376330811920db0013754435a95d29a3a97494f1d9d14a88ef2a63c4ab8f52b63e3b276678c6a000292c91970db1880026ecde1072b83786d4aea7c1182c07e0f41f255490fa0200610ee1106089d0fc27139a74158250352bb5362bc45aea11ea22534a79512a655337670700418009babba5708411094d750af49b22a6391c917322464c991b32a474cb1762bc004dd9bd2b8c298630ec28608009bb3325744992f2664c0bb000cdd9e1b91640026ecc02312ba60c9798526261cc498a3126349988e2bc002eb88822c560009bc92e3386112826c41a570460b12aa487d01882083e06e9627181113900d5d8841120f17e29a0d420c004de0d020d4f83e07a0fdf502c1581895225508009206c0f10a20445af91060026ecde7d72b8088134aa920200ac11627a21af80fc27047a71576a20424a65f929e544a9954cdd9c1c01580026e82b55103dd34972552604307e138f3d388843f8bf17c9c0,
  0x510a3089b5c6aa46c89800376701ad1b82e83fdd1452416838898003c4739ccb964183fc0008879ea303e8e90002144089c1a8be46a0009bc1bc36a5753e0b01f3e81b60026f24b8ce1898025816e04d24039044c709a3166d03246a0009bc1a03522b4ae08c162487d00e42003e06ea8036a4b8ce1884d894088fac4e01157500c438885f8110004de4aa090118134ae1a037a5849719c4a09b0e50345703d53e1c8000851022717c88b4ea35207c6b0801c95229f07c1c8000880780f411813532ad54f837075040201220f2834f339439a829700d40013766f06e0c21dc3829f95c3052624b07a0fe4b8230586a24c255491266718400fc2704eb496909d04a0ac5761a8e029b19c43e0a06e0002206a24d23005dd128819c644fdb7619c0006d8ce2ee3380011c19c7ecf83696ec6346a0001883506d974372e89c30ce6ec80197b2e2903380019019ce0192200290cbc670001c6dd90020465c3a000352,
  0x4d5109810891162281ea9f57ca3cb617d692d28928300013766f2a34ab2b81cc8f0460b648a570d0bca490049263724a0640c6a7d99bd44000c0000990fa9b0020009bb37801cae90a01a5d8040601754b81a106594891a92c8438370721b61106a24b8ce1884d8944b004409a480800e54d03c81aaec1bbe805812df38d50641f9a4a7179e210fe2f95f8f54e032e294c88ca93410ed6cdc1771fe85a2c8a542a831d0003001378f920463821c000b0886290438e922a0c88987d6929c4e00b66e86e0ba1771ff14905a0e064000cd0d61d02d85b000510a30899c06b8d548d913000d68dc1742ee3fe2920b41c44c001130fcd2538bcf254210fe2f95f8f54dd9c01aad6cdc1741fee8a2ca1642a83052ba01aa0026f0a462c4546b13470cdd06a9b86f2354000b08860887488722abf08987d6929c4e01bb1acdd0dc1741ff14905a0e2260026f19a330631b7b6d6d0e486b2006383580018d32ada08a800,
  0x9bd0594e03706008c1625548e8e03306507338c6e07e13827935349682c08451c0234d30180009bc95c32af20091044809c60618d513e80720ad5c27d116d49a81740600026ecde05b2b8188300cc1952c257056160242380fc2714f8374d4aee1aa8f116228d62b92fad25a512505a0026f25604808c182570c21a01906453e0f42404a576ac81589c1189f4180009bc8b91ba580ca0ad2b2380900dc1d29f02a3714dce40080f13aba65731ae07ab20fc6ec4808805cce85c83200137a0b29c0941341ba45470074180009bc0c0168660ca9612b82b04606c2c25f7c0f5c3f09c0c20f1352bb6042244588a2527019bb3a2345ac5434105a0026ecde4aaa8e5748f04808c1c82d92295c192f202a1c03229f07a0f82d46b7d0a644809c0569e53eca613d29d5e4a880f2a4e4caa6700b4000151b82780a8009bb248024931b925032063542ccdea2000640026ecde0612b8330650d40b52c2570561603f09c,
  0x13766f0901392e802a4b6012b80209e4f09b03fc465f21ec5b96534a4381814d268c95911903d8da0028009bcc998e190060000c89906dadfcf681d0013766f05d95d1a1f48901380c40b0c80c41912aa9f04808c1e83e0909012bab25440743408c110f3d7ec0f0fe11a190160013792c01602695432a575ec0b06e3e8074058004de0bc194342556002782faa207ca7c0b0160013766f0150ba9497883b1100b4312565e408c0988a4fa0b4004de4b0bcc0887e1389c4168009bcfa63401a1381c5798150013766f00645d2b82e05d83292c4d89405a594d31a52244441806102a08c1601b4aafa12f8660ca0dc1d06a1b8162723d70fc271353496831084511a572d30be8060013792b8650d0958120150c8a7c1e83e7d0a88158390b42404e27d14022c4f4326a4d415e17402a0026ecde34c0912c4ae056fa01f037074a7d4d8dc02a1e41e4e4546aed3a8314361e95920a2b4845ca2e11e02000a800,
  0x4909560926b4e91a01c840128058168db0c2058004de4a8bc54f0171142201ba3c21efa01e0c60ed1101680002204d2403902c9ad3d87e0fb10c120009bc250118410800586d86f058186734120fc058004de5e2bcc468880fc9c4118009bc95d3606f0fcbcc0b0009bd0652589b1280b430816034a5d290050c49541202302695c190681162797c09015d0354f83d00a0013627d0fc0c8004de4b004409a484ac0e420005058fa01b8445780c84f0050002703f2bb4e20f04c088534bf0350440013766f4ba4ab39a21aa603400834a9a49697c1e0175769e2008900fa0c4b29a521cd01a088816e45cdc344060d345c14c2684a9bf36c31c0c80008674c4a8188009bb37925a570972b83403d07ca6df40055770341887e4d8f3d3889e130be22308f4f11d63b4778f00c8b29a521cd00028008f2cdd9c1c00640026ecde0cb10d228e995c9480209e07b2e93c26c0ff1183d96521cd2c8d9b86aad3c95031,
  0x26a631878160013749505a352e1813977188e11b918c0b40012702770c299c29ec62852472b297164e82d0009bb3784a09b95c1101902c0249212a8390801883ac120fc9e40ba3c08f1103486f5e30dc440377d00903987753f1a0480c25fa3143e8e0094590d436932264187844000d30ba17703ae89bb04d00101c549c10940026ecde02204d2aa480c41d41cc120901f86daf182c22243c880880b00bbe807c0de01c371200f1fd8440001cc3ba4e0900026ecde0960f41f25786f1ac120697d11190304808842025112352d79ad977088002264892ee5ac20b3b3d8800fb8ad168db8250009ba2401fafd95cae05f04605a7d0b211235209c223562ea1100003f8d0938480be570118168c232a7d4fa19422409dab1752e8dd9c334d17ae2c6793a652120004de0827b186b0a3201180038c082654fab8a08800190b22294104004071fa4a8ba33805a0003987649c090004de0480ca0d82c0241f84e09d,
  0x744ccd88200022000033a27246d5ea809000e1999946400cc4030009bb34529cae9a4ccc9049725f2624ccd389401400005006c083a2a3072102228030008d842803006000328785460e636c380560ddf40050013792b81b0540792a46506eff41e0458231141282007339c018009bb379f34ae01325c01c9800c0142e01a45ca5e42c8602c048014121821f03f4990261b46d87053e1dc2425707f1a00888c1209e6064a68ea05c4f4a7478af2544769531de3c02c224599a93502e8008004798f72b23e4ad8900b0004de08cbc60508c0260026f0440c52e8232550049ac0987e4f8008004de08e8b8368db0e01854fa578240f8160120fd38d248120013782326b0f81f9798470002541d84600036c308440013766f0160892b935c0a0f81f84827c02204d2aa484f61883a8390fa1215babc1b611c1baf182cfa24382c9109302586908c654fa994912448d41652c8d38e092b0b4fb4d4b8604e5dd26b82,
  0x720dc0b83e99d246202b70f891267c920c80f26849353a044d3164220d14da1b56940599993b658cb500836000634ca9fe6d8058004dd9a334a5733392b25c97c9693126669c4a0220026ecde1362500b80395c19832255547336478390812441b0787d005815c100fc2713aaef5dac040c8201093391eccf9a0014d3164222d2408803000f9d5001b0540781e8458cb1101b0360013766f04006e0d9502ee95ca544208807b0453682004a24126a3d60324a4985a34c590889106926d4e4ba2620800fbb816dc3241b000253250da924392c41001f7768e042d0009bc115ea18d27ec318919108a0026f1ec400c2d8999128ac482280080e94ce48440000dc1f4654880700b800054079f446506e0580002b04b0b4090009bb37801cae0fc27177c350e80dd2aaa36033341c88a99c9ba678190400966826d4a88f40f4154e41e0421fc7d0014d31652c8444d5349022480dd80900cd6dd1174006001269b5,
  0x9e570af20703c06e09415c1103c0001501b83c06c0041004a0ae07a830780f44429a8601900e0009bc00c0cc3e1402304089c0381952602a0369fc018009bb37951a5595c0e666c8f56f1024883c0c80703c24c0ba070004dd0aa2702000287ec265703702e0fa6749253a1f1222a099f24c100369a004537099354698b235036a0599993b65acb10081c0013766f09513c22c4d85b02ea000e01e4889301f8650f0955f402b81c1f84e26e60206447bde0320026f00387c2044289c06c9301501b0ba0783a0664a91001d0397fa91c1e02553b1ac08061286c318e98f0060026f0f663863c30800402808f63140be0026f13f280c742f0009bc95551839081100322a00b86349fb0c6246442e8007a880596b286643742e0009bb378328784aaa8e1fafe6132ba66c8f
]

private def stream0 : List Nat :=
  List.flatten [stream0_0, stream0_1]

private def exports0 : List (Nat × (Nat × Nat)) := [
  (1246, 0x90c000000000000000001080000, 0x0),
  (718, 0x1184000000000000000001040000, 0x80000),
  (1247, 0x20600000000000000000000, 0x10000000000),
  (715, 0x110c000000000000000001040184, 0x0),
  (1249, 0x3002000000000000000010000000, 0x80800000),
  (1251, 0x420000004200, 0x1800000000000000),
  (930, 0x9005000090000000000000000000, 0x40000),
  (1253, 0x8000980098004280, 0x0),
  (1255, 0x4018, 0x1404000000000000),
  (990, 0x60200000000000000000000, 0x10000000000),
  (1250, 0x8000980008004280, 0x880000),
  (1254, 0x18041c0, 0x40000),
  (544, 0x8000920000000000, 0x804000000000800000000000000),
  (1252, 0x4018, 0x1400000000000000),
  (367, 0x104022c, 0x880000),
  (262, 0x400000000060206000006, 0x100000000000000000001),
  (557, 0x80000010e, 0x0),
  (982, 0x240000000000ac, 0x8000000000000000),
  (989, 0x1200000000005a, 0x8000000000000000),
  (1107, 0x2402000006020212, 0x40000),
  (1257, 0x900094800000000000000000000, 0x4800000000),
  (936, 0xc02000000000c0000000000, 0x100100000000310400200000000),
  (384, 0x284000000000000000000000000, 0x20000000000022840000),
  (37, 0x900000000000000000009480000, 0x4800000000),
  (216, 0x810000000000000000008580000, 0x4800000000),
  (235, 0x4018, 0x1400000000000000),
  (215, 0x206, 0x80000000000),
  (294, 0x10400000000080009000000, 0x100000000020000000000),
  (518, 0x40086018, 0x40000),
  (568, 0x200420000004204, 0x400000000000000),
  (710, 0x20012000008321c, 0xc00008000040000),
  (458, 0x602000e, 0x80000000000),
  (713, 0x60006000000, 0x101),
  (973, 0x1004d000c004104, 0x0),
  (707, 0x20020000000000000000240a0000, 0x408000000000000),
  (712, 0x2400000000000000000024220000, 0x2200000000),
  (963, 0x10c00000000000000000000, 0x40000000000050c000000000000),
  (563, 0x8080838, 0x1000000),
  (565, 0x10000000104, 0x410000000000000),
  (757, 0x8004920000000000, 0x800000000000000),
  (1049, 0x4000000000070101c000e024010, 0x8201140200),
  (1051, 0x10249000000000ac, 0x0),
  (1110, 0x24000c000c100850, 0x8000040000),
  (1119, 0x6020002, 0x101),
  (39, 0x10401fe, 0x0),
  (191, 0x40400fe, 0x1),
  (383, 0x810000000000858, 0x200000000000000),
  (558, 0x40000000000000000000000, 0x10000000302010000000000),
  (561, 0x40000000000242200000000, 0x20000000000000000222200),
  (480, 0x42800000, 0x800000000000a00488000000000),
  (203, 0x801010100000000262247900000, 0x400000f0440d8106eb200),
  (244, 0x400000000b42200000000, 0x8000000000000102aa000),
  (405, 0x40400000000a62200000000, 0x22a200),
  (562, 0x2100000000000000000c2100000, 0xc000),
  (487, 0x400000000020200000000, 0x80000000a02000000000000),
  (369, 0x90800000000000000000000, 0x10000090000080000),
  (225, 0x801010100000000b622c7900000, 0xf0649d8106ef200),
  (354, 0x300030000000, 0xa00000000000000),
  (470, 0x1001904100000000000000000000, 0x8040000000000000),
  (652, 0x800081800000000000000000000, 0x80000000000000009800000000),
  (743, 0x8140c100000000000000000000, 0x404000000000),
  (890, 0x140d100000000000000000000, 0x40d000000000),
  (346, 0x1000100000000a62200000000, 0x400009c4640c000f67200),
  (542, 0x300200000000, 0x880000000000000),
  (517, 0x200000006, 0x4800000000000000),
  (543, 0x4920200000006, 0x900000000000000),
  (574, 0x2000360036004958, 0x0),
  (630, 0x60006004018, 0x1800000000000000),
  (633, 0x2001702100000000000000000000, 0x0),
  (922, 0x10c00080000000000000000, 0x10000010000040000),
  (255, 0x244200000000000000000000, 0x10000204000020401),
  (257, 0xc100010000000000000000, 0x2000000020c000000000),
  (744, 0x300120016021000000000000, 0x0),
  (250, 0x100d100000000000000000000, 0x2000000000000000204000000000),
  (296, 0x20013423000000000000, 0x221400),
  (865, 0x10c00000000000000000000, 0x100000100000c0000),
  (869, 0x13c63000000000000, 0x284000221400),
  (933, 0x20013021000000000000, 0x102000000000),
  (974, 0x2000000001042, 0x208000000000000),
  (980, 0x821000000000, 0x10000008310000000000000),
  (981, 0x10009400000000000000000, 0x20000000a40000000000000),
  (818, 0x28000000000468000000000, 0x0),
  (1015, 0x10000000000000000000000, 0x20020000a40294000000000),
  (1032, 0x800080000042, 0x308000000004400),
  (1098, 0x1202100000000000000000000, 0x40000000000000206000000000),
  (261, 0x1b02500000000800000000000, 0x1080000000000000002000000000),
  (201, 0x118a100002020800000000028, 0x20200000240216000140200),
  (474, 0x2001200000016, 0x400000000000000),
  (160, 0x200c600c6000000, 0x0),
  (484, 0x8080000300184129c000856, 0x20000000b002160008a4000),
  (253, 0x310100006029000000000000, 0x20000000a40294000080000),
  (368, 0x41304100016021000000000000, 0x204000000000),
  (146, 0x100010000700186929d0009fe, 0x20000000a00216800de4200),
  (229, 0x20000000000469200000000, 0x920000),
  (248, 0x90800003061000000000000, 0x396800080000),
  (245, 0x20200000000060200000000, 0x404000000000000),
  (249, 0x81800000000000000000000, 0x800000089800000000),
  (219, 0x8008c008c000000, 0x100000000000000),
  (241, 0x20402048000920000000000, 0x800000000000a00000000000000),
  (259, 0x800000000000000000009580000, 0x110004800000000),
  (234, 0x204000000002442000000000000, 0x10000000020860401),
  (445, 0x8100e1000000000000, 0x6000000000),
  (594, 0x20017021000000000000, 0x0),
  (654, 0x810021000000000000, 0x8208006000000000),
  (349, 0x82000000000000000008c200000, 0x8400),
  (851, 0x80000000000000000008c700000, 0x7000008400),
  (533, 0x18001c40000000000000000, 0x44000000000000),
  (251, 0x10009080000000000000000, 0x8000000880000000880000),
  (913, 0x1000ccc0420000000000000, 0x20100844000000b80000),
  (914, 0xc5008100840000000000000000, 0x440000),
  (925, 0x40000000e0000000000000000, 0x80000000000000008a00000000),
  (929, 0x1a0000000000000000, 0x80000000000000009a0000),
  (935, 0x4100d10000000000000000, 0x900000),
  (507, 0x820000000000, 0x4000008244000000000000),
  (908, 0x4001000040910000000000000000, 0x90000000000000),
  (902, 0x14009c00000000000000000, 0x880000000000000),
  (226, 0x85000000000, 0x400000804000000540000),
  (161, 0x100590059000000, 0x0),
  (564, 0x212, 0x120000000000000),
  (581, 0x1200000000005a, 0x200000000000000),
  (590, 0x2060000000000000000, 0x800000000000a06000000000000),
  (783, 0x1800000000001c000000000, 0x44000000000000),
  (907, 0x6020000000000000000, 0x10000000702000000000000),
  (938, 0x240201c000000000, 0x10354a610009a0000),
  (947, 0x1082110021000000000000, 0x810000000300000000220000),
  (320, 0x2001001100110021000000000000, 0x10000000300a20000222100),
  (864, 0x2000700070000000, 0x400000000000000),
  (979, 0x1800000000001c000000000, 0x440000),
  (996, 0x1000000000049c800000000, 0xcc0000),
  (1022, 0x60200000000000000000000, 0x10000060000020000),
  (1028, 0x60200012021000000000000, 0x80000000a62200000000),
  (1031, 0x242359c0f800845e, 0x10000000380060000ba0000),
  (1042, 0x20200000c20000000000000, 0x10000060000360801),
  (1099, 0x21ac21000000000000, 0x840000002800),
  (1006, 0x8000000084, 0x2800000000000000),
  (1030, 0x80018031000000000000, 0x300000),
  (1046, 0x10211000042000200, 0x80000802000000908000),
  (1100, 0x402000182315800fa002200, 0x10000000102062200b08000),
  (612, 0x8000980098000000, 0x200000000000000),
  (185, 0x100000c0000fe, 0x40001),
  (217, 0x10000000000000000000000000000000000000, 0x1000000000000),
  (438, 0x400000000000000000000000000100000000000000000000, 0x0),
  (529, 0x400000000000000000000000000000000000000000000000, 0x1000100000000000000000000),
  (592, 0x20057002600495c, 0x4008008000000),
  (605, 0x90800000000000000000000, 0x10000000809000000),
  (774, 0x180498000000900, 0x4000000000000),
  (1113, 0x100490000004900, 0x4000000000000),
  (288, 0x18011000000000000, 0x800000009000008080),
  (293, 0x80018031000000000000, 0x3000000000),
  (601, 0x20002040000, 0x229000000),
  (604, 0xf000606095e, 0x4000a09080200),
  (1055, 0x2060000, 0x10000000000),
  (95, 0x10002060d02, 0x20000000001),
  (1115, 0x20400000000028002040000, 0x800000000000000080000000),
  (145, 0x818, 0x1600000000000000),
  (1052, 0x42108e0066280810, 0x404008200000000),
  (1155, 0x4930002040818, 0x400000000000000),
  (1154, 0x6020000, 0x100000000000702000000000000),
  (493, 0x400000000110000000000, 0x22100000000000000000000),
  (650, 0x2606040e0000000000000000, 0x800000000000000000000000),
  (176, 0x170e1000000000000, 0x20c000000000),
  (178, 0xe0000000002840000, 0x800000000000a04008a00000000),
  (994, 0x4900040180000, 0x500000000000000),
  (1054, 0x9000900000000000, 0x98),
  (66, 0x2020012, 0x14000001),
  (637, 0x90803060d02, 0x1),
  (889, 0x170e1000000000000, 0x404000002080),
  (977, 0xc0c00000000000000000000, 0x100010f0e000a0c000005),
  (1065, 0x20400000000828002040000, 0x80000000),
  (607, 0x24200ca030020c00, 0x0),
  (655, 0x300a2002, 0x80),
  (82, 0x1f031000000000000, 0x30a0000000),
  (411, 0x8000d000d000000000000000000, 0x500000000000000),
  (242, 0x28400000000000000000000, 0x2800000000000000000000000000),
  (30, 0x81000000e10000000000000000, 0x6000000000),
  (0, 0x1000000000002, 0x8000001),
  (12, 0x1f011000000000000, 0x9020030c0002080),
  (14, 0x81000000816011000000000000, 0x800000000070c0000000),
  (45, 0x80019011000000000000, 0x10100000),
  (80, 0x10060000000002060000, 0x800000000000806000000000000),
  (81, 0xc0000000000000000000c600000, 0x6000000000),
  (52, 0x3000000030222020, 0x100000000000000),
  (88, 0x1f0b1000000000000, 0x300000c000),
  (102, 0x800000000000000000009580000, 0x4800000110),
  (149, 0x800000008500000, 0x2004000000000000),
  (170, 0x808000000000000000008380000, 0x3000000000),
  (209, 0x90800000000000000000000, 0x10000000800000901),
  (187, 0x20000700212e0602, 0x900000804008108),
  (190, 0x1f031000000000000, 0xa03000000000),
  (25, 0x90808000000, 0x2000000),
  (72, 0x200005003400410c, 0x9000000400),
  (106, 0x8f100e100904, 0x800080400),
  (129, 0x600000060008f002e00090c, 0x800000000004000801280400),
  (169, 0x8e000e000804, 0x800084400),
  (204, 0x140c1000000000000, 0x2000000000000000000000000404000000000),
  (243, 0x10c00000000000000000000, 0x10000000801040000),
  (256, 0x8080808, 0x1001600),
  (265, 0x8500000, 0x2204000000000000),
  (85, 0x2000000024020000, 0x8100000000000000),
  (208, 0x8500000, 0x2004000000000000),
  (237, 0x8210860000006624, 0x400008200000000),
  (78, 0xc020006, 0x10000000001),
  (87, 0x80049f000c00410c, 0x400),
  (51, 0x9080c020306, 0x1),
  (6, 0x1000008020006, 0x1),
  (9, 0x20008e000d804390, 0x104008200068000),
  (7, 0x60200000000000000000000, 0x100000000000702000000000000),
  (23, 0x2003300b00000000000000000000, 0x100800000000),
  (50, 0x70008e00ae007000, 0x100000820000),
  (19, 0xc4000000000, 0x400000c04000000440000),
  (46, 0x20600000000000000000000, 0x800000000000a06000000000000),
  (55, 0x800000000000000000009080000, 0x200000000000308000000000000),
  (65, 0x800000000000000000008180000, 0x1000000000000000101800000000),
  (75, 0xcc000000000, 0x400000404000000440880),
  (77, 0xc00000000000c6000000000, 0x600000),
  (79, 0x11001100010000000000000000, 0x400000000000000000000000000000000),
  (83, 0xe00000000000000000000, 0x10000000800060000),
  (86, 0x800000000000c5000000000, 0x400000000000000440000),
  (84, 0x200421000000000, 0x404000000000000),
  (120, 0x40000000000000000000ce00000, 0x6000000880),
  (121, 0x80000000000000000000d680000, 0x500006800000000),
  (150, 0x400000000110000000000, 0x20000000300000012000000),
  (127, 0x2000000000000000000020280000, 0x40000000000000006800000000),
  (153, 0x4100d100000000000000000000, 0x9000000000),
  (158, 0x286000002040000000000000000, 0x820000),
  (162, 0x1f031000000000000, 0x300000a000),
  (182, 0x90800000000, 0x20000000b08000000000000),
  (189, 0x1041000000000000, 0x2000000124000000000),
  (193, 0x51000000000000, 0x40000000000540000),
  (194, 0x1f031000000000000, 0x30a000),
  (196, 0x2020092800000000, 0x20000000b00020000480000),
  (198, 0x2400000000802800000000, 0x8008),
  (199, 0xc000c000600, 0x800800200000),
  (202, 0x9000000090000000, 0x888),
  (222, 0x17071000000000000, 0x2050),
  (223, 0x96800000000, 0x2000009020000006a0000),
  (221, 0x160000e210881800000000, 0x20000104001280008e8008),
  (224, 0x408100010000000000000000, 0x20000400200820000),
  (227, 0x140c700060000000000000000, 0x800000444508200000000),
  (233, 0x1c0b9000000000000, 0xb0c008),
  (236, 0xe0000c099010800000000, 0x2000000100000000b6c008),
  (238, 0x408100010000000000000000, 0x10000000508000000000),
  (246, 0x50c70001c099001800000000, 0x100508000f6c008),
  (15, 0x242200000000, 0x400002404000000220000),
  (38, 0x8008820000000000000, 0x400000804000600000),
  (33, 0x881888000000, 0x400000804000000048008),
  (247, 0x881000000000, 0x8000008880000000900000),
  (122, 0x170a1000000000000, 0x208000004020),
  (230, 0x520001f021000000000000, 0x62a000),
  (260, 0x7000200070000000, 0x40000000000),
  (210, 0x510000891809000000, 0x2000008244200000380801),
  (168, 0x8100e1000000000000, 0x60),
  (197, 0x130e1000000000000, 0x208000001060),
  (32, 0x8020082892000200, 0x400000000000888),
  (144, 0x7020202030000000, 0x40000020000),
  (214, 0x4c20000000000000000, 0x400000404000000c60000),
  (141, 0x800000000401800000000, 0x400000000000040140000),
  (252, 0x118051000000000000, 0x804000000000),
  (258, 0x19051000000000000, 0x804000001010),
  (264, 0xc00000000012800000000, 0x120000000000000),
  (266, 0x490040000012800000000, 0x120000000009008),
  (267, 0x8001901100000000000000000000, 0x1010),
  (180, 0x18051000000000000, 0x400000000000000000000804000000000),
  (58, 0x20082800000000, 0x1200000000000000),
  (268, 0x510000000000000000, 0x400000014000000440000),
  (270, 0x2442000000000000, 0x10000040000022040),
  (13, 0x8000800084800600, 0x200008),
  (207, 0x1f0f1000000000000, 0x60),
  (275, 0x200060200000c2000000000, 0x400000c04000000220000),
  (284, 0x900000009080000000009400000, 0x48),
  (286, 0x1f021000000000000, 0xb0200000),
  (289, 0x6800000, 0x8000000000608000000000088),
  (112, 0x8200c000600, 0x800800000000),
  (240, 0x50041802402, 0x804000000000),
  (280, 0xd280f80b602, 0x1048000000e0888),
  (285, 0x6010411001800000, 0x800000260000),
  (290, 0x810000000000000000088500000, 0x804000000000),
  (299, 0x480000000000000000006c00000, 0x24000000000),
  (300, 0x80000000000000000047c00000, 0x500024000004040),
  (301, 0x80a0000060e000000000c400000, 0x404024000000000),
  (303, 0x604020006040000000000000000, 0x404000000000000),
  (305, 0x2400000024000000000000000000, 0x400002404000000000000),
  (10, 0x81000040a10000000000000000, 0x402000000000),
  (40, 0xc000c600000000000000000, 0x600000),
  (107, 0x400000000110000000000, 0x40000001500000000000000),
  (11, 0x1e8391d4200000000, 0x1506c03000643848),
  (74, 0x7401700, 0x88008),
  (133, 0x80019021000000000000, 0x102000000000),
  (166, 0x4000010000000000000000, 0x82000000020c000880000),
  (171, 0x2002300a30000000, 0x200000000000000),
  (177, 0x8140a1000000000000, 0x402000000000),
  (186, 0x4100410000000000000000, 0x2000000000000000000000000000000000000000000000000000000000000000000000000000),
  (192, 0xa00000000, 0x1000000000000000e0000),
  (174, 0x100013023185a00000002, 0x204000000582801),
  (195, 0x4000000000095000000000, 0x200000000000000000002800),
  (205, 0x100010e8e0421995200000482, 0x2001834460a000fe3801),
  (232, 0x4000000000014c2, 0xa08000000000000),
  (276, 0x4000e0000000000000000, 0x80000000000000008a0000),
  (134, 0x800000000000820000000000, 0x80000000a04000000000000),
  (3, 0x4000000001006, 0x880000000000000),
  (20, 0x240f200c000600, 0x100000000000000),
  (28, 0x8520000000000000000, 0x400000802000000540000),
  (47, 0x820000000000821000000000, 0x140000),
  (48, 0x1b021000000000000, 0x10200000a000),
  (49, 0x1004000000009006, 0x100000000000000),
  (34, 0x24802800000442, 0x300000000000000),
  (35, 0x200000442, 0xd00000000000),
  (44, 0x1a071000000000000, 0x80400030a000),
  (64, 0x10800000000490800000000, 0x4800),
  (71, 0x200000442, 0xc00000000000),
  (73, 0x180f1000000000000, 0x808000300060),
  (76, 0x2000a8e00a4000000000000, 0x802000000fe0000),
  (69, 0x82800000000, 0x1200000000000000),
  (70, 0x4882800000206, 0x1100000000000000),
  (18, 0x24082806000600, 0x1000000000000000),
  (43, 0x1000100010000000000000000, 0x800000000000000000008000000000000000000000000000000000),
  (1, 0x109000d000106, 0x100000000060001),
  (4, 0x17021468000000000, 0x20000000000000000000000000000000000000000000000000000000000000000000000002281),
  (5, 0xc004c00000478000000000, 0x300000000004400),
  (8, 0x400cce0420c78000000000, 0x20008b54200000ba4400),
  (17, 0x6000600000000000, 0x8480),
  (22, 0x20002009000900, 0x40060200),
  (67, 0x1f031000000000000, 0xa00000300000),
  (68, 0x17c200000000, 0x302000000c61480),
  (89, 0x1342301c000000000, 0x20000000000000000000000000000000354a01000223600),
  (16, 0x10000468000000000, 0x20000000000000000000000000000020000000000000000000000000000000000000000000201),
  (21, 0x200a0000000000000000, 0x80000020800000008a0000),
  (91, 0x800000000007e000000000, 0x500000000440000),
  (92, 0x820017a207000104, 0x5000008000e1000),
  (93, 0x400000000900000000000, 0x8000000000000000009080),
  (94, 0x240200000000, 0x10000002502000000000000),
  (96, 0x20400000000860200000000, 0x404000080020000),
  (24, 0x5200900090e, 0x13000808000e0600),
  (2, 0x107220f00090e, 0x1040808000e0601),
  (27, 0xf010021092001008, 0x200000800040480),
  (26, 0x4010401000000000, 0x1400),
  (29, 0xe030000088000800, 0x1200000000060480)
]

private def stream1_0 : List Nat := [
  0x8809394503922d1f9329c6386add6815f2ae2f48e2b081b184ad13325eda5ac0e702e0002b85f6f20cc1d1f8714994fd07c07008124a3b8e81f43f9e23a71c238c7229f100000610b405c0e82944405c0044a07a8ca1001704807e279f58d07ed0222f0711b01d0570f31e1329086f33ea7c4728846087ec418ef100a2ad502e002250ef2e65da1013626eb98c10fd9f53e57947628b3e80044aa0c0640e829444f302ba4e0740e48b4fe6f342132bc9906a2cdc9c30f21f5683991a207d0250a9ff19a04c089fe002250ee2e70809b2e12fc6399450a00119a6f8fd8cc002259162b6ac15615f22c001452a60e74240044ba0e01d068799fca2a84000472e643e81f514a9a2d873a0e0002d0610ca889bc8330747e1328240708ed2487d0aeefd11000730f9c1205a72e0e01ca493f415c0d3bf4761f6830008941dc3d08e0a1416818290334111cbcc0fa15d45bc09fcf000005a0c341282000a06f9c2d503,
  0x8968352883507af202ba4e22d20ce22d05964513c0003f03bc2cbc83f00022582803b25506a511de0f530bc807015d2703a22cfa5ccc8304807ce21f8408b2d6815f2d25888411b5586ac979fd608514c0ad33f00007e8fc5b67f4002da608604df0002784ed82133001128b98ee8404d89bae362c5e8978000ee1e83085a53c4700044b11a2200b8590cc1610781903a0a473bc90700e4f901f4761f5dfa6a0be1f1db8170001dc3d08e9223bd1ca8d7981f47383d3fa0cdc53898c439c00036078e1cfd03803ee647780089401802bea8413ec1200b05880df41f009e0e01c830492e1dc2386067188738ee26c4de3ec733329e93c12d1ce00247cdf1ce0022544b4a28361003507b0fe0340b78101e060171202013223a067055f801a03b059f89fb6f105df90610b5061f9a486f31b01510872d0367b0751de5ccbb136456bc9731452923f63b2e49f26f80b80089512e7fc200eb02d4640c02ef9c0e829,
  0x3f600127116906710e1ad03f0002220086f21adbc016922f302ba4e22d20ce19c45a0448000330747d8fd01a0340022544b09d3f1bcc200520c448080a0af9533262474e583281a0151a9029120aead1632913620280044a2ce56cb186581522a049051fd0216d065001128bb173840bc89b14561a19400398048085cb9fb0720a40044b02ee683a872052f194a8590ae83528a9306a0f439a6672c0cc153790d680927116906710d5ad059646cafaac02e0022588d3f00a50101d4662014b0590ae83528cfe07a938148008961683286b7348352883507a8f40b01d052889bcc58066ea1c50760520011ed06120999cb033054de51e800897161cd21fa068e03b02a4ccde419a3d00024a82a1f00112a2588d09f405cfa918400680e8590ae0b81821f6e88e1288390480f5cb9f800112e8101778c23a2c11c0f48080e829033130fc0780f68f5c301f4f00e02c8667900d81e3810be939458400e4e280b800,
  0x1008e80e80089512de628d52d0801e8400f502d312490caf36061762e64de2e85f12f1b4ab15a3566b206c5e8bec595c31714443d8f89700112ce191b8b8ae0d88970011c8820f55a8194004060ca1643320704807df51fa0780900044a4a30801a83d3f701c8906b0140580f4913ec1943280089512c32c208d470d67ab617a2f05facb0aefa81202147681e2dc7c3f46d83e8760e6450bb17326ec8c4bb32292cac5b0ee5d4ba47f06500112a2595b2c616032c208b71f0fd2050ec1cc1c85779afa81223b0fa450b9ca926e4d91ea900b4f863b14628aba4328003643ba369c347a002391825b2b496c0a3228002251762e72a4774206466c49b93612f1f5ec3df3ae3b8004723045f969108000fd00f82101125503b963ea8d5f54638da15e7e91455f2a4d886500112814c201202004940b4cc989cb23a01503032c157e11aa0b3f121105df940d830fce7b1762e6bc978145014001bc0163f12442bbcc,
  0x2f47c0000154267ce591769203ecc72d95ac3dcbb0008945d2101362ac6ad85b132bc57d882cb59c29cbf0cf19cc54bb0005be3dd750fb5c429c51b1366856cab0008968252581422329cf9a1358c33c671632ceac85fc64352675ab91b00112e373ea12008010b990f4a5948860224002258560a8825f52910360803d3992080022544b0bc18904a4b535082658140361f4f9840070f2dbe89704008df51fe0ac155e6a130f41acb91371e04e0768a256cb3c5f8bc6603d8c22ea1ea00273163580afc5f8a20004448c9c459025c0048a990610bead90d60022501d8405c89badf1ee5f5752e2308074004c89145f49f9795be0740044a896dadf1c2005d3dc270538a4010041f04140c0280177ca0681245811c075e40590ae8144b86b41e9e00b80078ede63182172c25c003e77301ac10b790cc0001e0353f49440f86640e0900044b1102341220d0b01643320f40e0740f9f691c7f102839078fa84b890,
  0x732079cb83d2244d89b9742ec1503025075c1703eba422400259ced49728e5bb0b2ec00260bc28e4151258404945f96a2d320a448003a57d01f41c039708f880a05e42a4100044a1ea936100398164488240c0aa9424203d20e710e1c0d2ec24a79880120fa5e6a974c49980da3b030465151ab5184e0782f25e05147a800920638bcadd6282cd460008965d9cc02b7d21e9cf2350fa054889f44272c9453e890425c3017600112907c202704d8ba251596b38ad9638ec33cbf30e514000af962616c58d58f75be944000f714ecb19532b19e8e8001fa1eeb596b98e41e0022544b0400848d37d4b0e5df491b0f4e783ea0d2ec82a5938b2704d8ba20f8ecb2caf96263ac287d9ab5c45d80014528cba87da0f5be29d89b342b683c0047f35629d8595f624b388ea0f0007c105213414002252624a87cc3b10e4144d89b9745be3d1942e21f6834001fa1e8b51690fb4140016dadc31c7e8004901f6639692d6,
  0x840fa82b0554a00f47a8929e62004829c5301793126649b210e21c32244e0782f05e45e8bb00089415a4e8530660d1f4c90120638bcbe65acb74a298016640d89af02b65119a11200112a258047312792c02b7d21e91a8143e80e07ab817961804ba9a208fdcb19b7214fe167ab6596fe45f8ed26e3c1980f6308ba87a800896acd602bf17e4100044a0c683e1024d2704d89b974908710e19114a2a2965ace2c7398b38bf5783d40044a8963d61006b81624a798801210302f05452ee793324d5381712822090808e531073868ad1dc0d357055f84167e305df94187e73d89b1372e8c2c358002241582aa5007a1ac31a4d4400e41102372e1ac0044b00c9624f10403008c13c7c91c881cc1f40bc0ac1c24b12ea69f4a139041f43d06b9624e09b0ed26e3c0512cf56c6b45f8bc2bcc8d981b6308c417797d0d600225c6e7d409c8206249a0e4892094761803ea9675c1e815b99224002250148411f03b073,
  0x92d4ca8c5580023728d0a818177b990560856026c082ab1f38131028814c05c51a002258920f4a59778001161cd192c000112a258417990804908173c8ad4c4a35261726d13826c4de424e6356b2d851625580024848b5260022544b496a46100400f528dcc82b042e5c4088b4d8a325d8139684e09b1372e8880ad166614c2c2e4b81963115c28d00112a25a2b47708128cb70284e09b1372e8e927330b0b920c65ab451800245c8a4a20004686b0d60001983a49693c2f17600112835c207eafd8bb2510ac1552803d51818926a209092da631c43862484009052e989331122703c1792f028a1ac001ad1242014e28c00112a258340089625b49e4401794d21b42a92c3ebf702825c13bf8458410fa16336cfe4212cf56c4d8769372e83c1e68bc17e6b4af07a660c40c21455d46b40044b8dcfa8480270267f81ec8d0c0a450a87a0c49341cb9972e0ad2880043aa69f40140fa0e01cb8442a00225011,
  0x6fa18926a8d236774338564a01ac0046e5582303026c5de7740044a07a46e100540c102db5c0c0cf210839c5389034eeb744508da449ab6f099a4517426ebb88d80031c5e58a0a161d400b12cb6f000225813044e79f38816e80022507a0f01edc9420964998158217ce880409dd1e04e1792f028a7740048a31c4007f1057a4b68ee9d43c2d14ee8008971b9e607b1182051b39e026dac0044a896ab125c200ac19e05c84818468839c481b29db5b9f222b188aa200220848d91b00112c3d39204288009ca622a8255a1116d60022587b118a41b48008971b94887b5580022528d84015833c0b4a10301ec84388469561071241ea06b97450088159ab0ec881334018720460111b6d25d18a9362704dcafaee596b38c716319ec3946800895229050fb8410ea01c3b8090f202c3e9c0da40044b7320ac10b9744020409b9e5308ae531ab558c564818e20ab75560008945d2101362704dd85b0a9cc30165b15,
  0x3ae6413d99925264895a7a6c24c5ed90922a47dae9090006ace19c46c2d840024f51a0e15605f6d6fa4f8aef0261611228d0000ac10b97082118fccad9584b89a1e0504dac0024b9d21183d3977320ad56000896eed2a05c41c089190764b41f48413926c4dd0a85a91b1642347d95aa34000767ca92e7488508d1f5c7c99042e1d0a8007d4df406038072819251060b415177bb57d20acee8009d28743d0144b4e1c3e81b7084180044a89708205830819158279760d61c84447b451039f58180281e9c92600560e1f637d3ee1882024d078e4c109060ce1591025090929809907388438dd20981a181f3881456a603c3ed81f2c9f741082246cba31526c56d7194628ac603580082504e5441423600225c568dc1ee51ac04649b040a2b0268802e2980a93265a1622c6418869bc2b45995d2c597047e5f10600112c3583c06a93cff05e0c408d0eb7d9a80501c29170a7ce4fa150361ac0006b4c2e4c1c027,
  0x4644264c1084781f4ee80089473ce99e28404dc9b1396744240010920c0d48300089608c13a0e420164ca0008964182a2500b015493aef4200e1f4bcd4bc0ac2e08072ea80203867164180008e5defa52d3ba0562002e3b524e0022544b4973a669c200881183d21054893c482ac0704192d07d3ba88cfc85c0b0085dd3e17cee424c8733a6770f12158e45c89c9375cece87a1945c4a08c192769841800151282619a3215000089f2ac0464418ee9143ba0022500c40d080b913926e854ee8008964242a85696a15e69a0e4a0999268220462401cb97464e2d2e0410ec0503eb99774e201085a75c4240044b420f28138903baa341c8445587dd2e1090a8051c30220568910c05c21200225397464b00208764a0e642c05c982dacb98f01dade1bc9c736cc8dc30005873ac9037900112cb415e570de00011a3873adb580089512c26c9e4aceec2e05a41cbbe2c8227328c9604982723c07693626f1f65249b,
  0x3a6841a41732725c89b8ed70d1d4bd97a68cd15a20e61d400178af820ae180049020ab750ab480008c9dabe70b8119550734cc0d81aa5051a00225a4b9a6a7d520460880cd0824d6982055628d0703a81102b41c8fa500141d40022505009a0d4132c0464f9c2c2234a004c754998a12962a1323c073810a8171e744cb1dd8e4854a095531ad20750004b49781c34c000f315605807088c110135808c9550ea93314252c54264780e7021502e3ce89963bb1c90a94131a415a428d001128e99cf1d5080ee9392e44dccc33b31a5f57b8ea0011c90a9412a25e0c6b3a6763a8750008e48547c1055ae9f8002d35b42910a8008945ce1013626ece4ee8008e453d6aada1f04180044a896234441068400cc1b03a4cc92d27cad1201502b9e2420775250384b8e2dbe87d0288601581b464e5d6007639e1048a38d26e4d89c92e958ce8f00dc4fd2bc6e0008961694b2ef3ba8382e3b576e0acee80004404d603b5,
  0x244e09b9366ec2c94ea970fa010000b290658cadc7657e5f867b0e164000e19c4222a28590003be7399d03b000d15a19d500a0022544b0f40edfa00400afa9ccc2005606c160314041810dcc69aa0f40200089512c35a4709e6522b0dc7421e85907b2463a81b0350a89425585c6fa0e41c49f0d60013146e0712d4fba660291ec9180089692e69aa00880cd0846e49f27c1a8386fa171bb2500263a8f892e268a08f09e04ee9fccb0ea001140f09e0502684cb2771d40022544b1d51ee10072028a35190816988ac1b03a06693db91f795a17c2b91c246a7a2aa107944d01081358074cf21f941c2c8b997226e3b5704752f65e9a23453b22c8003487124f4a11055a85ecbd0f3714cec5938d6be3a5a23453b22c8004da7aa56d9531a16ae340044a2c25821035f2aed7c00192326d11c50005ba855c480089608815a0e9401554680089512c750547650808e29e056a3440b4c0660e92da4d5812b42baaa,
  0xa619c30bcd4cc4f4302029bcf2c402979b64e0782f05e451429800996a69e587d0b6a749e8008961ea51c600b60e9e68618d6ef54d4b7556588dbaaf0c20022544b27a14dfa1194b270ce226628468430202056fa50d93826e4d8ba0f03c2b2caf9692c4c2d8db16356518a4ae25e01f42980091463cc72dd436000adce655e57cf080089512e65a0b8413f48893826e4d9634e62b657d579a1000ac45a9ab5913783014200120c6e15b36257d5793d00112a4542031eb4d6e8ad246fca0b3f382f3da0c123000a6665bcb0fab654e97d2460003206279a3a80044a8962401b80f73095c15be90c893e518dc38870c29b8c416182304fd62a4e0ba13726c2e0d5b1d5166383eae10a6002251111d414c1b83441e4652ba4f62a4e0ba13726c56c5c1ab63ab2cc7162644b9c7b85300025e300601d400225c8356658c6e00089481e1006249a8141e039022e4df508811a19c02235036051cc9f312518d1c20f,
  0x620ca05c06b0005f85247a6373984b8003871c8c498e5ae516403280d600225a107d40d41e1fe4a0934118690c4f9a30053001128271f33e80d41e1fe4a09341185f0d47f10f01b01e0022544b7cadf21008e10a1ae05a0681813cbb24793c802708047eb03411827030fd8ff23f8f60f41f08d3e8fa81c0537348d60abf016419c07c638c01cc7506040a93ddea9a96f2cc3ecf19644e09b1741e0c2e7915e28cc400200089499a103f101e1907505e9042494d0970fafdc824b17f06dcb19b67f24dc768f0246514a32fd634cd0c20b365ccd45e00f000be57b184246000b14bf5eccb8a30f500112a2593d01003d00c200c1209e589210048c9c1371e0ba17814501e0022544b74108039a66164fc66588082cfca0bbf38313d89c1371e0ba178145164002760b20c8188d68f51640001ba4f0c295ca120f2704dc9b0b2164001e586012f20cb195b57eab467942000a5d4e87d0c20022587a1d481527a59,
  0x112d5c2b356c309b900089512c781751db0809c29e304c5634ab956e461910003606c9983150004448d2c99ceac4001652bac35578005f8bd47c29e00112cfa03606a7cd2801e0d21a908a8a000060139f401e0d80780089512dcaa6504e0601980f08014c3525007c1acd682341c335e68794d493e444192930620ba7f9e682dcc2d91ee14c0044a0c1081e5c161090552027f001128781755f6c00a4a4f00112831c2049b02e4240c3866e51c10781b220a2949998f3a40b023a06a4d299d2c4d8d5e0cd19a002250f02ea5d243c205f62e0d593628aca17318e4700003e0907d2e60159ad00112a25be68401f0483e9984e603181e49b210839193866e435812400848591752e44e09ec763425d1880b8356ca17318e0d600225ad156e2f45e142356b987eb2f6682b0d0800628c45880ac284000bf1455f84f4001fa8e45f8c73035af200550b200112a25a4041d0803986b2704dc9b1742eab984b98e,
  0x790001cdc7a63a6e49fb037900003403a0720ddce28b4b2fd0074cd0ba0b4164f78e4e6e3d10731c624dcb0363a26dce00089512c338559eef3610201401385d0c63816fd5ca40c7ec08e069fe07cf183a88a9bca211705b7ee1fe66b9b7f0901fccc420861ca31b938cc0de380089512d3fcf78401e43eb9a46aa6a0abf00c017a0b3f14049360bbf2830fce7b0f01daf089c2f22085247b90c2c4cc5e30003866ae43bc20011293524f910524a2c195a50620ba7f996e61e5ad93144058027f00112cfa03606a0f1281fe49a19c2aa014001780929a4041f42da6a4d0dc16002377e0000c014482e840044b06c0d5281fe0d20490128a00014c1c83849a03d20a31028a29bb0360669903e0734c60f5c686a0c6edd4e01b0fae382980091a9282eb8d0007cc0d9f271c1e43eb760d418d4e376000dd81e83e91a9282eb76001128ff25084004c3485f74b32d52062562dbdb932236055cd7c723045f981376,
  0x276600c718c5cc6ae433101923340044a1e05d49ec205e04e06680089512e70a01401081fac0b7ed0320686b79b18dca02378c1d44539a9bca21353f749efe1eabf92081ac0044b0c6936421c3232e7035b94046f21f48cd78493dcd0790d60022544b0801101c023910800ff4202925160cc0b8310320bc0d7e8f19691b919ac09cd15f2c46ad558cd0011283e879840a651ac1682afd00044a89718c48042742e55cc4207d2049e401e46a82d2006b0c01ce7eb9b5165d49b13827a1f57006b00112c3a9c606ee69ce394046f21f487949e8b9eabf45166e440084481310a213c28cb85818b0738001f1b9b5ac5f87cad27e8000a49455a4f8c0018931cc75f100089512c2e860736a65059b97ee445fc3f9564af0d9bd500112c15a020ba1810220b036f200044a1201f1ce4207901f8ba97426e4d89c2e631c25d8eae06506bdce000896e723918e312f51e41a93b65fa4095e18e59d8eb59568500ccb36,
  0x8961a42e8600d085e4247a1f206df120b27e3f59447718e589591ad00112c158237ce1743047a416445592b42c66840044a8961b4ba8424ae4dc9c1365cc63866a0e046685f385d8f53995b86d0006244bb1d6505786680089512c29c2079b02c66c0c72808d0727f0fafd03ca9982e8d43005e830fc1274847e241df940d7e73d8b913826ef096f05300112a258940f81da304207308d42e81e43084c303f551cfd83ebf745cfe266bf920846488abe19a0022506349b082421c3232334483980a68d40f20f7d25c8ba9370ecb7d730f731cba8298008946b43e0534b13f4b91752704dcd0974738f183e9ab45d3342980061657a3d31027af180044a8961442003f5310809e85d5c0914d5937616c40af39c00112d070124244f63b2b7342578d080089512dca42004683866b98056fa5ce23541ef08b913849e4dd6f07d19a0002987949f221f1b9c00112e6588093c334420537403340029719b22245145,
  0x5b0778e13d1384002251750e03c00180202ebee100072765149c2318ec8e1e688a99a8b8010008945d43a86309e3c123afb8409349c14527720d279c30fa8e1701b94700022544b1201b514a5735b02c31c0c49a9024220e74041ce31c30ff0353fa2751cd80c739c7a8228ed9a934e779f482b7845f9818c719259dac36833e1b40029842e6e47cc8166e291e100045c3e5ca2d928a26c78ae873800181ad2372e50002db5ac3c49dae16c00022542026e4e09b2de4fe000092270fa1fd174cd3fab616a94948000225c600ba491073a00c01fd471ad000088092122480022544b0f93092cbe90c702d26c0c908464839c638703436c7231cf50ca9a934e6b5070fd046490bf3032bc59d5b86d00112e3d21242eadc7c9632b6d809292466e4900044b312684d6be74fe0792020b3bc1fdca17e65031c649676b0da0cf9ad0011e94c3e23724fe40b940003f4092122fcca0af1b919259df12d36682793f800,
  0x112c8216356cb3c5f8bc5981882f3cd5346cc3fa900da002258900d61b48216356cb3c5f8bc2bcb303146079a174e6ac50d6002259c620e1b44507c45c8a5d01ad0fe189cf28e49ad80301027383e4582d91e26856f2e82761b40044b27f2ca3b9b92be5895d31f23a6840044a2ea3c21013826e4d97306b0da22a66a2e0d6002613e90c40ad26cec3421b40044b144b3d5b0bd17e2f1992cc1f26082f3cd9da6cc358008967d007a8a40014c0044a8961aa103bf8160e2063954ca0cc203c74a00f8358530ea1b5f302341c008ef06349b210e310723270ce140d0fa2294cbe90c00adf39db5acf489d9a95c2b99ea0a1004000c71897a86a4ca9db4705f852145530b54421db000ca0b31b92ce4cdacb0652eb4ccc8a967c8e0001c245c7080044b79a2291726a3852108205e2c6a6567ab60fe6cdd01de000718839c25ac4eca29495cce50c61c20011287c902840c020598c818e52068a7148f516cb08,
  0x160c0c420002fc5f09612c000524a1af219a002258908c01892682f0fa33470c720a8409434e22fc5f18192c15a0bc0044b2cc6e46495e5a6ae8c598123acacbe00079cc08ce9992d2d649600089683147111592ad4d90e1001128ba1754fe3c21013826c4dd733c619a25cad8ad160b818d9b92be6c9930cd00112a259190a01481d03904b14945a5945c1501602f99a83123c722220f07cac956adf88e8bf2bf191e812c05e0022588a14118c3e054520a383f8a100112a25a500db0801a9c620e464e1c0b6fd0301186b81a2803e88a532fa43002b4221ac0022e4d493c500a000028070ad6276514a4ae4728628508805c2280001021f2c00c50801c2e505217c5b0a5c420e1000f2d6c98a314002258bc01c4087cb0035ab64500a7314b49089b960457cb12ba63e47450000100385ca17e148a5d6c08435a000580a15e4b61f18841c20016b3d2276514a492c34ab99ca3d066c284af8d81c31d9b10bc,
  0x660bcfa1f306a0f0ff24d046178f920c0360bc0004005ef990d0900b816de582f00112c119fe06a0bc4224d11416c3020c1793cc8887e0feb255aa2e1402fcaf1b299aaf2760a198a0bc002991c22f00044a5350803f22e99a06dfca137f0fd5fbbf614200225a11056fa44522e141334484600f81705e2132043e4c32d95b03c43f9a15bcba09d88a00112a2597c0bc18a1005d418a688887d57c8ba6681b7f284dfc3f57eefd84200089512c34b808405f017a4d1401f4452990a8a214285c1085d0ba8f026e4d89c2e630d390178008960bc4846011518c3e22e0a8e7e668e198a1fc1780089614c1c2650800cc358694225f12683c6fc08cff0a1258370358001101882f3cb9965f00024d2beb316691d2580022544b38c70c8c90784102e0640d1420bc5007d53217c2a24e510a14421742ea3c09c4875f6334a29815e06e5938b963ec98b10a10002116b2dd3022100010219a4b14bce23722126f946,
  0x5481cd58a7e6441ac0038d48ef9c1a83c9967f92685f026941d285c0d6001320900e698c1a83d7980bc0044b00484017a41462e543a839070fa9268360bc188f9a9a0361f5c700200112c17bea06a0d81e1fe49a08c2f21a3f88302e81b3e60e13297c01c0bc0044a1081d435a658400cc0740b0fd030e31c323241e0682f05e0022583d0807f8fa1f30460f0f924d01c06c2f20c01c0022588a0467f85007e0ba18034a0c2082843f0002f83c5268a000112a25862840934788600fc1a665a0c2082f0b19621406e0632cc51c1f0d93e91c25d0ba93853ccd0c307e00112d0892c570acc8e9625983c40044b0c01a5061049962f0b1962140b3078cec9daa383f07f99b3143f00089512c3e1b256b081f495a1c25d09b9366163c4004c18e44087f9868f2c684e0e1000a643f07f49e8ba6218630ab6c5e00036d2cd4c8a0000f990d0900b816de588a0000e41c24d3e8178310355341f83fa6810800225a65,
  0x8f404e5a20b2cd2e0c500070c518a2af32fc25e3d28c9ccc6a5a0cb12e0022544b0bc18126c205de0e41d03c0d6fa1ccbca0e69b020bcc1026054c0544048001581e0247d91a2518f45d09c0ed2ea4dc9b4da70d398a3145634c6d950cb31400225293084964ba13870c5f8bd2f33020011fb930280f1d624d0bc4b00044a8961ca3da28840fac0c0140f41ac1c3ec3eefa0198400c4e652683c794fa85e2097ea04e673f6416172604b4992598b49ba2c6b0870bf97f0fdd4c069798ae0e58e1001128ba0ed8404dc9b31a5c651870800894181e608b102211f68a07dce25f79055a82f00044a8404d89c2e15c05f85000050ea602a084000985300360d600225b9111a221d080204e8c5caa410ea0e01ca4d0d61a83187e71c1f5d2a9a026179072010aa008000110428583f0000d6178312a45341cc3ea6806a0f5c686b00112db785d05e0ccf982103c7c9c707d0d60f4ff01374ae782e0796ec9482fccb,
  0x4a0dc8781381dac54c19825ea6b40044b314fa03124d0740f1e50903166b4302ef798e641e8400427f8fb81303c801d70540fa9414c05c3160022544b522efa59c200f4101ccc8d72e1743481e8f4a6104cb40fafd4b31692b52c9fb2c27eefe0d097426cc2cd680089512d2538d4a81742e03d5dea59281fe73204c10a000a882659a4c02807a3e2c096e9f8ba13626f215859b13160001c83849a1882f29a7561f40a3840427cc1b0334986280044b7d48401e03649a178313ac996051d485d76c078f9838796ef42012c00112a25be4840384960273148a11687a7d605035bec0707ddf4040066189cca4d078f285e2097eb33809bf64161723d4b42cc5a4ad2c2316205fbbcc7f01a65c1a11c2002393f9914410568b020a41d83a153826840044b5301a5e608b3972f15d10d3160022544b31508148aa40f41cc358387d01892683a078e65363be0829465b9742704d89b8ed12e205cbbcc0560782ea14,
  0x45c171b91b2363250d6800748f86583789d6574b2b0a5766c9170003c44b89a2844340002e869426e91f0a129df2c0b2ceb3bc00126033732084fe02b72e0f4204ce492174d69ad00112a25839070936100e807c0d8ff0133b61a42faef9e6a4504aa4028ac4f9be1042078fe38476ab003e85c4fcdc8769381e0c54c19825ea3a0002486f69482e8210b87f1d282b100ed4ed800896f2924b8d1201741eaef52c7f8099ad0be6e0198c81d0eddda87e0567f0740000161707400089417c2825474c8ad1d8210e67f13f4ac1da4dc9c1e03a466da18de4f49e4f10c80011283e8820b402e2d4b0840420e140b1da4d89b975270584ab96081873568c0d92f134f12831d03a46b33b684d78aa17e1903099000b00075cf01d26867340049466073e3e9e23a62b19c9d7684a0c749c600112d5cab7230708002527d217010bb53f80acdc00089601904a5493cac5df0140580ccf982103ce10f93b55801f42e27e,
  0x4a40515881e8f8dc96015f3646c53f2cc57e5d4769372704d8b20b4960734e30988fac4dee3672b4391b29b800086878494294000d6b316605285a2f35e25f85a0003066097a9ad000934d685f1ba0f81b1fe4a004c2e1db6d6a80820904705954c4eb9603740044b7942411c24052cf301e9fe0263212536b530101bc4b03eede40a2181ba002251b80b90801980b456e9864073043260fe0ed26e4e2561e03a4d0c6eb4728e551788c80011283ecb010402c8403604e098fba563843b49b1372ea4e0d89cd92f2b0f11fc506f70748d64f8d08940ac68002c0005d494a61b587d960412758c3480fa50c0330287dd2000089448010b79840b44fe15e056e5d601689263b49bb1a638615200000ecbbc3d2290ba8d0fb8336f6084159fc4700000a01e4308d0000c036c9fe6ec6745c0000b1243bc0022544b9e6a45524200f46b41f0363fce64098214127f00a2b103c868ef3975809f87693626e5d49c0f0,
  0x460cc201fe79b2083d0600baa3830a130fb2c5fabf67eefe08790436e6d8b1bf92ea3c19a12328c43c0044a232444e21c357c58dfc9751e0cd09194621e00082119356ab47400006a0d9281fe0aa19c11bcd7cd18c7080089614cfa3e10aa0f82ea024007f80905300112a258e1840220960273163a100be81ba0e81e3ca1206e02a2336f692010a1a6d6a608207d960562593799d6578868c356c43e46b781ba00087ac072e100b21f79823b58d31c30a43c002343bd238fb90f2cc8e076b1a638614878000b81752948d07a8cc0044a8961d97787a0b40e810a488408c9b5a34056778821f73fc838ac1622c68690bacc39871d61ceb2bc43cb310d4661f51c4b21dac698e1854340026e4677c62c18223800112a25a2e3b603403201840de4769372e45796fb1a30a868004678ca76c0044b5229303d3990426e12536b081235cb869468a6082209960436759b800112a2585c0ba83a103cc0260c41ea09,
  0x33a4eca2949300f658a3362bc2e06cb631b20022517511b214ba03d8406ac5a95b26c4e19a1465c02003eb985c48b07cb2c5ce5247bb8c48000107b8c46b3f43d23300112a2586806e839bda2584008c163e66ee24003825730078920123ec8d43d49d2ea4d89c1b81411f03ea33434c519615a44a0007c97e5c48cc00145292b890d0001f23f5979e600112e3f9ab130c505617e9d51d95b9b800112a25ccb3861a12c39805862d2811141e078ba93726cfa5bd87a04b214ba28e0ec56c3eadf6683dca332c5d4b885682500112d04a0b02462c0044a89670c3402593cf994cc200460ac3ea0b3fefa65911141e1e8ba9362e92163f95b5becd07b946658ba9710ad04a0022544b79b0804907a9d88d40f37b21f18c3b0554a00f5e58600ba4b1473bd4266dcdb1630fafd5163f67eefe1fc97526e4d8ba485668b7cad14615e3dd5a2e26562f87cb2c21e00082119222af89600089512c048273cce5933420,
  0x28f8423800896e4cfa2621100504838c7560cc2f2484021742abb541c058298008960943f2624c27f04808808e15500c630bca71d587d028e102380089614c0a3ab0bc8380b10f76ab003e85d71e9202383d958780d39d70dd322388f208e002250f01db0809c137694d0cf10d74f21b8003847c21f42eba5534ed42f02b024890298008960d41b1fe4a004c2aa0004a0022581804f1ed1f8530703841283a0669353338c0c6241de85e4021550710f0461f4fe01b43016a3004103e3664b18403e0022544b1da5d4370910bc07d00a552e44dc9c0d632266ce69d73c13b1a1a251b61cccf1046f0dc8ac1616ac07c001c42331fcd5898628d287e9cf5d2cf0bd19e00125cf12831d23593e34233c3e5a00d6000b7ca38f75c4ba8c2225000a703b07c45289c0910f000b496c9471b20022510f84019c31c0b4a09360603d90841ce21c32330351282548036448398466094000614cd240c718c7a4b58d29a9,
  0x33ef683ea1a0a60022544b0a708030a667cc1741037b41c0ac09b9710332d1dc157e1059f8c177e5061f9cf62703c1782f228a080000cf056e643d0920407ea4518e318b589dbe31551fc3ea276c00800044a90b080d59372704d96f0200fa0800044a896e5d0142010332c491122e84d8501758fe33c0044a8962412bb970a6805bda0e03c084091243167de3e0763573f49b1752706e23f8ca13036deb99239e6546bb4e7bed687f14919e5a59785300069ccdb571b6000c91cf32ad41ad1452925a5878d700014cfb86e0fb2c8103e3914b58c7053001128ba4852ea2342142035656c9b21a458cd01002128ce657107a1f6ba81000089512c3386809e1a81e83f3168ee100600dc9149b13826f214d58a05bca603d06e00122a7ec2c92b284c70766c01b80044a07009d0781e840e649b13826f214ba07a356b783ea2c2ac14c0044b7d00e41c24d08e14c1a8363fc9402aa03402e740905e0e4821d585d
]

private def stream1_1 : List Nat := [
  0x65858e7317e576af05f956000be17198e356c51898d0224000a29495c66ad8830f61a300878008946e8390630d00d01fc204509364f07a7243c8ba1752704dc9b2e328a519951639cc56cafc851a0c50bf47a584af1f311f0d00007094560c414c72dd1e400169ad420a3840044a8f68b6101ab0dc2ecba17590a4dc9b0d0196c50c72ee5f01e8a297e732c6410c7a42e35c37000897228c618e5ac4eca4b146223405d9692c4c4d591801760022517590a3c2100d026cc50c72f95fa5146b8008949553338b0ec1cdcc81e0a6e5cba17590a4e09b0811a0a61c33142fc1b80048b712b5c7c05300112a259c31100821040e7d6050873ec71614d07016026e5d1d8810400002989072e1b83e870914f8cc72d60a6002251742eb2143808e0820d52c1ab16a56c9b21a6685197132815c2b593ae71722bd9587000112830be61b70802e8cf81efb4c582b820fb9ccc110f446cba17590a4dc9b1388fef705aade,
  0xc4c563112c457d850ab0002e069492626c50af8ac6222a80044a914638c62d6276514a4c197c70603ec171542605c0d26282600044a896a391ac2082b058550008961e94c4fd5a6fa42e890996f988182b5e0808679448ef31cb4ab72ce56de70db332f5dad1951300022511a04095130a62120220e1b9733ee2cc58aa26e4e09b175130080001a73f44387a2d431cb5a3913b2922a8558765c4c09939bf154000f9be193b2401087631d1f1163600fa69c0001503c7cccf800896064f9be1042078cd98b3571fe42898402678a4b112be589850980006798a0ca1b6f5cc91cf69c6780018e158baa6cb113645a4b131633c0005022c0fa66c0044a8962200c81621ce850717490b1fc5a95b6681a1703280fa639712e72922b857b276562e40c80014828d73868000081f206e028438fb8683012285d98e356b59141450f4e4870820001128ba1758404e09b93622443ca315690acd0ad98000032c6832a,
  0x40f283007b5228a0390200007100f8600bc9341e3930401a8820c52c4b340f800896f284607b46ca580988173c0800044b03e6dc628201308a14707203e002259b10f4a615c05d13000225a0c47e0502900004e0611f84700112a259c40d41a4292b8362a5a7a02000112c822b30d41a4d8cf452c07c0044a8963761006a81607e060470ce18d268390780e92803d90841ce240d040e4ce1888130989c4090028439cbb8b46a0583d20e7742ca4293826c5d45c01903200225098840999c6090222e5d0781e2704d8ba937732dec550ac0f41da429745bcb7cad8cf6681f47b94615ecb17132b1942b85cb271300022544b1310809c1362ea4dc550ac162c4d8a0d290a32988a016f6838542f3102e5cef01203c36d04bd7324655a7b5733a2600015f2c4c28690008962d4ad9ab5c22043eb975ce8699632a1943f03820e1620022544b31c2acad8cf1622b0ba2b75a257c5cb321580018eb342bc519940cf,
  0x57cc44b10ce000e05c90af0ecef24518c31ccb18a13b15e0022587b0f02b03d3e60bae4815821404eb82a8815331ec0a20b41204c660008962d44c0550ce16c3f0ac408e680a07273e260002509082d40008c6d2bb0c38b10001ec3c29d1580022544b0c02608d1078407145440b0f41e03dc0c724a75f340d0568082aa5007adfc561752e85c88917e2f4c51960b51500007097e2f4f498299d35231dab8ac001129144200e46ac541621581552803d1625d4ba17226ec5188aee15a2a00048c4cc7de44a9302804dba212162002251752e90809b9365dcc50c70af00112d01200560430560008962a033a5007a2b1333e61af22a4618e318aad8a15f2762655832c6123305400089512c39876068e8210392026dd1cf0817ce7780f2933ec4e09b137300c28af0ac001129c0aad8401552803d6fe0ac0f3e63ec2312893826c4dcba30e5d8bb8580a800112c8216259ab30674830aa19d01a022182600044b,
  0x89512c12a288401c9474f573e2bdf32660800cc54381056e3c081c53564455f1b419c5d4ba13626ec45771840200022544b914fe61018c308fe188bf72f2fd9003f519c0022544b0bc41210158368042454313186121842f85d0b5001790aac45482502b46a95a3072bc51981010001128ba8f01da5d00800846f0809b1375dc414c233262247c5bb3359e61c0800089512c5442038a6ac88abe2c435e4543119d0c10042f85b0b8540008945d47842097e4d9888d7001128824202c4560540a800112c4636946c15409a0015e0022544b02eef1f342015122a1898c3084021842f85d0b5001790aac45482502b46a95a32e2bc519810a8001128ba8f02e92fe1033226c4dd88aee1722dd67b2f30e2a00044b0a40801a9fe0268240a47b548a443d82000112a25a4d8400f01c83a7269841006a1503304c22838a6ac3939f9ea050888af042079d105d40815467369779228ba1375dc2600018c2f2c50c70ad,
  0x48a10db80192e25bd5d4e735eb14100000203c0e19c7938300db33253c6080c800896c4caeac45726bc0800089512c2b8590ad08126a440901101aa5c4cc1f4402a675a1cd18827328e30fa81b086861cc2450b4a8d07936274b91730f90080022544b8400b80205093c91c0108e10a064468477c807c4c05e0c40803501047e8ddc98140f61e03d03506c0f104be64c07f92826c7240e2228120aa7de2320808111c2ec4852e20658b8f9ae754974492ea3c07693826c4dc91b4a9b05146ab490040001287e4c20e00807b0f01e9f30a8532ef0040810800cce2b81056dfd17b8f0ba6ac57ac157c47c63abb020000b10d719c2bc00008208020000721111edf444302800cfbc524501001987b7020adbfa2f0ba2054b8a8001128043e893ca65de4201020c8200332b0f0dc088d056f91bfb8f9625885448a1c261082ad9146c1d809b5010002251751e03b46bcbf5ec5699814516e47d7eb2a59e61c54000,
  0x1740800013e2eeb5c9f0005b6b64c114e00112a571af1fd08205959819035e992b2689da3799632e5ad37b553a05100011f240b147f00020a3e16b8d7000548a9adc192002250f08404e9802fb2fe17c0044a8961f0480731300321002040cf842d05c48a9111184c026fa52d1ec0be5c89c93a16e3246e9c318e0800044b05c31cb7c6a57056c5d310192000d59c3192c401700089512c060204950810305a0b8915223af09811809be93d817cb91392742dc6b8ce8de1212f0c71ba5bc170200006d8b68c718e00189c6a2b6374001d339e789a0b3f1c4665372701bc35c001068e4978c107d5b2b60a705f00112a2585f0b83c21002c26c4e41713a4882dc672b818e6c85e9af18cca5679051fc56d93afa1805fd8782e0006acdc9c36203380044a8965cc768f0570c8cd90c70005f8bd2fc16e0022584348a1682c234488e5c2109800112a2585006a0d80e00900e911f4c2040d3042c05c2e44e8b9939,
  0x670d41984ea54c000140568ec40b97085264e99342a0660ce2752a40013a273264540001d73c09b8a200089512c2c05c840915f404609092d2685495aec8e982b580ed5a41e41025c89c97370c5ecbd3015e626ca438a4b4cecaa13e0001642b2aa446b00110ba00112c102a4794ecd4f8542380d41b3b248a910108460b8df42424d3f32b65613425c7814105f00112c2ccb54cc9101a82000112dd8be511a221d08040ea8c413a100ae155268480889703e87f54c0100044b00884013a317689040824d0901112e07d75aaa01087c0e6e65530360981624680400112a25820840a895887c0e6241508580b8914260437c2929b803503217e609722744e4b9810020000f6b9002617c0044b2e25bd5d1b2174b140c8001da3c00c80900601803994020fa4f6a3195c31cd68130221cd8aa4202000225854040f99e503606a9402c05c48a8615004308c96c3e8800be324a70d727c540a20102de5c55d2c4,
  0x4de4a42f800896df0ca05f11a49c2c8570412d669a44446934480220908c9cbb7d3ee970208147c216a4e95204000225a102daa91e52a00a80d41b05a48849d2285c0805bd2d88124e002258902da16122846496150b785c2e21041aa4a2da002259712f28d12216f0fab01191772a524cb88003d079c09979000934241f7028ea1d38212ee0012e04849b2b4e99713f204410a3c2e200097271958780b880076eed41596f00112d2222306a08809ac04644f82304149879d250140b4e09da87d2a442267bae2da002251721e03b6101392a4748e9a7b94864894b617b631cd63d62a4000a21528fa788e78956825480027b9486499d34112a5480044b48ae5c210484949342d2430669683eb8f042fa4f6953932540e993e00112c2f87b1748414f93e4469101101306ab01550544860cc2204649a914a939947c10a4c9533a65402f8000f4084a916d102979c10422a40015638f08454ca81d33a47454096d,
  0x907ca4cc4d18e510760ed2724e89b0e91d69b9368e6324d04a680032c49938192680d04730eb68453c4e3451d6000cd47532e64c74b3c67a26c748001c3262394252f6770a889b4dc9b5a30e618e000f61ee0282e80044b3281243d92706a5485d3e90ac1512184900112a2582b0048c96025629a8385d2436dc1502d4985543c0b98ed2724e89b1718fec8c639b71ba2e80044a0ac15c5d25649a5c42438b028e213f0f02e63b49c93a26d1fd919b636e3745d00038e45635171000788e7b412da001253ba0ac548000580b2ed5dd85c29a00225a440b016508179028e1df082b0b8ed493800896999dcbbc06a1682a2447d21642e02b4205bc1097911b2683c01445a125d712726865d3726d252124002714de4a49a0003a4752579272689dccb94d504548e712700126ccb94d2a449cc912700038464c902f6535a894d001128784202744d9a03422fe2b57e95200112878420274d4da717f24e00097271,
  0x2a688ca80133a474e4cc508a27b4e70df1b0085a734271e53ce8b016a62a4130008945c89d93c5aa4ec003e87067c52c8810425c5cb81e02c8708e07d8f81cc8a1392744d8951d32da510a60008a1290e71e06824a8000480889700a8811745c49400002404cf59170009292605a13e002250424b8954409712a21582ba4d44245df438b72e83c0f0152e63b49c93a26cfa51f1772545ae5246a1ba56cb81b7362f59924576146544f94c4fad4c94015001128138474b0e31cc2340b4ef5199732724e89b1772d71a86e9672b645cdbb1061c5f88b8002d671d6616b00070ce20dd2ee000e99e2288d04caa704e84a89500004408dcb97100112db724304e1504c38b2a2001e52660ae1112684900112a2584308c1321025a1021245d3e68421ee114238485442b0550aefa50724444204c1a81b71810c0044b42009c088134428382c14d3d0051c3be103c171da9510011282c04f06a931299520a8171dbbcd,
  0x230c0ff205082109229f70d2180061632c46de1897526c5d17186828aca8b315a55c054004c92086c8dd2bd0180022544b48e13c282016d8010470850f4030440728f611c0a0154881602ca45420118bc8040000d40abca4c41542b84108488d269170887bc0a80089512c3d8158401602ca45420a7e50046082171219e77d0152108488449364c9d3040640cb92604c9c1be1d951a5bd600813b410d2d38920a5519c015001128769738404d9702e1136291a28430011284704c4a8968ebc23849094769362724e8758260009b5371d904000225a2302c8c9600815548ac2b0134200540044b04010d228584888381a9170921ec9424d0ae8401380602a27c060000665302125a2a42042d0064387b00a0060011282b84d09c04c1113e5808c95513b00c54dc495031a74d6e49920a7b40300089512c4106f0f615c1380c1e000c0325441c45cf2c524024e49d04d04c4f8030000d81ec2e82704c89955006,
  0xc493426b7c04c0980044a0d3080062982c658840bf736e8c9fc3f92ea4d8ba2e31e8518a2ae7668cbd9509b1962b6652cc364134001e902c8c9600814d88ac1b0133d41300044a896108208356dd139bea458407dc088620b818019b7572412415cb4992e5d601ba2c62054c0261da4d8762e05c25184db1a04c000d91b194e1240044a2c6589adc202b0120003416a864c218007123848290331a518a28f304c74c21b50264499a51436a4b60e8826000768ec84369450da92d83b010c00126242ce0218002a0688f19da688d344d02600112d000154880d420a4522e18105815000055f302640e17033aa002a00225826794a801b05d7248081582600019c3539d0f00981a8423d42a03f02600112a2588f3d3082138160270a1011ea0d217430036078a61502896d4e49360818528be154d78564b8768f02ea3b2689233c0764a2b4e04c0022544b0f710e16b9d8401882e06749aa1c1e08185cfaa17813,
  0x8e458cb115829653d8384a00112a25cb30e61d4250420b2e352c01b03c1308340b2c6588ac0f02ea5d09b0ed2710303605a81aad0311b253539441acf6604805e98410acac959291f0d2ded9d62daf786f04a000d69ac13110a0006711a3572145e86f148bf07c0796b0d68988830004ac94bdd6967583c8005f4cd47c06f00044c88acf0d800225aca372445612b4364168003b042645c2c80049a1894d07e0fae382b8008941f03c809007286102644d502c19a4f818dc4260d72c65602740d59ef4c8891a26a4adad04e00112c899b3568138004ef372af15d91f0980022544b04f080f503606a0f0f4a4449b09c118620bd0a1f31fc5353cc3e07d4d10a439c2a99b0ae394d61f23f4c8b373409c9420da04c002258831101ca3da300280604707a0d60541324406a0f62724522e1810581500112c2a826794a801e05b49a9142f0406d40980044a8961ec2642006a0f627042726915fa9f77d01802dbf6,
  0xc4179b9b7c7cc7f10a29a9e687a5842d0241f66906a0ab0b9f4a0285f35c2dcb18606909839b1d05608516586242cdbc0d2ea4e09b33490a79a3fb3d30e568d61ce39ef79ad3661c81280044a896f95c8c2011a099d0a4172a8c43a84a09c12c2103d3d4915c68600b61a42a8670aedc1f087e406a6a169170fb0b92142f0e70c13203349e7ce1884c04c002259e909cf982c8220bc18126a02078155e504e000f994caa40461f42a8674d480c1e0133d4164000900f81cd3183309c0f126a680c41783ea9a09c0022544b3d404d0005509c1802d8690b415d252127d33be598592c45d0ba8f02e420c379662304556284e00112c418c656ab24d9083001214d633265652441800226568b306f620514522fc0de0022591a222b255a9b20b400260c721aea68a5ada0fab64c285900112d2284049467c2e3b509c0022544b4890802584207a7d1c6a450d41802ecf30aef85b804e0949914c8450fa7cd2784c,
  0x5312ece5974270e18a29465e6c044d98d6180fc0044a8961a419a59530205fbb977f00ad0b80d26c5d0ba9381da0aa5b83f208468871c4578b15898bf196ac81500089458cb11b72e80fc871ab584c4cd90cb9680fc0044a2e8b30d61b2622c4c69b1430c2718d03f000b8ca28681e8b9c4d82a2185888696336ecd197b2a15a32d8f2cc3640a800104234438e22c55785585cc850540022503f0800601502101b25470bf98e522a1024728a41058148062b548d10e20ee5d6282b382684fe3042d20340044a89612df34206d4a65522090662042724d0c4191d5a1d7d22364d078056101c7b6d0432c4f503548935cf4a6c24a4ba13c288530aa159752703b49b0f0247344a29e06923547334109c0022583c3d4988088130807a505a4508415433b7d9dcfa1f488d0f007c6602b0108bce29ab15eab4270008961783024d48a0f13326208012c0044a89609c0c0478407a846c0b06c0d41e40c3fc91126823,
  0x49a9141e03d3d47a522013476800408540aa2904d1c402c468ef24a0e48c9600402c8588d5b8b5746c96290e194ea03a9362eac458a14b07e0024b38920a1d40005c2de8583f3b53ec0582006b3871f0399ab6912140b00089477925420464b00201ab0e4e2c3aa6c1065d09c13690a5d468314290c357baf821c415d4072000410b216259a2900044b0de411be11a3885bc1105c4942650990e578b146a1b25742680044b11e084b43ae5746c8d82ce1320007f2bc11e0024b38916641457099426c448716c57820c0044a0faeba100590425d09c1364271fc87095578b15850bf0ea002259642c46dd66ace2346c95d06f0012586c8fb0b20022544b412da9d5c207ea0cc313f649a0f0f50130227f90583d0ce1712324a084e641fcf3966e5c15b7c42e1a54c07d7eefe0069740ae5d49b1042c46dd6631336456a5a03f000468871c40e015c0044a0540cd2cb7c09281415cb472eb00ad1662d22049dac2,
  0x89512c2e869750a600f0815800951927e3d291076975026801090550b53bcdb87206c0cd218720009b02714a90a6b039000082109cb82500112a25b857c33ce1004e0b61752237c4960f4199f333e06c043975808c8361060b45d0768f026c07cd91b104ab1cad0080013c02b06c0012ce5824d53418827000945341ed8958fa0940044b566ad8b181f00112c04163208445592bd3640200044b0d8b195a1b101000225be6548a65de081066094f526204e100018690ac1910020502200c003e905606c0424d0068105605572e9402100300112c2d85d08b09801a507c08803d01f7d33bcb196236eb2c0180022271253ac622a07c0044b0c412827055488109f437d11a1e00fa2d010e3ce29113562bd5f0080011ad01a070267f8213e811a1e00f80871e714889ab15eaf8270008961742db7d488108250008960d41e1e94889341105b0c8f8412ba80808fc0d87d71e0940044a89612a1004e0f60fc2f060,
  0x12c27488330136000f11df340a0056800896ae1599641520015fac936a440f33345ce3f054000896444e2485170ad5649b21360024b4722aa2340044b4228082a8830001adf0cf311a1714d02d0fa7a81b03c3e6e100d82d001128138138a4ed61020333e0b42a836066930168004be9881e060000df125822046101c2be19e62342e3b50100022544b0c10800187b0107a91f835078240f4a4449a16c311247c2ea54d0640aa1f5d42007372c40dcd271e7f0390401503b0768f026c92da51753be738f03410060024b0d93081c80044a04e022100726f892c19883084fa1cc86203607926a055800942493b9962051685396e5d07693870c518a2af313739985b1863432c04000896101221e90b608809ba458080040a6c0aa5c5190a89601f42d095106e263948a15c52169083001128ba0ed1e108041936106000e99e225c9c8540008966dcd8ab312a000419ac364c4d8589510600163bdb2b528841800,
  0x32c5cc780262dc564b535904c001c490531ab70258003a673c1fb8931a5e19dadb2820fc0044a8404d89b9396765f4c6af707e002251c28406c8ab9b12c0f616835e184098000e18e45f80a80089624c4907a4d2a444380800112a258027c108002031060db02781504c2383b87a07e05001a4507a7a5220080bc12d2687b0787a8138134001502a8961362911f22d102268889c43564683982d4fc170ba1752e5215090d01e0c50c330120a3e196b2a22a00c003a45381704d8001200b42e2987501f40d81e75c258003b776a07816800896020168407781ec4b23e45a07839a024d81541b3be0100022544b9e613a1009b04e04d000550b4ef85483c3646c526abf0c42b4b2a9a77aed56488d03c088ba1751da4e242bb73f8f705b11034c735ee89613acc04b00089512c0a0833d50800f1240440481e036472170fe20049afa5de85515a234ba1752e426c7693812a2a589bdc364574d31d73c073564b4b,
  0x72ee641585800112c3d85851e1180044b0d4a6de28580660e9268630ee2403ea6907a7f93387f0e61182f2000660022505508c060078234581c8fb1722eb334ba12c36a6dcdb3136685707e86859eb88889191eccb0230007222082386b7d00e03b8001201f53483d3fc99c094620e6b002e8187361780044b1182443da927228d82a8824008dc0985800112d0082693c91dbd3e41222402807c0eca5114a8f0ba1a51a1de316825cf9fe0aa0f9082490a93ace39b6376af4130002344348205400112c220560aaa6de2a0e5520cc1d24d0c6118119f62586d4db2b75a258428000580edcc581e08c00225a1006c09de28697880f4ff26b026b010481e33ee641c0440000d819a4c06c0022587c0ec8c54a22903009c2ea193bc1550703f00112a258509a71590837c496f961003004e11019846010935e2a5d10220934bc40fa1614fa9541c1e0099710440e1602322a60fe28c5093237c710e32447b54084b,
  0xc815a7824d9c28021c83c07204400b937249804101b056a3d0104912c06011a2d4161cc3385b1341e0c798d56442a71ac83943158408726e0040044a713080769385e82680044a896fa1602594d819d5281f8750ee1e0962e84dc9b1389ccad0ad0cb6162580043d87ce26700fa12c0022589000224c3e818046a9cfa08c2bd28cafb9a0e6e802dcaa55c6b0008007d0161cc86707a0ade0ac0126002258180467d0388670b61e1591b72c4b227188c00112d478490021cd43a880b81c4090235800040044b3fc07d05911564ad0b187100112d35a5907a5c42c3c40e2060431f454b2c83385b5101e000ab2730588864e359031843b891da4e17a00100063cc6b1e10e000b31692b4ab83c000896a6833baa03e4455a2b22c61c400086964005c498d5b6b647c801001128ba0ed0e201c00c2092a0c49b1386f8bd07818d31ebfc3514938e6ed90b2d58e3180080063ac2cd706a0010d9f1c3779f0e02f000,
  0x1190d18486b0d747283a00112c440890c41c55385b4952c804a094260501a000894fd65a4207ec598ad1bd376fdd5e3f87f25d09b30b0120022544b08c00631c200f82503b0560ab02d47a945248a114c0c0fe1f4c581403c8b004a4d0742d4cfa5022241e5940d058f95be03357aac8e38bf3822f88e95e578b05634641a2694ce9a96c80040016336eb18198008941741c8348407790982c0e2fd40195e2befd9613f738e704e60be7f0af1fc9751da4e0ba1365da3dc0e9b772b33416000154ca9960cf1600740044a0c72c610009496f94bb37c33e940110400701c534be82bd2c89616336e6d96315a222b3cde81d426fd5fb3f77f0fe4769365dac41898a70120022505d3bd06804a13751081f09fe0e306e4abf58160b01c03d2ae579fb40c004fa134bf781af0c9641c2bf2c9fc07c2c6430db41d7f23b49b4cd2eabb4dbb34146b8a0f41f6b6d71aa8e00120022544b08c0ccbb3c5496df2103e5,
  0x4940e01b800896e45c92604502084087346ea594901c0623b4802dc5dc6201a0005dabacc28310011289fc201c24dc0e000896f144a0760f88a547a285281f44883000e0f41a8624d20e5f40277468304112c7921740e0070007f9281de0b60c00044a8969361003c07302d2640c00e174ef24a3fd2c81a1572be57a06ac238e2fc5f2bc03858d0620931609dfa90c72afa1fb1b7074fdcad3f890afe4038008940500e01e840155f0a134580c018bea7ea048ff0827ec109cabf799afe1fc81c00112a258287c10800a01e0700dd09a2c0aafd5d1bf6104fddcabf899afe4822b22220d00044b418e7d048090500022544b7cadf2100820440ae05ba35227fa060277020d0ab95f81a01d1018b16a0440a19f2224690995e5922fc5f11d8c8675abb5525a01c0044a8961702883205001c2aa4a8412a8018142bd2c8e38bf17c47504abc7ea58c1d3f62b4fddfc3f91da5d09b2ed6203d0038004268b008855,
  0xe61fc349fc76c1742f1382ea5d09b4cd06e158a3856000364c18f95ba1780044b1524455aab22ca1740015e3646c557ac937644454056000b95738f906e00225a9451e1a43e8347cadf125c630ec20914ba3522088139fe07a0d5348396fa1881ba4a33e16cc583500112a5942006e3b49c17426cbb50d18d0a216c189850ab2a8e38bf382cd41b8009ccc618d9bb0aa002258921221d838ba02be5782897d0d12a8e38bf382cd4288008ecb2ce49b76401440044a8960ea10209316fd42d85106efda5a3f72cc5a4ad1bd7f0b09fcbfa382fee5cb0a06e0022503a8650821ac338680e80015f2bc0dc2dac23822fe5ecb95be1440044a20f082299570840022505e84103605c0c0740022544b7c60c6101005a8b70531461e663480ad845850c08a098650ce1a43586c8e8e49b762caf5928be06e002258340fa20048a940d2df1f288274609c1bce8056088ffb9907a0e53483400112d35a9207a0d42d858,
  0x6fc1a413bc454e0f43ea6b3fc1cc09a2b0c60001103d2e2f103485b440158001fc49a0883103d0469a4208008960e904a0c0220440001b0287cc1d00010c1f54d0230009acff022046b00110008960e00903c498101e20696f8f94b88583fc06013a0c7d42082b03a9461c42d84102400225062840a681d1381dabd0c69835fe0e8003a7082f8c1d2d6534618338640f01040044a0823b61013826cbd01b98d08200225086840a68314a30e21702b39b0ce5d09c0ed26c4dd704e60d051431b180ac00225c72312618810ff0c8444b48635664ecb1c7963427033800896ad5590c3182c11839490c8002259112b45a4b32b359858ce3b1a6204fc3180089610439c7230cb54a29499871dd591620ac002251748404d89b8412b4598b4b0b58471c20800896ad4d71ca616b1ce384100112d268627d006013a0c0aca6843269082038ff2674961cc34a2a422048090008941f52ca69082038ff267498ef525823,
  0x41207c0a05c7480500044b06adf02482b0786340d82140a5e0202b5968469048dc02816dd201b00112d0605203605102a2d2f01015aab235c3058631228006c0015a2d2c318914008000225b80570ae88d03c00072ce44a706a00225a2851e1d81a03400112a2587a0f6e49304200700d5268627d01dd4d02703011d0622d7f806c0f0743f88453609a0d20f4c690330692d34bfd7fcffc191b02bc6c4d92c7664c98888a56600600044a8960f126259080f1034b7c0b0088b884703009c4122d4181cdfe01b134ff4c690306a188c1a9a072ff8193ff06a0022508211c104ad03284d082001117705d09b1381da4dd8bb1c61631019000896ad4e52c858e478208002be578d89b258ecc99311114acc01c8008961242b205440e9cbc03556aac8630c33806b96391f9745004f31106a0022595a2d244cb311156658e5d13f280c3c1a8001222401a87c0240442083c072928318627d0060139f40240002b37c,
  0x112a2582684013c2140b93c91e0600181a0d8038127220d00c07a1021ec45a6b7249804d03d07c0e12601349a188c1be853409c23a0c03cdf9fe18d0d240dfebfe7fe0c8af1b1364b1cad4002226f0ba1361daafd89315180bf9881460020022544b12804c22a590c460df429a04e11d0601e6fcff0c6869206ff41cbfe064ffc0980089606c3481e04e0adf447a36457c2e2cc0b48250581302600225a114180780f00089609df40142d2598109112348255d01339682d6105c05600225acc57072c10800896ad65a11a
]

private def stream1 : List Nat :=
  List.flatten [stream1_0, stream1_1]

private def exports1 : List (Nat × (Nat × Nat)) := [
  (1283, 0x4010000000000000, 0x102000001400),
  (959, 0x202003829a000808, 0x704002800860480),
  (545, 0x242007008f004928, 0x200182800060000),
  (1286, 0x641004c260004818, 0x200000000000200),
  (1288, 0x44004c200000000, 0x800000000000000),
  (277, 0x104200000000, 0x8000000000000000c61080),
  (1125, 0x174a3000000000000, 0x402000223480),
  (238, 0x6010000009004910, 0x800e0200),
  (230, 0x2021b0020d004938, 0x70400a0000e0601),
  (283, 0x200020000000000, 0x404102000000000),
  (302, 0x2c00000212000000000000, 0x10000003800060201),
  (306, 0xa100010000000000000000, 0x20000000000a20000),
  (445, 0xa100814081000000000000, 0x402000000000),
  (508, 0x13001000000000000, 0x800000000000003080),
  (631, 0x8200178207000104, 0x5000008000e1240),
  (542, 0xa030000088000800, 0x1600000000060480),
  (40, 0xb000000091001100, 0x44080),
  (25, 0xd000d00, 0x40060200),
  (503, 0x17c211000000, 0x700000000861080),
  (506, 0x8000178291000908, 0x700000800860080),
  (9, 0xa031478099001908, 0x80000000000000000000000000000006000808008e4281),
  (263, 0x17071000000000000, 0x205000000000),
  (237, 0x90a00000000000000000000, 0x10e0e080800060201),
  (275, 0x170f1000000000000, 0x204000000000),
  (572, 0xa00000000060200000000, 0x400010f0e080800060201),
  (100, 0x1f031000000000000, 0xa010),
  (35, 0x6020f000d02, 0x800800a0200),
  (101, 0x90000100d1001100, 0x80000000040),
  (22, 0x1010009000106, 0x20001),
  (161, 0x100000e0000490800000000, 0x80000000000000008a0000),
  (495, 0x1a071000000000000, 0xa03000008040),
  (505, 0x1001b001000000000000, 0xa00000000000),
  (524, 0x82000000b0550000ca104200, 0x10000004000a20000069140),
  (521, 0x1b071400800004008, 0xa02000009040),
  (526, 0x1b021000000000000, 0xa00000001020),
  (259, 0x10800000000490800000000, 0x0),
  (373, 0xc000c000000, 0x20040060000),
  (592, 0x18231000042000200, 0x802000000b08000),
  (658, 0x18231000042000200, 0x802003000908000),
  (703, 0x2000000000003002, 0x880000000000000),
  (750, 0x8000900000000000, 0x4400000000000000),
  (872, 0x2000a000000000, 0x2800000000000000),
  (282, 0x1001100010000000000000000, 0x40000000000000000000400000000000000000000000000000000),
  (864, 0x602000000000000000000000000, 0x10000000702000000000000),
  (874, 0x821000000000, 0x10000000300000000148100),
  (888, 0x21000000000c21000000000, 0x14c000),
  (403, 0x20000000204, 0x800002900),
  (264, 0x0, 0x800000000010a06000002060000),
  (476, 0xe000000000000000000000000, 0x10000000800060000),
  (532, 0x40014091000000000000, 0x20000000000000000000),
  (637, 0x1f0b1000000000000, 0xc020),
  (843, 0x6018000040080000, 0x40000),
  (839, 0x1e0b1000000000000, 0x300000c000),
  (901, 0x218c218000000000000, 0xc000),
  (904, 0x40016091000000000000, 0x0),
  (905, 0x4000000a40000000000000000, 0x200000000000000a200000000),
  (862, 0x6001000000000000000000000000, 0x400000000000060040000),
  (4, 0x1040000018c0000000000000000, 0x88000000000000),
  (58, 0x4000002060000000000000000, 0x100000000000302000000000000),
  (233, 0x6000000060000000, 0x824000000000),
  (480, 0x400000e0000044200000000, 0x8000000000000000ce0000),
  (538, 0x1e031000000000000, 0xe00000300000),
  (96, 0x810085800000000, 0x200000000000000),
  (244, 0x18009008870000000000000, 0x800000000804000f80000),
  (290, 0x8108850000000000000, 0x804000000000),
  (177, 0x110001f021000000000000, 0x10000000300a01000220000),
  (316, 0x4002420000000000000, 0x100000201000300000),
  (321, 0x265204120000000000000000, 0x0),
  (14, 0x1800f100600, 0x402000a2100),
  (788, 0x10009400000000000000000, 0x400000844000000000000),
  (881, 0x10400000000118800000000, 0x0),
  (908, 0x8000880098100000, 0x200040000000000),
  (928, 0x2420000000000400, 0x110),
  (993, 0x820400040000000000000000, 0x20000000a20000000000),
  (994, 0x10051000000000000, 0x200000000000700000),
  (291, 0x81800000010, 0x1080),
  (638, 0xe000000000000, 0x100000000000e0000),
  (863, 0x2001302b000000000000, 0x221008),
  (108, 0x10000002020498860000000, 0x8000020000880000),
  (204, 0x8000828000000000000, 0x400000000000680000),
  (379, 0x2000180830000000, 0x300024000000000),
  (160, 0x2423603800000412, 0x8000080000400000a2021),
  (137, 0x2000880038008810, 0x200008000000000),
  (240, 0x10000000000994809008004, 0x4c0800),
  (13, 0x89004f008610, 0x20010282000),
  (46, 0x842090000c200000, 0x2020000000a0000),
  (125, 0x600800002000, 0x8040),
  (106, 0xc210000002100000, 0x20000),
  (131, 0x401a001800000000, 0x2000000000),
  (159, 0x201a000000000000, 0x100002010000a0000),
  (187, 0xe013800890000000, 0x100000000000000000c002220000ac000),
  (384, 0xe239000042000200, 0x80222300098c000),
  (150, 0x30ee239896842002202, 0x904220000fec100),
  (393, 0x203089080b002200, 0x200020020068100),
  (449, 0x20400000000828000000000, 0x8080),
  (453, 0xd400d0e0000000006800000, 0xf0e000000000000),
  (460, 0x10c0000000000000000, 0x40000000000050c000000000000),
  (477, 0x81800000000, 0x1080),
  (557, 0x3027000000000000, 0x2080000020030e0008e0000),
  (563, 0x421000000200, 0x1120),
  (10, 0x7031cb880ee00000, 0xf0c2470500e8181),
  (199, 0xf031db088ec0240a, 0xf042470100e8181),
  (428, 0x86008000000000000, 0x400000604000000000),
  (179, 0x194001086038000000000000, 0x605010200000),
  (474, 0xc100013021000000000000, 0x30e000000000),
  (567, 0xa10001b071000000000000, 0x102000700000),
  (231, 0x800000000690a00000000, 0x102000000002100),
  (299, 0x800000000692800000000, 0x2120),
  (394, 0xa800000024, 0x1000),
  (439, 0x2600040a0000028000000000, 0x10000010f02201000de0000),
  (537, 0x20052000000000000, 0x200000000000700000),
  (562, 0x1b031000080008004, 0x400a00000101000),
  (216, 0x411051000000000000, 0x10100000),
  (213, 0x40000000402000000002ee00000, 0xa00006000002040),
  (218, 0x1801100000000000000000000, 0x400000000000000841000000000),
  (111, 0x861000003050000000000000, 0x10000010700060000f20000),
  (82, 0x1e2b1000042000200, 0x80200000090c020),
  (186, 0x4020001a031000800000000, 0x10000000000a600007a0000),
  (109, 0x84000000a2114848fa002212, 0x10000000500a60000de8001),
  (224, 0x11c011000000000000, 0xc000),
  (241, 0x80210001e011000000000000, 0xa0000030c000),
  (270, 0x10020a0210000000000000, 0x10000200100000000700000),
  (273, 0x40006128210000000000000, 0x10000000100a00000000000),
  (341, 0x41004ae0000480800000000, 0x300001000002000008a0000),
  (383, 0x41000008210480800000000, 0x10000010100a60000fe0000),
  (103, 0x23002000000000000, 0x900000000000000000),
  (410, 0x2012000000000052, 0x102002010000a0000),
  (413, 0x184030c2e8020000000000000, 0x10002000802a43200680000),
  (414, 0x42100200, 0x1020),
  (169, 0x600040e0000000000000000, 0x810000000000000000440000),
  (170, 0x602040e0000000000000000, 0x200000000000004c0000),
  (206, 0x868086040000000000000000, 0x940000),
  (209, 0x2000e0000000000000000, 0x40000000000000004c0000),
  (70, 0x8210000000000200, 0x2100),
  (171, 0x10085000000000, 0x2004000000000000),
  (176, 0x2040224002000000000, 0x80002800800000000000),
  (180, 0x1000000000049c841000000, 0x4c0000),
  (1, 0x1090009000606, 0x100000000060101),
  (151, 0x3000430001042200, 0x2804100120),
  (182, 0x4002420000000000000, 0x100000203000000000),
  (205, 0x2120000000000000000, 0x10000000312000000000000),
  (220, 0x60006020000468000000000, 0x820000),
  (45, 0x2120000000000000000, 0x50000000302000000000000),
  (200, 0x19001000000000000, 0x4000000000094000000),
  (214, 0x18021000000000000, 0x4000000000000000c020),
  (333, 0x10013041000000000000, 0x204000000000),
  (24, 0x981000000000, 0x40000000804000094000000),
  (15, 0xa4218f00090c2610, 0x306204a06028121),
  (323, 0x40000000000000000010c0000, 0x400000000000508000000000000),
  (335, 0x1004000000000000000091040000, 0x8100),
  (338, 0x40180000, 0x1000000000000000501800000000),
  (317, 0x70108900990c3008, 0xa04000802828100),
  (366, 0x7000700000002000, 0x800),
  (376, 0xac0024, 0x8000),
  (94, 0x4000000000000000001a40000, 0x8000000000000000000000009a0),
  (307, 0x84000000000000000001a40000, 0x120),
  (294, 0x7010030041bc2204, 0x800000900),
  (337, 0x40100810c8100000, 0x200000000),
  (364, 0x400000006020000000000000000, 0x800000000000a02000000000000),
  (185, 0x8380808, 0x100),
  (198, 0x400000001f0310000012c0000, 0x2000000000000000000000000000000000080000000000080000b02200c000),
  (232, 0x40000000a0000000000000000, 0x880000000000000009a00000000),
  (332, 0xf0318800493c2840, 0x20000000000000000000000000000000000000000000000d0800ca06828109),
  (368, 0x3000000030000000, 0x880),
  (374, 0x6020000468000000000, 0x10000000700000000820000),
  (362, 0x10000000000094000000000, 0x20000000a00000002400000),
  (158, 0x880088300000, 0x100000000000),
  (278, 0x90040004, 0x88),
  (297, 0x800000006020000000009480000, 0x70a004800000000),
  (331, 0x60310e00794c240a, 0xd04104806028080),
  (314, 0xa1000000000000, 0x20000000200a20000),
  (5, 0xe0310e80994c240a, 0xd04104a06a28181),
  (31, 0xc0000000000000000012c0000, 0x120000000000000),
  (3, 0x10900090c0606, 0x104000000020101),
  (11, 0x800000000492800000000, 0x924000000000000),
  (66, 0x600000006820000000000000000, 0x8200000000),
  (71, 0xc1000000000000000000000000, 0x800000000000000c80000),
  (72, 0xc6000000000, 0x400000c04000000600000),
  (76, 0x6213097800002002, 0x80000000000000000000000000d24160000fa8018),
  (75, 0x800000000491800000000, 0x110000000004800),
  (120, 0x420043080000000000000000, 0x20000000000208000000004120),
  (132, 0x2180a100000000000000000000, 0x8080),
  (89, 0x882000000000, 0x10000000804000000008120),
  (12, 0x1f031c91800000000, 0x20000000000000000000000000080000000030c111),
  (41, 0xe231897830002040, 0x80000000000000000000000000d04368000fac109),
  (86, 0x20000003050000000000000, 0x10000010700060000f28110),
  (88, 0x19051000000000000, 0x10108040),
  (110, 0x9d4000000000, 0x800000c0c000010488100),
  (142, 0x1800000000c81800000000, 0xc800),
  (152, 0x840800001000dc5800001000, 0x80400001010c800),
  (163, 0x10000000000594800000000, 0x10480000),
  (21, 0x4000000f03150080e00242a, 0x1000000090006b010028080),
  (116, 0x1f091000000000000, 0x1010c000),
  (73, 0x210005042400, 0x101000100000),
  (30, 0x10400000000018800000000, 0x880000),
  (77, 0x2020092809000000, 0x20000000b00020000080000),
  (107, 0x442, 0xc00000000000),
  (36, 0x3000000000003000, 0x900000),
  (148, 0x10000000000010800000000, 0x4000000040c000000000000),
  (113, 0x19051000000000000, 0x804010100000),
  (95, 0x8850000008100000, 0x80000),
  (130, 0x100000009006, 0x8000000000),
  (140, 0x1f031000000000000, 0xb0100000),
  (167, 0x8f0006023002892800000000, 0x880000000030e0),
  (168, 0x10400000000110800000000, 0x10080000),
  (172, 0x9400000, 0x200000000000b00024000000000),
  (44, 0x7000700000002000, 0x20),
  (154, 0x6018400800000018, 0x8000000000),
  (2, 0x1090009000606, 0x100000000020101),
  (7, 0x100802011400000, 0x4400000000000000),
  (20, 0x1f031000000000000, 0x20100000c000),
  (74, 0x1f091000000000000, 0x50000000c000),
  (62, 0x35000b0800000606, 0x4800040200000100),
  (53, 0x882008000000, 0x40020000),
  (67, 0x71008b280f000606, 0x8000400000e0100),
  (79, 0x71000b280f000606, 0xa000402000e0100),
  (83, 0x490800000000, 0x800000000000000000008108),
  (118, 0x6210200006000600, 0x8000000060100),
  (69, 0x100010806000606, 0x2800800000000000),
  (87, 0x7000000070002000, 0x800),
  (105, 0x20482060000000000000000, 0x8002000000000000),
  (119, 0x5200000000, 0x2000000000000000720000),
  (134, 0x900400040000000000000000, 0x40000000d00000000000),
  (112, 0x40000000001a806000684, 0x80100),
  (139, 0x4000000000d6a86008604, 0x4089000006a2900),
  (146, 0x7100010061002002, 0x800800000080800),
  (153, 0x40006199000000000000, 0x80101),
  (28, 0x26a0062e0000000000000000, 0x10000000000000000d40000),
  (43, 0x200004304749e806004616, 0x10000004a88160000de1161),
  (50, 0x200000000004a000000000, 0x800000408000000880000),
  (8, 0x400040001c03800000000, 0x42280200003a8009),
  (39, 0x400040005c03800000024, 0x42080200003a0001),
  (47, 0x490847800600, 0x100000001000),
  (27, 0xc011000000000000, 0x4000000000014c000),
  (48, 0x1041184000000000000, 0x108000000000),
  (65, 0x80009000000, 0x100000000020000040101),
  (80, 0x420a00040de806000684, 0x10004e08100000de0100),
  (84, 0x402ae0000000000000000, 0x2200000008a0000),
  (54, 0x10023042000000000000, 0x2040),
  (92, 0x400000000912800000000, 0x90080120),
  (93, 0x17051000000000000, 0x404010102040),
  (99, 0x2500810000802800000000, 0x600000),
  (33, 0x6100000047800602, 0x800000000000800),
  (34, 0x2000202800000000, 0x240000000000000),
  (57, 0x42100200, 0x160),
  (16, 0x802842100204, 0x140),
  (52, 0xc6000000000, 0x100000001c00000000600000),
  (59, 0x100400000000910090001000, 0x100),
  (63, 0x100410020000000000000000, 0x2000000000000000660000),
  (19, 0x2400000018812800000004, 0x200000888100),
  (32, 0x14400000000194000000000, 0x1800000000000000),
  (29, 0x902000008004, 0x4000),
  (0, 0x11109200d000606, 0x800000000060101)
]

private def stream2_0 : List Nat := [
  0x4ca64cca4979312664d5990e3609ff5eb936660fd9adc7643cd496f3f8e41ac3af23c31b1b0cf1a0d1f1e000b249fb1d80074c85c6d347c7d8d8005194caceab0ccd42e845058da280cd24d96e21e6b0b79adc7ed613f11e3f98facc800a334684288b99ac4a2888c06a0f55ac0b5b41c421ad84a02014001ab24095245eb936664fd49a9332624ba524c818435d9932cd1ca0148a7e588b41665e85880051aba8cb0a059900146958dc18f6fe628885a782a441b080c29e4465ec616ae0125f90878e81d9935b4650955612819019aa17416368a7339a7ecd1a19db3dc3b1eb12a0001c5fd5eb331900fe14068e85d03b626bc47895599756e885e12a001465a8b5e99a5b9af0003825e0c0b626c40028d6230c41e039252a78ac63dbf9b82adc08885c9a0f02141a61ac2021e3cc1e2031d81a846651230683275f1919f248c0028d0078f494dfb636c6618445b0bbb18cc0051ab434a530b0d02f76035dd8,
  0x3714fcf41db8d4538001c20d3922be19342e82d08b347607f065baf7600028d62d94697c340b2af27f1013331640010ba0b143622c33536a2d60590b20014667dca399b3f2524fd94b3fa534ff94f402545018b528c00519358442669702de5b9b29ceb257e48f6473841a32457c42e84505bb0c5a0028d25e4be70834592af885d08a0b76164800585b3ee61cb8e6b2400326843c6eb681e518001469840851171ed890778a010d6e64d100a000d028bb89c5fda634da10b255f949cad4fa83b0e112327225b25164bfb536a24811300044a765132f044a001a9b5170e3128b8006fcdf4e051600145a2e517a3091800519a3416c2e4cd5631edfb08506013826424c5ab696688c2c40028cd1ab2eaaeb9ccdc672bb234af9604aa088856109e04888050ec2d428130c294895000a3429d2312a2c4c218688c0d78f16d0434a0b5ef35a12540028cd1a0780f666c511074f13c861bcd90ef6020bf2c2f1d015,
  0x5009f98581a05098251d8dbb77add8000a33469854269473352f4979312664d49b94970071193b0b2940033366885e5200033c652c2c6a0014668d0bd3586b421048a78b0048c803525bd850286b11f8383b0630539d8000a32ec26682002c9964be34c83260c9994932cf64d21742282eccb343847f1d7bb00014692f5ecc69908e119367a85d08a0b668ebcfe3b00018ed400bd0014668d2b17f31ee6689110ac358542605146041d3c5020b01225106e10d6d03c8fc1c0593180d053957ca33d0978e39c292ed424c1789339164d1269371aabe19376085c6d1ce710df85e8b20014699532b1cc525cd46a0014648864599a5bca7000a334684a8b229d28c470435829792f9e892e1a0e149855f2664d49b761931039ff6682c80057c326cd10bbb0000d4da8b541887a000519a346b08800ba79334d49702ded60a725fb241a0612af7605380011ebf2059d85fd4e78e8a014902264da0a6542e844a70da,
  0x666898005d73d046ce134c6942d4930c469c896e399327a671cb8b50007ed02a11726cccc9a25001798a7000a334682d85c4a6fda66bf90c00c112dc82551441c83507a53895000a3420c45b0d4f21901227544a000a747b114588326068a01a557d7d0920ed24de7b88b5c460995965380031b4eb71012162001469868644eac6c125a129c0028c8650c73353aab505e0901ec7b8a222441a792540028ce571642984c47b822172b98b20014668d12ac6258955d7399a2ca574118f52bc42e46610c353c4b012220041a87614a158594e5b804c1ba5e56728c59000a3429c592534c54b01422510622f18281610c34488770d6c2af3aad4bd8d2d1a1140a7ed9a8b2001466b9e3299a0bd12800a3391a66cae95f2c11308c164ec04288b8a21dd8d4500e010d6e64d1002385ea7e5007a011650035770bfa717f60ed36c48c94894c9c591640028d30d0d61de288834f390c1b84355eacd6d03b7612945488e,
  0x4a404c12800a3494e3d06014f1458903d0720d44644a5b410d6ba5011c2013c06b61afd83087104b295e0a7f4f805c12800a3221666a8017b2b812dd23d12bd2403b2fe5f0c4ccf50eb5603cd09a37526913128134e5845a9a8094001963eae713cc070014660386c0c616b1348cc593341ddd817a6b4b81a92df1fb24825bdc5fd2422343cd6d43bc1374f0400407ba405ee24070000a3035dd49d29400519a3423931028501710428170489f124349bbaa1c34af3a428b1182f03a476577bb0ba96b4a03e17ec0028c99332c9e666b38316525eb3b000058cb39695e8d240015e3b8bd97a22c50e000fd9fa6929e4005e6a90a041101a04a9b12501d4f00028d0831175bd3c279834c21868a70c02303386ebcd8c2f3a504c22a4220430c309aeaada0500ec1ea497ee08d1319b33864c9f2854047a0e11bd392e9501000a33334b796e6b0708deb9550a002c1a7c27c4f45a910732e5ce113e00171cfda11,
  0x76f83a001d55ee568b4bc420b602929727666d8be4678c064008000a326c4d51b269b5b884dce8c0640f7b952120028cbb7c1d334ac1d5788bdcec105b01494b93b336c5f2304673205600051932a7ddc8ccd32062a2e17c0003001427d4f64f0c48c2a12466e690f362d36b7109b9d1832919040ce548c8006b5839acbc3a4a46482bc52320005d0b66b24f000526ae149c8012a00074d0dd725e6560840004fb5c50fa32792ee4b4bc7232d65ae1b21817346000049604ebf52b4f68c50f015ae286e0096a2a45901f3b902030865c60ca47bcf921374c04000519b986a88836c07e000bb179312ee41f000a326582d85c0c60fc1d83e0720d68481503204c055ce99b1ee963f200c920c5830afc96c083dc0b216aff14727913d57bd5254408801d8120bd2009087b2f7903010001468952abae6095fcd2c0dd70586c5011622821e4d04a0028d20204a1b83630d8a0ad44504307a10928451c9a1e0303fb,
  0x221838601313144d0c6b9f72033460000a34300729492a0cc1ee1a5426349c80c00014699933134a394001f73f0eb4729f61c8f716bb90320300003b476c3e0b4ae1164000603b943609400519a353365702f95e2c8128aa1402980805b0d991837573556ad6584110840f41e0981210496f2d08a2c203008a4a894b1e82c0404b0df3f94901e0e53fb25c0a065c7e2b05bc599772f3169c11d807d164c981000066ccf37d2f20028d1050d20faea33272c38909919212560005193ee64cca1f899ad10a4905212464d617074c562fdba51d631dd3905000660c8557ac46e475b8d2b0000730cfac446400387704dfd031b969c424005192eb334b734d704e1d03105001466ad63807d335c13962de32c0051a2765259583e0014668d4244a71ea6688a0c15cc1851d8a2c6c2e03d0720d4320658f6fe55ba62afa2144802cb9008c3483f7f45d8bc92e2560ec0812a43e548b523223286c1f3b918432c84958,
  0xb2eac53163109813a28acd54c244480645b58dd5208c0a81298ae04c068790fa1d5f002c00519a34180b14510c81941a83954c98812e060d2c5157849c0f79c0adc44d808c058501648790faf12bc74cb02eb3a20790e9d585402c00519a342d05303d0a41340601e00694d51ccdb980fc2c91035444cb908c6342f066bd2b40394dd1f773af98fd8d8c2e078001502931c06680072cea0fc0c0000500a1c70178000959892ec611e93d377a4405e0fe7622d0006093ca75970aea2bc2c8005190b802dfa00b0014668e8a014c24266823afa0fc3492e2ec62495c7e0a0fd0058492543010fa3204a5a8a90b41662c8881aa2e58387c1313144d0c6b9f72033412800a343e0729492a0cc1ee1a31f0000fb9f874ceb4da91f1b07d9ada397b8420c81a38ca3e0005191121e83606d0b802d1ae074973380f57e4b74a50f059c1182709c51a4c59c1c95e5e602c005192553350fa3204a5a8a90b41662c8b91aa,
  0x330630a1cb01654e0fd891c5e440b71132e1651d58ab302702aee178dcf28b48f9446889733e68e23d455800c7ac44e71c0946de0880b2000ad4382708fc0542564f80900f270250000d41c81e56a09422ab15661e00f000a341bc3025454c948218124a01140051a6240fc12c7b822a0046080634c6c3706b7d6acc0a8750c37752b8250014684289104b0f82286e562fac358158580940051a54cc6821e20118a90a4a8f0d21d49eb3d3f0cc8779996681140051a05808ee231b04afad598150c29512b86804a0028cd1a0dc08d2a3ed86733430843c402312814904ab4422e211646b4b71ac43cbc4e99de77c094000b23bcbcd71167164001722e52ce2c80021f2c8b91711de08a000530908220fc000450471ec4289012387619c3c1181a568e1ec3e38c12800a341b0386317d71f83901587cc4aee82cb88c6c30a544a41a009a500951dc42c11b3c07800519a34fb129ccdae60c02e3f98f77204280b,
  0xd22cf2713f280cdccd18c9602f066e3b48d6e005800a32214fbe4b99a9e8b71ad3587ef148cd0014643805b850a00fd1fc3f62385a1adac46b1d78d09c34e2700bc0007a26fc5c2462d00033568266859800a3346822828a2204eb7a814f6a0266a5ebcc05c4708595d866fc8694fb2bf12e2a09193aae1f8566c6b0e3370845b8d69ac3f47eccd18c332d25c8341960f786813fa7059459000a340d41ca4847c054140ab04a941526310261852902500146821aa60d6fc13204a0231f9358701560028d06e08aa998904307e9415262b0261a5320250000791f0440739340f000a340a00f64d8a210c2204554c1dd58c7b10a09455e151658dc250b3c4618808a5203c0028d650550abc34273c4404f0cd22166000500a612194568412c7a128119ce7f588d2ce5435e63ccf38f7162cc59000a321c0390430691f92e4cd4e00402560b95c0570cdf9c9f010344af48b713275a7c456093f9f83eecdd9f997,
  0x5b83340051a54c1913aaa40269031204a04106459000a334681a857c6205666aa60ca18c312a24c2ad53a31ba0404c2801d14020012d034809ee3f26c50141012505659418fd19c3205b8d538c3726e1b00450005009fb4268882c128003f07dda333f27e09000519a3409718ccd08b14566aa60c89d5520130480dee22b3098ad413b1c10a028480914e18918ae1902b81147e03c5e8790f9132e615af1b2e34051d9680a000298462da04e0028cd1a1202444282701583c12008006b052984a46616705e2cc0b8116d60343c87d0ed715ed49d479513b63f7179132e615af19a031a699ec00a0007e0fbc720ac0002585609d4a5598375b820050280c14214228000ca188b10250014683045106a15d530640ce9d58d96202771120de703c0028cd1a0173342dcaeae6aae5781e7f2096288450ee1e1530435b88f15208014136e894dc16544e6ebee4c098f2b5149bd92821015bf2048a7412a2a7e1272b5,
  0x11fe2c02b0ecfec7a800a340403686f56e9501e83c05506471800a3346929db16293352a5c40fa298168644eeae40200606e10d1ec18b600ae1b010001468058214980f41e4100555d12a0760df16005800a3402c15254b8819037b1d57229821c0f0160020828d0720f4482b70da18d8a5b155c232e26245ae02c00519a356fa6680600f4a71644f0211d44588a0160c55085b0b894df600a4c4194318624eaa915ac5163740a548379541342805714020281e1147f2ad1d60f8a14100bcac04179d23a74a0b0e83382508a3d4719a92e6d7c9035d1182656580a001466835b899b41ea5cae31b2be585088b83d400506b7141e2e5081de0028cd1a10a09266a7a658230fd19c3212b4b71aa719924dc0e30014668d07b092b023f27b500091961fa3386425696e354e30dc9b86c01140051a0500780526f08a05628acd0c43361ca8014c200592dc09c0dd5180a0014684808516412c274065460801bdc4,
  0xb3e0619626bca66e0e736f1d4000845cc1d4740e720fac6d303f177602e64db8ea0014668d0437f71526682b14c26eb20311d89301e57704c97c90584b7901894000a33468891aa223334b716f24167d97b2c282480001f83ef6519f9412400000e02185f890352ae1d80028cc0f8215d2668a014c2403907695cb415bcafca385691cb02263a90a8e11d9516e61d039c2be2e8af000390751906503a80034867cd0c720e40002bda65632fa8a62d0af001464844cd3545bcd5e396d844c005cc3a0739c3908000670c81980ce1e41b03aa395ed58d31b98530e745d3ae768f6be21fc0028c8af0780d5611aa2dc6af29b6c39c3f4005cc250738e86538bb58cba0af4528c5193d015e0028d4538fe2981582a4a81915c83708703e0c0a41f00028d06601638c0ddb17e01b55ba57084085538650ecae63f04a0160028cd1a0b89511e86408c10d5c8e300002c520e30429302103d0783d43686f4ae9680d80b,
  0x56e93031821c2189058800a340a80dc1cb62a244006d118add8c83d0caa9c58800a334684280b5633341acae1f12bc578e305406c0fc06820a26940481484ac322a54be1102550254f064392b7c2b48e581202dc6a89a32cc80640a3557b3ee34588af00063ccd99ea38c94a59fc718e35c48b1268000958650ecae62b04a2560028cd1a090aa138ccd06e10952a3b56e930131288321a98ac1c136230405682245b88892bb5e529903323244ac001f83ef650a233f33663d9ed413504ac0042f60c1f894000a334685781f05406e66c068216d144d2895c0ec240a495f06410a4cacb408133fb0e41943b57857315a91cb02406a8b796eb3ecbd960e41cc7f2a00af00146477db899b416825036a4740e73542400028cd1a4a9334324ae5732bc1b84315e290940720ecadf0a83ca471fa580ea8300ac1325f24128ede58480c2bc00519a34280536510780223f4cdbbcc30108ea4e86a8889202de5b80125f,
  0x420a00fdbe6095593fc0f25a6fce28bba46546a4d59b16ea5978c7a942ec0051a6a8d3cd99742fb55cbcb2c2a20028c9933287e0500a1117646ab4cd67a5f45d98b69ee0d068bb000c5d8289b100b720804305503ca6000a34198490d24a80a80d8b18fefc036ab74ae10810aa7832194252b92860003206f574ab41b84a1ea3480002a0371fdf806d07695e0c8211620028d0350722c43206f57210c4903d1c6a9c0f81b05418c3b24a4af0f8110920014668d0a60b690958a4c56f3341848c04218c3680254eabeba03bc48a356adb104e24849000a34ac52a0b103e06d253f01a4ae42184aa6cb543b092132a9d6d03d1620028cd1a0cb8c666aa71620ec1ec555aaadd26092132b68248d25ae448b70806bed74df8d200146b011892fed54959c53866fe919432945119033270634869000a3968c698d228aea4a18003fe8159233b1a04fc00519326659bf4cd3164ac0051a0720d458a541c61901eab9,
  0xaaac8ca21450014685d9f4662cc8a514300146a8e3202942ec001f73ecd0d9299015e0028d3f915f1d60d08016229c5300b5622ec1a81f05508a0807e0160028d28684b0683f0646122ec0006601602c0051a6191483286461d4f448a831620000582a03e06c58bf007a0d41c83b498adc10863812a343f09213209d6b8490160022a4521222480051a4a83483230c14c2494300b12c02c0051a1142be290a6286ac41a94c0d41d85dd7403e06e082607e026cb12a706e10952a3b498adc1328b8322316c08028b6819eb413362bc0014d350648a2947a82c9ea2132a845140003b832088135652c40028d254ae838c3247f820ae44d8430883b18b3fb55e934405c4a909fc1325f17756b1c32d65853505b3f1760028d1621775593d58437e472c5d592c8cbd961411760028c9936fb334c59640014668d1123557a66696f2dc54acfb2f658504b1000326650fc33d29acfdc718f2a40028d08010a12423836,
  0xec1952bab904212a3f1a50005f0b524205406eda53e512248488760cb7795c83b092aca2b0350f314cd1800a34249300392c46680051a4a81903cc5363a0f6e224c0425f00051a0cd1118a03b0da1e52a02a03695d448211231f98a8762d40028d5bd2d25a9538630ec9652e0212d20028d5ba5a114c1d8794a807df90482f8c04402de2d496410a5c8321d811e562d40028cd1a0e4051300928a8b08a18a43ee7e0c5a8c046938ca16a33c97ca5026334970d51ab2dc5bcd75e96d9689d592c25c5f47338f18034cb5000aaad20c819e001730961c07086680007403f1593817604c5a94a16a0014668d06a5851593853b95c0856f4afc469312cc544c029013176820a52b2a6e3267dcca18ba632c2aa990a735fca78d5457640be000a354cd09a156645d80051999b2b8c5caf9614e8b5000a356d833444602c512a0800da07d2ca480420d42425c5bc1d83a2a862a50cc99f728a7d0c833c686510b4800,
  0x42a2c7c8995b4050005194993347c94b028202ae1c33545b8da8140006c4dc351708820e180025846da59b80006c4dd1bf702da9029b100064dc237d2366dc0035a6b2470da800a326d40a4cd4f40614a5593646a8b735a6b24700a000a321983685caa650e669933ee650d91aa2dc444d716f357575b6102258772a71d51ccf29d61ba36a001f33e37b640881000b984b1c235337e6c8005190780f41d02a264a2d24a7bb953344ca05068206575835b86a2579aa2dc444d71ab961575b612c6f060462c6b180e74ee9dc1baf2dede141f23e4005ccc044b0d4000a34950398795731fc21c0f136292405b90469cd2683c8b105c35445aa6839089a34dd124a0d84a686619633e3ee69800519b494d0d51ae35665cfdbab3746fdb51a300146a291698342c4401690014684296934638c0f82a0374f944891bbc695f583509114c3c9a60ec1962b2b90945a40051a54ec541b86a5bd4ecd30000ccc518a86d,
  0x3303859f0bf001464332ae99a0ec244ae2432bc3c86d8af4d92c8911481d010a7b820ae4a19f83167de5819e2940500a000a331623fac00e92b95ccafaa652908932960050daa59046086400911489ed4588013270cd59706d848496378242002e6121258d44e1800a32769600911483e4a58213866acd716f2e05b888b6c2586eaae1b536a002ae9dd6f06e8df8c56d4e49029f41806e8000994115407354e7b71b4ef9ba8d6774001c3ab8200d41b241070c000f9516b684c8f9001464398670e01702d04890133411e440609315c9d339c52c135523866b8889aa2dc6d6ae8803ac26d071a33b40028ca9499a8204cd501cd53aa8c6d2e06e8dfb6a3ac000fd88c0c610a401d1be47a0d411b101570e9800a326acd71aaa688387339d37a605bc1d100146545a7b99a2644da051006a0d516e2226b8d5d5d6d84b1bc1ba73b1accb9dc3bef6ce70008ae244520144b2084a227b64c50cc81f768605000014,
  0xada484000140c61d8328ec57210cd301b054485448791191322b03c0280028d17c4a903c3c89b1482587c5aa07a19d260100426980025c4b2084760000283b00f81b05448544db40f2244461a6901018b10140000f41c8058ae930218215721d29db065aeb603f128b6a6980047fb620f43524c87c08490800a34950398795723e02204307b03d260a4136084760100ce3b00051ab7b6e8d301f490051301010f26d4119214b20500041014915c2404380c93c0b9b500008d2603c2421d15ca6e08605c13457ab8244a18813f07dc5f99e2420001053b4e14d98302609010e3c40c55d4c890d551774c4fb9210014644487a3e22015fcae3152be585352420028cc7f99a08e572594992bc1e4580e81a95ca6e55c10c0b826aa757108932294202580bf3f624446457c886a0d59aea685c0b71111cc3aeaeb9d8d25f4c09d53aef35e93dd202404005195173344c89b40a6a0d59ae2e0db09712c6f02fdceba8,
  0x55c10c1dada81226c0a000a340523ac1a100484080794a8698150630ec1955c8438ac0f12644c042231468100002987c0350720f52601c04292815c3e51a1d035091118ae40804312cb6808000b756f49087934c18c3b0ec2420028cd1a8fe76a669210e81d835020846ae8d32ae08754d089de12ca0c4888c3ca6acb7b656c648c908003d04b091b523ca0028cd1a3bc1903505b0f34a41d0178353343f0a47d20c1852845056eadeaba0467ed2cd4f3bc0028c86a02ea0c488271190b6c18234b26a0d5b656c648cef000a329722c4cd0420f017a4e3b40029ed2d506244d3000a349520d2860c820a11ab9b7210c90800a342140a0e303e484318760ca3b15c81b05469821a890f34d84604a89901a3b84d0ccfac0a000a343e2d88350ccfacd3000a3346953ccd0720dc215bd572930150f80361d0325320430420328960d0649409b14823036c4cc506acd71122dc446af1214227ee9a1210016bcfc1f7,
  0x5406e9428934aa4490beb2d27b41a8798324a0250745722c40002104d4bcb4800076588cd0350ecac890800a34950718790765a98a4530d40d5590b10016f62a0630ec3b008000a7802c080a114e2285880b001468b48a60211ecff92140482c3cc2503e6983a0765734f421c1051809c1e8100000523fa0b0000a815da550c8080051a1c607c1501b3da7fdf58352981d03b2a554e110ff800a341b433257042a344644bb6410832aa73fe0028d47f0720d553a3a7d618c3b0664af0f8111ed001468908794a807c1501b34c1d03b06a57211021aae076778b14194c008436a572420001e8355aa26d460273bc0022ad3b07893010a8d11912d6c06d0864a0139a60014680a47f0540ad2a06457211021c1881e2084da8160a3e0108760d4734e2a7f49aabaac83caa6b5507211a9952b1c0c42f4605cfba8330385a1921001466ab4cd2245b9af8f80000d41c83d49807010a4a056a361f08c0e81d8352b9,
  0x288e0d9319024e0028d2002c4cbdd73a91b036000190400c9100000376719a79bb001464cc19799ae0cc619a000804f8b242c40028d0961487fcf68070e81d8352b906e10e0b2d254e0ac2519a03e06cb100700001c21044498ae40e0210c8a2949c2f12023015acf8fe12036c4c00e0028d007aed05969034056122df24281d1fc588794a807c0d962acea9e2b065094ae403800810b580e0424987fc0003906ab58f6800a356f60a096148b496b4160900d490aa70c61d8761210014641d9210e81d8352b933407d4509011915c3cd538fe838fd823a60694d71aa3575169a0db7404b9b8b752fa484001b83d069400519a349516107995d54e3fcaf41c4cb224b02d505ec21ae3545a4d59fb7294d06dba025cdc5ba97d3340010908f2d2a2af9141c025f4bf355b99168e69606d2ed4d9a2d8ba5a80051935c6a9b4b682fa5a40051a8b03b03c86d8ac9518b89003ea2890800a351484b0a4bbc0405881f,
  0x2432b803caf2c4b502104d24e1d035076572ab82184a30620a0d03662c2393da8a04207d2a079aa71fca594141c4c88e4b01283e13f9cd38b566ed3ab1dceb0d9b692fa47cba55767ccb06cba0a7e384f59e7a6ef2ceb807001070b4a2b39a8348e5daab2db88e000aad50d0922b0007348e5da6d1560bda0d0014682604706c0196120d54e0c6a4a2911c23047b190da82ea682a04305c1b000a334682383600ca2a66c0e9772200fcae1052f244a5495f2f64507997d22ea99329616a4d71aa3565b8895da6d2d74ded59758eac772290014668d2c28392b80dcaf4a81e6a9c7f2652c10088fa9b05c10a0d001464b4a8a99b2ee444bc9132f6454be9176a500800a3520015c7f0f315d2a08f03ea28c180060ac5e2a8820cc49c93800498b6c0e08c51458800519a3505815c7f0f21b52a01f036a292b88c11f12c1e2a70caae58c84a5a449cd71126f2dccc09270006eeab1e830661c93b791983609914a,
  0xa35015695090896f4022b90374903225414a0028d029148224ffc1a0fc0d8002d48a426c14800a3401c4b8a514714aef0100521f8ff9ed09114c3ca5403e06c152935154a01b06a0ecc5403800a336b81b06d0ccc552b8655722c49088728852a26326c70470c81aa3566b9a19fc73e351d01be3a0dd41b000a3467aaa9f7320cbc90800baf58ce834b2fc384a2d553384c9c011c001464c838099a62870800a34240244421c24c8a214a64c641a19fc1623646a545ac66ec913ac756e0c630b100146458ccd3546acb7911740d98e80b1001468480e15fcc305db2f3e038400519a3464c4806f5fcc3266b243e0d20fe0d91626a8d596f222e81b31d01c2000ddd633a06d1d00b100146848c22b122ecc782e0cb1519699206c0028d2b965864017000a3346a0d30199a2284386a0cc0b81b035b1314c3ca540520a80d8bb81d47cc78a560618e2a32d3240a40051a5640edf58e303e0d800519a342c66689b,
  0xf2088eba4c26452f1c20c2de6a8d596e2d26b888b661b87f096a1441ee51cfb9e74265077181184eb0eb800a32176e8328686d20f89941b95146e000ac7691a012d428d4da738818483000519a3418c3342299a0700fa5a4981e5ff12738c5b2d71aa3565b8889ae2ded98968a2b594c4a5941658850fe39e328e81cf9811843b9d61e70014643187604409ab1ccd4e64b4da4ae1452bc995312965065845e702850a696c45c5d2eb981710f66d622a184f71da1072d80028cd1a1442a04483708752e66ac8320832d632763e2c0b7214316e2051000a3275e66d3129650507a143f8718d51ab2234d0b7d457403b9b319418a4b5d639e18471800519a97334c819864f4710a20f38c6a8b7111a685bc6d36671a4b4eb800ac64b4da1c669cd4dd00c238c0028c969511336b1cb29032b8969b496920a57cb59072da424b7973219b41cc6a649c994b090f2eabd12700152cc820caaec9c58214266e2093800,
  0x1886b8b816e3575169a15c32636dd00c56dc5f8969942889300c00075264064b233ab1863421a25a0023146c4343240038d73c63c64000ac67a2a39bd366730648c4190e7da53502ee46dca28e32636ca23a075316c58190646756b746143231000519a340120d2c08fd158108640f2932982b90840620b1e74bec2831a024e6444b49ae2e05b8b7912118572af12d41952ca59fb282e78be9816dc0600051932167ccc1ae356e35cf8da418002b192d368d4da70b939975db408c4040028c86708612aa9da4580838a596f3546acb716935c7ec4615c728e7c968db71ae84c78c573cdb8be9e7000dd5b897d2b80028cd1a020c3a66a020ec18c32cae618ae65783782c79cebdae4181e5ff5530444c8a5a4c4af2c31c15c2de6a8d596e2d26b888b661b84b50a1fc73ce85ca39f302308ca0ee7580880056325b179c095cbae5f4c0bb14545700051a4a807c0da8a84495c588217fc83000519580c562b47e,
  0xa342944109f834c086c5491295193fa810422500008f1288a58b094001072ebb4e1c6734df91a6dc36000519a35202668d8614294948e397e6065f4bd9792ed4508f118c3da89bd14a0028cb4fac72fe5f4bd14b66e2b8a5001464440d825238e5f981baf2f9bccbd39a295a9c57398360003736e873471800a3358c1ac7b69e60e5f97d3022225f59197b48c52b518ae6f4a88d80014644789499aa298b4bb9782940051a0e81962aaa70781bc00519a3408982b178aa2083303c14b05956aae8ea38c378720ca2200d81f572c652ba8a128360d71126f2dccc081b001464dd9e899a3625720e264528fd94495ec9a581f03e6d0ca69333a06d1d00d8000d3e2f9812c716c99800a3425840200110cbda41f5266534ea929244741bc8d818c3600034f6fe2e4ea8000ec1a9570220014668d0a81122585241a14b3363a87e0912b81dcaf04428c0c0740d41d95cc26b8ac283c9e7aa705d07132960804461fb,
  0x3370b90b33d0d2294001f73f13a1a2149232d046c000a356141f2066643340024802aa3c0ea4e08427c4a03d8a21e0302b314a00209bfb1221e18909f0000a0098ab4a0250002d08080d40aa480360028cd1aae73342d85c060fe61c82f88022c4288a0300d81401b0de139530645489d44a2400948d0058350160000a8174df7103031b1280028d2418f98340a84b4fb0ad530830ce19147ab35440801b84a4701bc0051a0269d4322a609c12c0d81b000fee1d858122b341b000014b26288910c17f18ac3b4deacc0981102a9d5220690a31f80d8000c418e1d27401e060002cd8a224430062bf89be1d81519a02c0051a0b015d530644ea04d23a4a02a02800519a355da6682d0141642e85e4a6010030084a49081803101703a3e00706c0d40c4148a426c519620841bc0dab909012a2a86a0eca9c4a11135c5c0b71ab22438cc097d6f227c4408c61576545368c0007d2a07937b54d043ab7583b803800,
  0x36800228c3a07a03d27183001468488908a0c3427085bf85112b60d0e8126269440001e439b1b29a0022804e49005547a9004004d2ec350e851000519a341642d00b8f53342daab062fe608a360362a044883880c358411a0dc1dc358e293726a4cc9892e999320150360028d1331dd701f80e2326ca8710009484cc0010e14a468004a4b804f477000a326b1abccd2dc2940051a14a4a44f828036c204830d0dc1ad3326402a06c004e41142167291a0363b80d8000840e52741201e4a4000780c31458d8351017112427d02c4680051a1dc44a288600eeacd530481dc0028d035c629203006e02ac4855a6407ea93158692240028cd1a9cc0ee3f4e70e0ad41ec518241803ba6602b86410264b881a6ea3183ec36077000a3429584440120c343bc510720f44fa4e02229400519a35392728851142940d835091146090780c01dc07aa68a09381dce614010a7389f05004e3547e0e03632a83e19b6170cb32,
  0x6de70043000a3578eea1a0292cb4d00003f04d89aba21da0028cd1a034038142404ab0ee66a4e0762341e84c3a0920da049041141478935aa2198606998eaaa6406d9936cc76d9c99421800519a346b4881ae21cd8e669242ea5f891ccb2e48a4ec0ed31a6298f8ed001466664cd95d2be583d71da3b400142280e64ec0002bc780af9d85d8f1d1215578086de78b73faf7a37bdd1da3b4002163fa80dcd9fd001464ca1934013365718b95f2c26657f7ae780819d87b8f386c8db37ce9914800280509a2a000014668d0120272461dccd926236571d095e801f504e0929200aa470a88dd4e0743fcc30c5ce59292c2734959cf25a7490e2e443c881ad9d6decc31881f45a0af2f25d43f07dd1e1f8001e3bc21f4891e40fa0005a0af3d84340009c20da704e5068002cc55d6faea7843c0ab80073ee84a011f73c8340051a1cb750699fe63c7f800037368ff40a84e490800002dc5ae0f4e800006e91dfe849,
  0x8f416c2e85f5560c608bf9a5c24c658831162a88d2fe5f91003b86b0dc38a78cf09df3ba76a664c80540d80025227c65a560e0ad46ec5109a9207e0150d699065800a341dc3c0fc49099826c1201e9686eb0d6102406e800a34214452d0091141530a01219196f63d5164b8e51142586f882e38ab4e58a4e556563746e800a341a482e22292e599920620a0028d01d02aa3c4c08561a3f00002003a9680e800a3404c08a5049c10c65c5107a0d620248114054558cb0014668d5a60ee1095445099a0f41e646130280484125a0c20454e5c7b1fa7312e394450384e74b44b0102481f962b1c0cbb0a6f8658001f81a63542e1b03347e00037c5607e00001c0a12704282627c548930014666683010c16c2e85f55621800519a350792dccd10020c2e05e54310d5582f306534a20785313187e3e710c9583a44d6180de7288a9cd0567385007693b06a4009c05eeb45056cff44986d3413a0d69ae2e4dec8c0ed
]

private def stream2_1 : List Nat := [
  0x8b6d3513905001466741f83ee6b8d51ab67cdb0cc11f73a4180051a564fe87e105aaacc4fa105001468a094b680cb50a9050004dcfbb2868063c7e000a321e42fd9d040022b7a558373352706a1032b81683d4baaca57adc04d2c021a948fa278bb311946438d597035cd85b60dd380020001f726eca1a05d319e37400519a3401a6681b8f81682fc7a83c96c1805c0bcb315082f828244480dd1121fd8730d0f01ad5625807a7b40aa4e7cea4c0881b0014668d18399a1e03bc3b61d140a202810b394273159cc9227381551f0141000f0939101da5d49c8dc3483d196396ea1491ba0028cce827064e674cd35a5b8b94e925f2ba75caf9602a865a19442ef86eb6f6e04b8658002fe121dc906216ba46e8005e0578b02f9196000ec9e97aa2a8000931ca0f849800a333a09c1943ee4be669ad21e440b71729d32ba75caf10d2c29c1fa3e0e39c81bf380e35d00eb12600110a1976e21800519a3406e66886,
  0x6526429c10a1fef588500029484e07944001468488854f43f08a5556627d08b800a3452c8a18f1cec808a000a34cb5a02152280028d06a0e80893710b5fac304010b0014668d49410a4844530192a378a1bfd81e09945905658cb4a390b001468c7a066404140051992c64cfc1943ee1e83803d0781301d2b95846acb81aebd2e89d597d1cce759f1981bc000103fd010020002dc5734ec3a0980014668d00899a0365725c95e1d0112b909303c4c0a061822a729219cc504994e79604141732d65851ca80de338a518f20aaf745ae617e22e701a6c5a8b689c04000a333a0fb9f899a6acb81ae67cdb0cc11f73a41400519a340203cccd20b2b8832fd95e2056f30c0861d207bfa564260bb2d032864cc593896145a5197e2fad3404000a32438d59aa6c241800519a353927288511539816a7a5a12ba7388120b2bd6e074242504991069600b996b2c28e5406f19c5295ed055cc9d54588a11f3813acbf466,
  0xaa0002105546a8dc0701b0014668d01b81d1e6668590ba1792d8044840c41847b53efe6de8081062257e8080014668d0088a73341adba95c92220aa795e07c0e08aafa2143b24e4b21992e063564c4c48091214a5e07ddeaaa40c2198a322ac25806860d4ecf90dd81845d9c99932e7f0a3340222438d71ab19eeadcc9842fedbc040008b7730c21460014648890e35c6adcd3ab3825040019d28c68abf917000874f1ae35ca40c818002965059b3403f84280051a640c78cc8e00004bc9b9f71ba7d9a0328b98340c4984672e10cc8dd001464d59ae222374c237a6de6d86e800a341e4042a70ec1c87600800146a49493b750404c00f0876992ca4c1251503683c010fc885d3b4b80348bafd6182788a331a387d004000a324bc9b994271336574af9604284f52068063c4f00042a3584f33c3214e44f000a32ca666a131c11599109e20d5d54a49091b23e4709e000428c78e76524280034042a5106b53f,
  0x28c03c074195000ec42c061ba0013e27e10a5180041412221548a8e0224940007f11a22d6e0804fc9f0428dd0014c20a08511a0000780ea541fc00519011334168330654b91b0041081fc2d85d0be9a004000a321642d2687f217042000a3346a1fbe95353342e05e9269a213be70362343c0401062103fc145ac2245404761aa743587f00146a2a08112221046add828534200437d44940f86d49011d570dd6181d1502670780392708d0014668d4e49cb252734959ce3746e800864a781083c46e494004e200714e1c04007a03d270400014643685f8a909c6e88d0e8a813383c01d02c6e800a3217c024348a909e6681711b2b923caf22e098979f892c8de5811121d3a4d69712e06b8ca83c9d6dee0592324a61c6e85526c519683da32c661d0b9f30467dce8dd000594b3bc928c0028d5d4b5a67d961170014649793692c7d66691121d3a4d6cae9d6dee57925960155ea1d95f0b810d8dd00058cb0bc8,
  0x95e1b40a81a490121690374a005eb4d4887a975218742a04d497c96270652581ad2dc6b88837737e604c2b751ba7a511bd55d84006e8001ba784f5bd47a03fd142fa1ba0028d5d4bc65247332d2a0001dfbd143037400519a355ce6685f060a8621c9311e2306e9472a029c0780e0fe1f20a83b07809c27248c1a05408a470f80003e0910f80028d30d0f21cc35a766169b2e20170fe0004487c0f21cc3594d4ec9b2e20170f80022831a09c9200a87c0232003c071c561f0005191181f0428890ff8352b4cd0921d0389d0900200ac61c3ee7e0c999626c5c8d69ae2dceb48e9bf74cd80a01892fee8d029fb892ce03687c001750729492b00028cd1a49c0f4262ac4901e43c01561b1412c49411651a4a8803a012520247026a54a803e1ca540005193ee7e24b5c935a6ba391d9446b9ca8000a350516c83d098ab12407902ac3492885a601fca3800a340dc1caac0f2c362804e4900546e92511422ce8080,
  0x2a920242d2c4e0dc28a514875a44a800a33468480074b091492a9199a1252b61c95c0b52887435c6b4884af2a0a91bb93632662cfb83c37f3125841998af50fc9d93b71cc4a800a33469274cd07d2b98444095e23c460910780f5868790d61cd562b855b145fba5861610acecf401a05440c169609206ee223f65249e8b6668c867a8953e63527b6248fd0767b96329f80a7cd9025846e7d16d7640f80051935c43a669702dce6dac11b2c60028d31f65e6406e800a34398fd8a81522241b84963ccd1641904287cc6a5831bb75edb8e1726d605b0b6001464d69ae74c5d2f68dd0004e09aa796682040051a1122141f2a1084a9c3c4516240d44624851c0541f000a3346a4903d9271464a079c472546e8427f00a04088f1ff2588014907d7512b07407c0028d33266284880000a32440d74cd6d65c07f800a35141868434a0b700988d02a05d24420090205690810014641e2cc99a2444788c95d1418d28e,
  0x54eab81403c9262763f4199281d24a8ff0337506e9491cccb429800a327e0ca1f792c1e8448850a60640611002a01d5d9ae2dc6b48700305eeb6390b64906fcc09eb43ed81e8bbf30c3c0793c50320028c87a1122141ea4028caec6a49635c5b8d68b61fe0006ed85ba83986a0003f07dc4e19437eeb45b0003b27a511ae813a0002b21b3d6efc4e0005b8940401464fe05c4a800a3346a3e4140be0fa6050a01e0384abf70720d5240154b01ac4e3086242241f000a3423c46091634b660b03dbbaa9c3889c0014668d0790f13344ab088863fe7288910a2744e0395b2fe04381151a25400519a34272464d599ab665750b10f2bd46c19022fe02a2510249743a2b454b35a8659d9af436584d8a1d43e6cd109b516c4e800a33468213f854e0467328d51295a7389d02a1d2742485157504e1498a0c699906d342cb44e000a334684788c122c3ee2c50634b66668859821b6614c312a0f42903554625400095,
  0x54efe01d81151b834460433a014c00519a341fe6683709410e572a77f0aba21caf926044464944acc6a4a8740da594fc13692c62cca9ae35b2c06c9d93d2ba1772220fe000b38d975a508df8d900057d7c1e13c4f7cb38003d87adef95f0011ce391eb2840028cd1a2cf3341c84f1e0a9dfc2489cd24c088159cf2512b28d92a1d04631a0da48824843480488005194a113666950693712571f826c7de4b4e925f2bcd71ad21d3ae583ad23a489d33c4284574afbdb2440028cd1a10b0666687f06e12821aa77f0ab964c930222304ec944acc6a4a8740da594fc1363ef258ca9ae35aeb6391bf3d71ccb3800a357506e9491cccb4b2800a334692dc7a4a2b702f0a6a76202e207f0e8a000baa510b0181d87f0014682883c54e1440051a49c3c0b28531189f84a88006ea5553bf804c0f20a85300110c218425b8941fc08002706cb2800118c682986d0a60028d03907aa9c78000a334684accd06e10c24bf8,
  0x1e01b55a87f0014668d05f99a14e5707f95e0681400e4b093835c5061a22d894511180d41c8f007a5198d24848ea84400710929408e94826e4bcb34b05a65b4c89a765214c003393334fd949ef2da0028c89110b898d71ad2cc598005191c18aa6698a32233ca44ae6732bccccb0a7e5200051926e4bcfb9f899b2ba57cb02ac644d3b292cc0019cbdf332f748690c8e4558001387be580ab6095c6798910002aa59b0491d0014683f86b0e69600aa4806aab55d2ac8a2fdc2404a06f8904188b01eb1a0ac7e610c2ece88c103077110dd0e24f4731fb422fe1953342c65250a14fa2e6f4e49cc74c1fc00519a3514186ccd1172b98945195e2301c835634923158150e81c58d8f054efe0405c449d24c08a800412513b4950ff750a85adbc652467140961861438490869003f800a327e09b49632c7dd3c9ae35aeb59c11d280e983f800a334683b8788a0c3666ce511614c0780e244a020a8800a21fc1c84f,
  0x26b6419d3a43d47b86d1cf8e65c4006363263099d3a31b66180011ec6d7e48f0004c89980a98300146a2883d06b8c6203f30ea0558d88050107042982001468c12502e222c1ec402e20028d4516240f41a88c548c683a86e5666080051a0f01dd1b45061a10c45a502ec1b038631a76b70bb00056ac682108c132fec09a8b51a074bb000a345b4bb44011714589035072231242a702a96035e2b6341c4b6800a3346ace97f99b2ba57cb02ec0dc21c500d69624e0154900d556bf78a20ee4ee2401e20c458ee82a939841983f62a44641d0e2fe2d1dc72924ecc999bc449989f28593d2824f9760005d9281760010863f0830790f92700f2fe0028d17106a0e41ea4856a9380a8714b18c5fc06b0d2d262830d89a22d43dc4624bcd1822c5e076577bb01c18aad68d319f860bb0008a2ae041869502538b8800a341e03b87f8a0c342188b4a0b70405c4a76a000b94e02421434d5c54803e034190765b400631,
  0xd6c6986888118c4844000a334681447a4b133435cae8a0c365784309022d2824a6251444603d6344743894826e4be580cc33269d9c907000ca5ee9917be41c8610d5e233000519a345b6669762e25fe10c7e4ad1004188092ec4a28c3e6372604603507203e4ca4849d2680a820c562503406e48e9b52be24b04940662d32c126ee01892807e19a894001464d690e22043e6696eaba618b0228430ef9dc1d21e8eecc01823127ecc3b8a3225800051a654c78f79890007ec9cb98c2e708c237830e0009c1f825ef54ce8d6304e44f798200146442d961233360c62621c440b816eaba618af160796f30661846f0330002f15e67a8c3000a32aa59fb3599a4e4fd83175e709bc184c2ebcd789ea3040028cd1a0e13355acae0852bcb88438a01ac3718330525c45883930b19842805032647103db3a2324d1983f64e8fe1979610764d80f0226b4871102e05bab11ac7f6ebdb2875bee31ab08cf1a6cb0c33f1,
  0x4f6a354588028603c9c0993264be052944b26500b86d4aa14c83516c042e8963520f80028cd1a9284864a8de0a60028c8094b6fe42f83e0014668d05c0bd1e66687c07c29c530535562500d02801c938212477f61e0838880d81c72710cb041acc1c979db2600488b106c222027ea912641e8e23f926b219979367eeb119035a4388810f2dcebdb297e18c7081c24831ecb31b193184605d1bad1b6024000381a033da38380014688f32c0700028cd1a050c4a28ccd9dc1341ecae9de92a204af9e17aca34f19e4630cb9fb1006b48711021e5ba79cb0637574c315e784f2caa80933012a24228430ef9dd4631e83d8639917bef55cc0d701200004a507144e4c8b9838471092378734ee8c20d31e31c00480026e4883083801d3380480300495e160853ea8720a2d37a887cfc228430410f1be57c8f806a8090014668d0288a0c366684309022e5725049514657deb07a664c611d960330a41372180028d257,
  0x4aa05d3702cc046f4e60d563cc84c98d700063c70b9d2f63540016333664c4402c0001281d41901e9392c82c05434d3da8b20c2004ce025284b091b520540028d1fb1182ff0112c366731aa9c573e399ce9742fa6f6abb9b65864c69800a33468e89aa35d4d2668e62dce74bed57736cb0c98bf0014652a82a99b3d24e0179eb275374f693d3de4f8bf4f6a2c400995280a80051a1187ed4a080102c78c78889412867cca29f51645f800a3243a6696e2e0d61c99bd1100028c8850e01041d02a99a0b13da8b100265029a8b066acb717039cdb05f92c900221c582e0580028c8913a61e4380710b41082084d08e0e816006adf2008082c0014642f85e0554912ab1099b388068171187ec48a5c5286943a080102438b7170a697b5c4b9319e0a8004571222a53da8d516200a180f1328154a25902e95444106c0448c963521280028c9933ee2147cb3e99a6a0cc1903545b8d738c73a5f4440000f315c488a9,
  0x38adb03e000c04e1104104000650b23842fc4b1a90f900146937309b70265a96022583d80051a5721cc3a2fea7620d62098b741c8000851175704006508703c0fa4806b0403e0f60e418c38b130ca0028cd1a0a2a9e66c931292ba4a0220e92be4a9214225289914b9603787a0f63506c9040f6001464871ab2221c0d705e0993341796e2e1575b612c71794c171ba3ad200130f600115ca18f40014664b1933ee6509c4cd21c444b755d204785eebdf2d6378000a68ac7683c8940002444629404c91e4004a0e41c62c07c000fe56e2b909a3c0328744901c98981f118a5c32800a334692e02299a1d83507495ca9d5ccafb7524c21e2403e9203e5534225284a1329600a8458831529ecfd88c04e35d2cb00c7003c78a6517e7a0d99cc1bce74de82a0014667a01799b3d5374f60593dcf44f82373e62ccfa1e20006b8bfc046cce60de37ae75028e6aa835c0051a614815ce9742fb55dcdb2c3263780051a,
  0x76194005c4a900381f000a320866682f0620a81f05d4b6010032420420028cd1a5431e42d8064b60f800519a341702f2a10540028cd1a07d3340200695d03a3ca4295e29c5305d0bc0c1fcc7bb7a0a80680e4989643287208703d6301f07a0f12407c15220d7f55c0f21cc35066422084a51325f97665806390009937067b482649f9e837a730d9c5a73a770ef9977b6084000211180840054b1ba640cc137645480318d6900c90130664dc1980051942252cfd85f09a130108760c61464045804c20d3727c0ce746d21e827e6f4e61b373a08400255672c88330d066c1d8005190ec1a82180eab808aa9c1f900b052a89642234c9914b04d2b88326e95f690d8cb01324fc6bd4e32f16c350001187ec6b8d30014684a0228201d8350744aa1f17f079aa6528992111a641883b532086fc3e0002586cdb6b6c38a41c00519a043be66d03a0b4107b0001001f0830f60db54ca51322966c4820f92583d1aa9b3,
  0x110001089fb1dc00532333b803883d99c32666c758ce1107a0de915702e01ce8c70020003083400800403aabae6fe31a226b46670c999b4227eec288866e7a0671bd384e003e000a90a040707b0001a821a5002404c33880b880f80731249c188213fb0e40016e44d072185fd8670014668d06792338e66b0d6100243b86b11860d3249c02a9201abf78a2ab4078830e43ba4ea7e4fe938309fb12390c2148033171ccd99327ca164f4a093e0240051a1dcc2cfd1fb102cbc390001161a8218674a01c80702849c1081ebf88a388c3380085095a3f08c0760f0e824e1000f80781748b0f83107f0e4002280778a2c481e8270d40003dce292338d280090ce1a4c1a640c005628a4806a19c0007ba2324671c4d01220033b124f61880702849cfe0210670014644708c07c0480baab4c85183580f01cc6a280650e20e41a83dc621fe40248692a1d79a3043e8b1781d23b2bbdd85adc5578df08e60ce00122c19,
  0x131441c83554e9203081554a9902186b8a002400519a34180310770fe99953ccd30714021037c952b9272a55b8940fc12f26d2bc0764f0d22026d8b39609ed40a8009193a6e14011c7de6eb379bc7e85a1a921c5c004954a42879f3009001824ea22176e02400519a3400666e460132b986b0895e1dc3586e1192c0391831c420e4b9fb0f72609d0129329424d04433010e4d8273526b08790e2206b45e83c07a65db29fcac4ebc5d0c63840e12418f65822157dd27e11f89a870ac0ceafd0db1b56429f9ee002000c9e36302309d13a31b6220001830f80003e0720e40004586a0e410c3e0600c4024441834cd8c7270155b81c0348805689ec21028bb8acc04800118024440008a20f5272b501e0383826a0f80028c8a60c01882f3ef4cc1ab1881508c2540780e0ca0240051a0121c84188b61ac203b86b1181eca75e74a09202203555afdc07a7e1220043e30b1104ccce19365e0040051a3309e597938,
  0x6e116288350ae0280f04a0c218d3aa7402403a0b8010014683101e070a9c27045001469520648a015c25acd8a2b70460601000f93782002a51a0300e10aa001f00004a15c25c514801800aa6f04a0028cd1a54d334322755492a41bcaa070c6e28cab1000d65601ec1a9043184a02a9d01280f01c9b2ff84504a00159bfb03c0a00f0000c018937bfbc62054590280700002704bc1a02400519a34172b9aab99a0c400c401160241c067087140370770d6c4a2888c06b8c52406102ac6c4003e28c0800742c50021400800a349415201202618433bfbb881080724e0ce0001c0438a01b8359830700028cd1a4a0a9266cdb0c33701c451072fec890280700028c8600ef334c1a66c63142570310d2b7257e4e1013744ab1a9bc03b27a81090acf251f825e4d859cb02802f19b8380014680483808810d53c500c218835b1b6251444003e06b79d24009001469282a502404c3086754f7102100e49c0e00051a,
  0x21e4388839405e0028cd1a26215c25ccd59b144460620c09bc0ad6a7e00942718d546cc4d232e0d21a23f31a050038a30800c6a544888587b0181004b0014664681299b23a1ec8f3e9242ba9722e66a5c8063001468294500c8cb93a863636201ffac302e129200520014668d0600c49bc0aa400955b16182801c201fda7434816196b3159a7ed0288cad6438881aa72818c0004b0ae902288150c09bc29000a334682d05f7d13363a25b060170154437ce0be4988f11851c418803a01a8a684e092c358d2485372527281592b39812ce75388dc388690500398da4749c14822c3d04004a0329510a114005191221f4ff08a584a54fc12f92d3a4ca13795c6b88711035a43cb94eb95e55c22cb041b018fa863784f1512222310f20228002d05790d2ea5e42a87d8e87ba18c0012437edd8228000a015122247022094001d003c0028cd1a99a0b4108590b513e3c8a614e01800bf90620bd50c400b622c1f025,
  0xa0b596524806e2400a92580aa3c43e440400763f47d0da24c3a4470100028d4764ac2403a00813b8342604e56c9383680f486072ea1f1292c818fb2d1ce0200051926d258cac8c99a6b8d692f95d2be580d92ce36c0e00007690c07e4449c1316b24806e0741006d8fb11cac0cb0100028c80899a0040e0590ba1792dbe900c0101883348400400519a340be668320672ba9723695e010424747d217213be74d02304781b0be0714d08310124ca6c3761ac680fc944912542382653a9591b8690e20f18dc3446a1b40b80f48e45c9b12f32a7e24b4b035a6b86c9d93d20f8cb5ce2be7857681c001019771f52c2f501f00001a03923a9404c0980051a828a584881c01e921348470f2b49868850380028cc7999a01822c4f14e298178300634b817800a3346955ccd0b61712dbf99620beb344031c4c49788b07c148259308a019197275026049ff880636188303fb0a86902c41765acc56680e40a2313a56b,
  0x4ac1d00f800a350500409614826c519ed5581e43c031b8b7284788c61e4940aa485260452704b098020005c509c0004788c51c0fab48484a0b481b84b00102165015118a3822800a3346a014cd1182401930f0662364a24e0620680ac9507c95924a930901d1690374a005e1986d2a1258ca1f735c6b4b70456dce39d69181a2ea81880030a605ba8450011f62b81706e9401f00001e039218330000ec1e2cf064001275300821300aa410620028cbf90b417d2d82f0014642e02a5561682fc1e8f420c3f08210009817878874ab00783d49c0980051a876c381401302222a1aa4e0e81423f02f0011d81303d06a93b06a4801e0381d81551e25c4b41504c0028d2ac0f21e18743b1140a12b07486a07d2060dbac05c270908fa0980003b4870540789049c1320481d0401b71244703e0028cd1a8291f2668961481682fdfc83c96e3d07e0b80a8f6c935581e43c5c562b0ed874949cb256734e70100452704c,
  0x325940c800a3215d6100d8fc1d02c1f83287de4b1ae35a5b9d68561398306185700016d204060af1f81448087a0dc092500ae0003a0570ae0028c890090b0ac60740ae160329f83287de4b13735c6b4b714275a15861e0c0b600117a233d2bb02c800a329f12c4cd0b07e0ca1f792c6b8d696e75a15c4ec721398306185700012eea058001464c99f83287dc9c4e299aeb497cae95f2c05547213983061857001469240154f8960400310512021e837bf360c2c0698901b42b84b660cac6fb1f6626481880088e1b42b84bba81600051992c7dcca1f8220802669ae35a5b9d6ba617d57aaed6d0ae0020cc7e0a00741007413a1b61ec471fe0c40051a0989200aa7c0622002581f656148fd93b66207c0048087a0dc1001281a148004198fc074100740db892238500014681884bc1acac0f9fb050c7d98c8032407c0051a41c7c58f84b0014664b1f714626c3d5c93f0af4b91ae35a5b88856dabc0c40001f,
  0x480174088395581483c0080009381e03d5ab0555604c0501e1fc0374a0124414204fc048464760920028cd1a87b4b6668121172512047692a1204658c4fc1d04005892c6b8d696eba3688c0b746e44902480012c2900c80f01c15cbfaac0e80e41e8354ec9200aa6c0ba1ac2e07156cad024819000172e285c00091d200110ba0028c80f01c15e24c808aeafa96811c1b0a42483b118d255a61c21c440d696e0b68bd11de543d46c56230770f20790b778c170005703d68c17915d5ea3c9df3bf77830c2d800a334683c077b8b4b40fc9492a15c1c83590115e248110db8352b0490e8ad02b800a3572a0c88c0b20ee030150a8c19818740da072185d441c525988570000c44025d4ac05c08c0d9001502a000a321d2668583f04d8fb99592c6b8d696e75a158a160c1860c40003c07b0640f800a334692703c07aab03c077b8b4b5674941181664a81f06215e1014660cc0c0b01701a0f83a06d4a106424430,
  0x1466ceccd95d2be5800201e039fb8780ef7160c8650640544628b5260440100049c0f0212d25ad058240288fc1d01300211e2a00c81fbe558cbeb4e3727352c36902a4594500200000a3e8020001dc35aba7ee96002a0e27a3759d93804c0031113826acd1a399800a0028d03c00515d605a600a1c5fbcb290205e41026112bf82c13527065024b23668cecf88df68a008005191461ae59cb49061681e03d0909caafcb59081625b5c635c064881ad2e05b8ae08c25c73e18a79740e85ce20f2927c46d4b8bdf1925d4721e6f5424800a320f01e80c5856acd70192206b4b816e2b8230971cf8630742c08126a4e25a27996ae81d0b9c96c83ca49f11b52e2f7c649751c879bd504c0028d53002494d48a8e9d8014465a60329dad5dbfac64b84491539ebf1b50581724e0c9b7e00a0028c9ae99a5c1b43692fa06400519054aae66c930b417c0402614c29c4d819bac9603584901ca020aa9210020c4103b,
  0x2fd211b23529064b802090bbec413307835e336353563262e0bd19a706e11998e90080023eb543700100000349cad40787082422c545c513446a1e58e0060028c83c08504d68ccd8fc1224107000622c545c513446a0bdbf0f0186eb91bbfad31a520427a83cd81cb18ad71bf0ca42ee980180003f9102e0a0120b793d8030c204801800a321041d50902a0681582301801001de00983363505e32646af95cc90a5fa423649067218833a35e3690b35a70c2e001800a334686c4e49cf3967305e00105e2b8170c29400905c0014668d052bbc4a609ccd8241224102349c130452fe5f82402b8008421c02604c001468458a85fc1480041d4b42680b81f4a01303a8120980028cd1abc00f01ea668aeb0a3509019abf06c4e59cf398260000f15850214927a83efb5f30240028cc7c8281682f8961491e84d8a33da008090260e600800519a3417d53049086109282a549c1d00725d4ac048090005acb4824049,
  0xbe44b8bf352034001b23662fc4b9b78120014660227d5200ec41a8f01f9112703d5bc10c06020491708d63666c84b8bf36f0180028cbfc8fb33438090b509aee197035972db217e0180028d00402a9201a80c1162a2e28835fc18830a81234ae0222d107758e3f1b039f6fda711b182d7002000a330496812999a03c1d84882693a3f6440e0030500905bca2ec39703585b8885cb2fc5f5b236a37356acd59f72ee548c80c0000f41a03e0ea1e2d5ab8ac24f507df60180028cc044faa426683b10620016c7e51e4a43800fc88ad53583d0d2b782180c00915d24090b85784b81ac2205bad45e20080003c5612937c50780c001466f804a040b08b81acc48242e597e372df1b511f0080003f55b02b205240350ae00c450a1234011272b501e1c0364124cf714088780c304d5c0370060028c84299ab4609848904010545c51351f43c061baf6380bdfd862810a4a10bbae09c09cf0080028cc125bd912f9485,
  0x15020c7127d2340564da489340d64caff60e2680b4134e20dc30ab8006000088134fe9392813a08466168d8302c71ec145d6b10c4f21758b8058003576c85d40b000a3304494b10bbd04c480134a0a672201235871ef93672fc4b9a90120014668d0041162a0418e25024693e93a29c05a4da504912681b99893304d68b07c680444d24ea2f60ce3b666ae2b8585b770a81c02000a324a6ef3108260ec48499c6a04c08c9a0e0941faa6b08607c1e815c889200201ac356ac0200021eb08b702314a0684001a0014680604d08f56acfdfd65883c8c82300186c3a80c0001fb0b11a93763cc99386680100051a006010450a1018055240350342a04185209c46830862612ae0366120861115ac7d826b46b083c02f58d0793d420498119cb7fc73dc88cf74e5f4de35c006000970238620acbb9786fcdf504823000d61ab91b170dfa2cb5929e824ad95a2a6f6de12200560028c929824b7968413c88048d6563,
  0x1196ecb717021c6b4885e50b75c0189eb460be8793bf37e6e5ad81600007c1e03d03b1f95c0710db12408800a320481d80657a9201800c49cad007871512fe22b88cc385b8b810e35a4400880c0001201ac575701e009000490031272b401e1c544c49bca16c0880003e0f4102b8b8814006000a334681c8420053352700f0cafde0c81502e1e03ba48502976b4d2d07c1d146c94b2a1615a49521c440b801cbca010005198231e8520960bf7f00180411428563ac506e00c000041162a041ac74faa041b8174a001000519a344a6ef4cd826b1c020ab0861280aaa68fc920370770d61c01aa66620ad63fc9702204c4849882e048064993716fe4d61a0080028c81235843c871ad01933402c2e2dc83c8c93d100d72fa17ebeae95c81900180030b07e0240028d25054804c020680dc60c02000a34a982424802aa3d320200d30a21e0900080028cd1ac8d336574af96000c3706b0ee60e4bc9800822850812,
  0x35272b501e0394687fc6213ef4265490054068007ee194368154cc0380001f07aae80780d02a05d3325a0da03400519078992ae2c20b18ba749943ee7e0881ad2de5c0b74eb01aa2d335e50dad10f8d5e8c82b50dc7201a0002301103a1b70cb373337aaf29fbbc82b6aedcfb30f99e10f701a0001c84256a938078658fe054368784cd5a403000a321680600401a0381425849c1081e03d9016995c06960d160418040014680930f09c018020040001e0bf8740e2ae95a03d0240028cd1a92801a4a8060001cc358264b00d40aa480180028cd1a00d38e6681502f3952443cb890823ece606a1d02c0489cf13a741f73f01e0d717021c6b488593517796392303d8bed7715900c0012c00690091c3c17f0e81c4092b449004403000a3204c034cd4ac1d00601606aae032878c5c03e2b9ae2dc5c0871ad22093aae0583287dcfc3ad302e98d098f64d7a45b5e500c0028ca48578045272b401e1c544c49,
  0x28c84603e0f66680f5741803e2662a0acf1761902b3a4ca1f73f04befc1a92206b4b797066f3ada2199bd5606f2de415b576e7d987ccf087b80f001674068782fe1d438aba56a0f406800ac8fec09a5601a1a52c44602a1212400d
]

private def stream2 : List Nat :=
  List.flatten [stream2_0, stream2_1]

private def exports2 : List (Nat × (Nat × Nat)) := [
  (865, 0x8024000000000000, 0x400000804000640000),
  (861, 0x10401043000000000000, 0x20000),
  (581, 0x1000100810000000000000000, 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (1186, 0x1000100010001002000000000, 0x20000000200021),
  (487, 0x1001b041000000000000, 0x0),
  (1129, 0x802800000000, 0x4000000000000000648008),
  (1187, 0x1800000000481800000000, 0x4800000000000000),
  (333, 0x81800000000, 0x1080),
  (548, 0x2c0000081800000000, 0x20000000a28000000140000),
  (180, 0x5b051ca1800000000, 0xa08108000f4d110),
  (549, 0x1000000000ca1800000000, 0xa0800000014c000),
  (317, 0x840000b053ca1800000042, 0x1000000a08108000f4d101),
  (632, 0x400000000000428000000000, 0x800000288000000000000),
  (1188, 0x700070080c400400, 0x8100),
  (297, 0x80000000000000000000d780000, 0x6800000000),
  (315, 0x2001a000000000000, 0x10800000000000000000),
  (264, 0x801190212001000000000000, 0x1000201000000000),
  (280, 0x40000000000000000000000, 0x12000010000060000020000),
  (376, 0x100510000000000000000, 0x2000000000000000700000),
  (228, 0x800400000000920000000000, 0x12000000),
  (191, 0x802088240000000000000000, 0x804000000000000),
  (62, 0x6000600, 0x1808000000000000),
  (170, 0x2000090809042810, 0x60000888000),
  (178, 0x82000000000882800000000, 0x80080000),
  (85, 0xc0000000c000000000000000000, 0x400000c04000000000000),
  (38, 0x100000011400000, 0xa08000000000000),
  (35, 0xc6000000000, 0x400000c04000000000060),
  (238, 0x1000100013001000000000000, 0x20000000000000000000000000000000000000000000000000000000000000000000000003080),
  (244, 0x60004800e8000800, 0x10000000400),
  (252, 0x110050000e199000000000000, 0x2000001c00d10800764400),
  (253, 0x1100500006091240200000000, 0x80000000005118009e6600),
  (263, 0x900100016091000000000000, 0xd00000000000),
  (274, 0x900500006199000000000000, 0xd10800040000),
  (227, 0x4800000000006e000000000, 0x0),
  (233, 0x50000e0112ee202000000, 0x1d00d10800ee0201),
  (287, 0x100010001f001008000000000, 0x4000000000000000000000000000000000000000000000000000000000000000d00000803080),
  (295, 0x3000302200002020, 0x100000000000000),
  (307, 0x4000a0000044200000000, 0x2000000408010000722200),
  (298, 0x40110000000000000000, 0x400000000000040140000),
  (318, 0x421200000000, 0x2000000230000000000000),
  (209, 0x60000a104a000800, 0x112800020400),
  (331, 0x7400242241000100, 0xa00000000080400),
  (336, 0x58041902100a000000000, 0x100800fa0000),
  (337, 0x44200008c3000000000, 0x400000804000000768400),
  (355, 0x4000510000000000000000, 0x400000000000000140000),
  (145, 0x200860086000000, 0x8000000000000),
  (174, 0x4c200000000, 0x400000444000000820000),
  (186, 0x600000000100200000000, 0x10000001200),
  (322, 0x400000000920200000000, 0x8002010000001200),
  (324, 0x1200000000065200000000, 0x404000000000240),
  (413, 0x60000000000068200000000, 0x404000000820000),
  (379, 0x620002020b001906, 0x800080800040200),
  (418, 0x9000000b021000000000000, 0x2000000020039680048a000),
  (423, 0x170d1000000000000, 0x204000005000),
  (257, 0x8411c5100000000000000000000, 0x0),
  (438, 0x104100410000000000000000, 0x400000000000000141010),
  (439, 0x14011000000000000, 0x10000000000000005010),
  (464, 0x80800001040000000000000, 0x20000010200192800680000),
  (476, 0x801380108006009000000000000, 0x20000000a40396000080000),
  (441, 0x138011b0e7109000000000000, 0x20040008a06396000080000),
  (450, 0x170d1000000000000, 0x5040),
  (256, 0x7011c622cf000d2a, 0xe040908002e9201),
  (436, 0x50109000c1004100, 0x400000000281000),
  (235, 0x244200000402, 0x200),
  (484, 0x1f0c1000000000000, 0x5080),
  (19, 0x700046000f000908, 0x2000900400e0600),
  (247, 0x20007423000000000000, 0x20401),
  (421, 0x740034020d004928, 0xa004000000c0200),
  (477, 0x6400000035004108, 0xa00000040060000),
  (522, 0x700046000f004908, 0x2000900000e0600),
  (15, 0x820006020f000d02, 0x908000a0200),
  (360, 0x838000000000000, 0x10000080800300000),
  (361, 0x100010000e831000000000808, 0x20000001200380800b0c200),
  (420, 0x1f051000000000000, 0x5010),
  (492, 0x8820000008000000, 0x40020000),
  (510, 0x8820000009200900, 0x80200),
  (409, 0xc10000000000000000, 0x800000000000000c80000),
  (442, 0x18021000000000000, 0x1000000812000000000),
  (353, 0xc2000000d400908, 0x200000000000200),
  (512, 0x1000100000839000000000808, 0x82800300001),
  (554, 0x200120016021000000000000, 0x20000000200000000000000),
  (45, 0x240000000006a006000000, 0x200000000000000020000),
  (176, 0x1000000823516d200000000, 0x408c12800ba9241),
  (224, 0x2000a10000000000000000, 0x200000000000000820000),
  (283, 0x200001c071065200000000, 0x404c00000f20241),
  (288, 0x20000000000068200000000, 0x404000000820000),
  (40, 0xc0006000e200000, 0x100000000000000),
  (294, 0x9839468200000808, 0x4480981800baa601),
  (453, 0xb23566a200000000, 0x4508890800fea221),
  (161, 0x20020080000468200000000, 0x800064800000008a0000),
  (363, 0x1803146a200000000, 0x6480810800faa221),
  (219, 0x2400000e000024c200000000, 0x10102010000ce0000),
  (470, 0xba3526d239000900, 0x4502090800be8201),
  (347, 0x88008830000000000000, 0x300000),
  (486, 0xb831468200000000, 0x300192800bea200),
  (513, 0x1b831000000000000, 0x20098080070a000),
  (523, 0x100200e0000000000000000, 0x80000100000900008a0000),
  (195, 0x101090001b871001200000800, 0x20000000002182800b61200),
  (199, 0x2008202a0000000000000000, 0x220000),
  (200, 0x40014201420000000000000000, 0x102000000000000),
  (300, 0x15801ca0000001200000000, 0x102000800820000),
  (33, 0x20082100000, 0x210000000000),
  (468, 0x801180018021000000000000, 0x10000000000000000000),
  (226, 0x4202c20000000000000, 0x280000000000),
  (6, 0x1000008000006, 0x1),
  (9, 0x70009340e00, 0x844000108),
  (23, 0x42000e0000000e00, 0x800a00000004),
  (53, 0x43008a0009088a00, 0x400000004000000),
  (110, 0x2108b00092c2a0a, 0x804000100),
  (10, 0x300090009000e02, 0x800000202000104),
  (158, 0x430009088a008a00, 0x400040000000000),
  (237, 0x800000000491800000000, 0x4800000000000110),
  (306, 0x1800000000481800000000, 0x4800000000000000),
  (225, 0x800000000493808000800, 0x4800000000040100),
  (463, 0x41c0000001800000, 0x40000),
  (249, 0x1040000930c0000000000000000, 0x8008000000000000),
  (508, 0x8180000000000000000, 0x100000001818000000000000),
  (236, 0x8500000000000000000, 0x400000804000000000054),
  (28, 0x104200000002, 0x4020),
  (133, 0x40000000e0000000000000000, 0x8000000000008a000000000000),
  (169, 0x1401100000000000000000000, 0x400000000000000441000000000),
  (251, 0x242200000000, 0x400000404000000222004),
  (261, 0x10c000000000000, 0x10000010800000005),
  (151, 0x4100160247800000, 0x800080000000000),
  (260, 0x400000000100200000000, 0x2000001020000000220000),
  (266, 0x4309962293000528, 0x4000000000000000000000008c00694000ee0200),
  (275, 0x400000000b42200000000, 0x20000008400000000222200),
  (323, 0x100000011000100, 0x160000000400000000000200),
  (157, 0x418db62231000140, 0x40000840041c000e66205),
  (223, 0x600000000100a00000000, 0x10080000),
  (265, 0x242800000000, 0x20000000408000000002220),
  (258, 0x82240000, 0x40000000000044804000000000),
  (320, 0x8b4400000000000000000000, 0x10000894000000205),
  (26, 0x4020402, 0x81080004),
  (84, 0x4000082040000000000000000, 0x40000000000000000000008240),
  (63, 0x4300430006000500, 0x40004),
  (131, 0xc000d08, 0x200000000),
  (140, 0x80000000c000c58, 0x204000000000000),
  (292, 0x84000000c000c10, 0xc000000000008),
  (325, 0x42000000000452, 0x4000000000000),
  (255, 0x800400000000920000000000, 0x1200000000000000),
  (220, 0x20400000000028200000000, 0x820000),
  (155, 0x40000002c020000000000000000, 0x400000c06280000000000),
  (156, 0x40180000, 0x400000000000408441000000000),
  (181, 0x40000000c020000000000000000, 0x400000c06284000440000),
  (211, 0x40000000093aa00000000, 0x828008),
  (239, 0x820002000000, 0x40420000),
  (80, 0x820002000000, 0x20400000),
  (321, 0x4002c002c000000000000000000, 0x280000000000),
  (350, 0x1600100000000000000000000, 0x800000000000000680000000000),
  (358, 0x40160010000000000000c400000, 0x684000000000),
  (284, 0x1a40000, 0x20000000000000000000000021a4),
  (289, 0x2001200100000000000081a40000, 0x400000000808000004124),
  (341, 0x20016c010c000000600800000000, 0x10080000),
  (357, 0x2000000000001041700a00000000, 0x400000c0c8c40501a2005),
  (126, 0x8b000b000000, 0x400040020000),
  (382, 0x200060020c002c02, 0x800000000040004),
  (386, 0x83800000808, 0x100),
  (389, 0x82000000000000000008c200000, 0x840000000000),
  (392, 0xc00000000002a00000000, 0x22000000000000),
  (203, 0x200130010000000030020c200000, 0x40020000),
  (82, 0x600906a200000000, 0x4000000000000000000400000c04694000fe0000),
  (190, 0x80800001040008000000000, 0x20000010200190800fe0000),
  (43, 0x80800001006000000000000, 0x100001820003e1015),
  (212, 0x80808210000000000000000, 0x200000000000000aa0000),
  (240, 0x108090000b047049000000420, 0x101800003e1015),
  (147, 0x6000240278000c02, 0xa00080000040200),
  (221, 0x1380100000000000000000000, 0x10000000000000000000400000e06204000565205),
  (243, 0x400001000920290000000, 0x2010000001200),
  (248, 0x100100414081000000000000, 0x400000000000000d45000),
  (259, 0x100110413001000000000000, 0x20000000200204000000000),
  (245, 0x1000100013001008000000000, 0x80000000803081),
  (262, 0x6108000000000000, 0x10000000310800005000),
  (117, 0x200800000000600a0000001a, 0x10000000000),
  (101, 0x20000008000668280000420, 0x140008a2004),
  (41, 0x10c0000, 0x40000000000),
  (32, 0x101000209000c02, 0x2000000000000000000000000000002000000000000000000000000200000000020005),
  (100, 0x6000000042006210, 0x40000),
  (122, 0x3002000000001002, 0x208000000000004),
  (123, 0x83800000808, 0x100),
  (8, 0x8080808, 0x16000100),
  (55, 0x70000f00990c0e00, 0x400a00020100),
  (29, 0x41c0000001800000, 0x40000),
  (36, 0x8100810, 0x22800008),
  (0, 0x101000008000c02, 0x2000000000000000000000000000002000000000000000000000000000000000000005),
  (27, 0x40000000000000000000c400000, 0x100000000000000000004000000006c4020040044),
  (46, 0x4000c000e02, 0x0),
  (49, 0x850000008000000, 0x20040000),
  (50, 0x60080008, 0x44),
  (61, 0x9000900016000600, 0x20010),
  (68, 0x830000008280840, 0x200000000000100),
  (77, 0x8000900000000000, 0x4400000000000000),
  (74, 0x400000000020200000000, 0x10000000302000000000000),
  (87, 0x400000000138a00000000, 0x302000000000000),
  (88, 0x41080000, 0x400000000000508440000000000),
  (30, 0x6000000000006000, 0x440000),
  (48, 0x400000000000000130a00000000, 0x10000000000000000000000000f062c0020060044),
  (83, 0x40000000000c000930a40006002, 0x10000000000000000000000000f060c0020060054),
  (92, 0x88180810, 0x40),
  (7, 0x101080d080e02, 0x2000000000000000000000000000002000000000000000000000000100040000020105),
  (24, 0x838000000000000, 0x10000080000380000),
  (4, 0x10000000000419800000000, 0x884014),
  (37, 0x38a42000202, 0x3001400000a0104),
  (72, 0x8830000088000000, 0x10000000),
  (1, 0x80101080f000e02, 0x1000400000a0105),
  (81, 0x2100200000000, 0x4c00000000000000),
  (93, 0x4000000001896000000000, 0x2000000000000000000000000000000000000000000000000400000c04060000068100),
  (2, 0x20101080f000e02, 0x20000000000000000000000000000000000000000000000000000009000400000a0105),
  (16, 0xe020118281a02002, 0x440020),
  (11, 0x30a0e000e02, 0x3001c00000a0104),
  (17, 0x200003020f802c02, 0x8008c0000040004),
  (3, 0xb03103080f800e02, 0x4000000000000000000000000f000c00000e0185),
  (5, 0xf00019080f002e00, 0x400800e0184),
  (13, 0x60000a0842006a08, 0x4000040100),
  (12, 0xf0311b0a8f802e02, 0x10000000000000000000000000000000000000000000000000000000f040400000e0185),
  (14, 0xf0319b888a80280a, 0x10000000000000000000000000000000000000000000000000000000f042402104e8185)
]

private def stream3_0 : List Nat := [
  0x660b00880c45111e7408384e1ec3c62274b0a2e3052b165a498932a295ecfc9023513accbc29aec29ebcd7463a4faba000c1f4c8a89095c6ba8d3e2200078232d57b620240ee213bc0d4191d46ee9f8368590787a1ec8608ca002d8db10012a42b00903b18e239de00330411835066975bb870c42001c9a224600c4190783bc9f6d402db620004e6218ca0200481d3bc0d4190337f41c12e8590da7a1ed8630f786e328008ca1bc31d67b5a97dbb2540140c4ef3957f00d436bfac4a036328000660b4ef1d701403cff5670011943dd4444786c380110181667425d0140ccfe25b0d3194004aac4519558870ace97c2c86dbf51940003305a96ceb869b3959c004a9955196334678d1892b38597f53d006e250c2fe01925b3bd6c4055f9c47194002563ee0f0079d7c4a002b38704be0cc16a5b3ae1a6ce5670013d1bd00dacefe01925b3bd6c4055f9c4759c006254b677805623bf2112cf9d7ace03cfbd67,
  0x33cef25c0141a5061fc01833c004a90660c9fc37688e1a405017046762ba0d4af669cd410219ec6d8014e2aabccfea5421d7717052f2123b099130a5033c00304638bbd799371582c576b1f2f8bcc001802e4bb58e0009523b0b4d7388e43899130608c10004aa5a8ba884b1b0015dd8caff1ecc10004a932e1ec3c4c4b1681623bad75440841ab3a125a498932af35dd803201a2c00005ed2a24257514e2aab2c6a8cf5b0c030db9baa620eb00cf0012a43d87888f54dd69692624c898083aeec758413e600002548521a81ef0d8d40003518039b106aceb053eb84350004a90f183c83447754eb4a8883567424b49312644c0b50ce6005b49f32e636661800003d0352b9d2fb3c7546a0009521e1d53adc1f11e848832a25a4989322605a98e0ce3aac00b6b061fc2c9820d4000670cd8d40c4ce49f33319c335730ce0005406a3002744fa94b1c00066cce33927cc21998b32e45358e2cb1a8350004a9,
  0x12074ef37706a43c004a98ca0dc1b0cf03a02004b773aa7783803e066dd8878633487a0348520b2f6c6a1a7636564aaddd19e0000eccc7ee1b4348171a8690ec9a720443d79b1b0f52c8d515943f5cc4255a3005c98910f0012a6552a383306a0ddedaac69d800005e75ce7421d63820ead2f30012a43d83d06a35131d2f34e5a49913063755271af30002708790f0012a4fe9e70a46900010fae73a10eb1c107568878009521ec1ed2f1a898cb493226069cd4116ad643c000cfaae8c1c9a220620c83d07b6da18d2e3da0d41a6ce0cf0012a44e0cf0c61beb3b764a80281f5953bcfe00b9d821e1b4348d4c3069c2931b3fb6b4aa959bb8b61599a4106eb467800952081bbc47a90350365422a8554a490f0f620979d2cab28a2b490d5cb4a8d590f0016bc41db02a0bcc0054256643e8a1f7a5443487800b46aced78832a043ed70ee648c98bc90f00164884add5d05546a0007eef68380cf0da166fd0cf,
  0x66f6e948000600d5fc9de014f7c0020440003d020000d096c198354bade836af300076579bdf0e13b4ef032066f6d2e87b0b2aa8ec800014024fe3b90193b40037a03afe2d8d6111cf7c0003006a7792d8090c8ee5fc3abaea0c5798000d096c198353b21c036a5d3b200254caa0640cdbd44703a035c988e139511ed2b172f894ec80ab3c5a0b49309d688eb98113b2002cd19c2a2b94ec8003aef370f05822c002548cf11c766abaf30e00d81b9160c67f8f436dace0282905907c6906a06934e689edb1bb585546780095305a3230488f0606780903b09cef1d48500cc193764fd3303486d348352329702046888b14e2ab0a694bdc30ef7cc03123553b69f2f0162458005542e05c0004a92d311eaa130264c6694800aacb7484ce30013bd8d9a78ca001c9a304440c83da5cb381a5820007e96c404e2103a7783685906a0c8f41d54fc18c1e4cc5e600087d57b62889c983606e1e818bda6da18cec800,
  0x5fe8bc000780f61e8cbbf901405ceb8fcaae8bcfe9d40185c0fc917a1354cd11170012a4b44f088f5f8981170006a0474f0ae1381e531c1f80008b81d7266a04709c1f80b80500bc2287041083a7f45a95311c07500170006234f6a09f9a54002549689e05a62394e6744c2bc5725f43e5888000dc0b84152a349770871545be6b99853e1ed75d88b1016a0b8004a92d1564764471064c17b8f6660cbd7d0b56600029553e639505779d727c2b0c8aeb02620ead228a540027a573adc43a950009532a8b41699e03b8765600c6a8df544729c594dd9be36a4c99d2f76922da7a000ae68767431c107568c880072e0b80b9a4566f28eb90e1075be9782e0012a6cf02f05c0daec5734c65a0b4cf0ac03b077130264438a756e674faab91b53226ed983461fc2e091b4b05c000cb87b0f0e5e7854ea7c3f07e0009e8de83d09c03a889798003c0764318660df5970180d5e6ad70107ba527780500977676400032,
  0x756750078d10001a4368364b60cebd83234e0b88b8d16089faab8093a87f50f9701063c441097ab2644d14ee7b861c688001e4fe4d50f13445ad894e03003c4004ecab25ac005735d938078980ab0c48a80f1000644d1553ab33b07900011c270d40350640b9178fc10430b0dd3ea82e1868b6e3ef3cc791802d6be577883ad8344000f60dc43aee2ed2a8601882ef27c344004a92d03b2ac969b673c22388329c3089833a6235c8feb6e5f55e05a0b535c3459a13e1ee75c6100065f774d71545be6b8004a90aa439985dc35c5516fb11000acde53f91060280bba53ae43ae50fcade3087e00045e20988d3e639505779d726e2c49f0ac5d6bb44197cb64c7d9d14e45e00254caa2d25a2d9d609e03b0770680c61c0298570640d41b02e9e8a8d3194e1855b8de1b637e5949910e1a2d297b9d4165685888009520c9323f901405ceb8fc3225386110eaa75b8b4968ac04c8771307d4ce8dd9be36ad245b8b6,
  0xc61bcb216b06c0bc1f24c0da1a47939372a2384e565acc9c5061d71040286a52f34869c870ec2604c98dae0a50424870006da9500782d3ae5ac004aa492782b286d21e93111bdf0f6590004aa4960d8f024a0c21b6b290f49888c1a87a0f67792dbba7be02c32dfb22e00254caa0e98682961f49711c1b4273c092a1406c5543086887b03a04c0490f210402ca4297be7541e1d7beb7d9fcdfc2ac5916f0f100183acd0d1000680d59a765633c001ed3cc0306100095305e0c0cf84e15cecc28b4a0d817c291a218c37866c0764e0e41e05d69c611de012fe1d583101edb817000a520c83dbf80260250fa1d11c308004a99541a0020f2b4a96e854470660ca138f1726e561406d11c27214d7b05c6a07e11710430aef2ab84507e1082e00004c04c63002690790008d8de92ca56bb0076d580bb2b191c99a4a598704709c105465fcab329a20ee54f0b1f658788007eebcc380d17b20c4191de4b60243255e,
  0x21c160321fc4b605c1ad90460de84709ca886a2c890e0012a6553abb3f11ebac270790a1e1a481040d6d31de4b667080107b376e214911226b70ab92b4446844709cb325a4761321dc5a2b23ea21c000368610d096c1ae256f4034788009543c4870de0de18cb590f06c0bc1f24c7f0074098093d07f88b859acc350eb9a705ac6ded9592ab6b06f00072c1eb0122057025c8b800954928f056522e04c879e80b243c004aa4461e83dbdf498164f31e801a03dcb1d707845c004a995492e2383684e928f04281bd3b4ef035498165550c21a21ec0e813ad4420801d42ad0a41e1d7beb7dafe3f91bc00254caa0e17e62390f49909dfc3b91840d61400c0b0779d19f9b4d6a0839000790a5e18823396e0899115b855c95a2211c272cc8ec2604c87756422ed61ad9272423794c29967c3706f0009521ea23d5d11d664761302643bab21176b0d6c939211bca614cb3e1b84ac00129256a608b8009532a88bc47,
  0x5c3782b8f10de18c33603b270707941eb4ead60fc211f84381783603a04c049d407d4703da1d43e23817000756fe00783e6dc438004aa4927800680c4098082c8780f41edefb961f804eb50096dd088ef03c2a8f0d3e90f3423f0004a9954eedd5c4701403cef1a46dd4541e3c34fa23acb9692613aea15962a843c7e0000d03c92d83521c0d88886d1f8db807d573ae2384e02d4e2f28410f20000facab9311c2713888222e75c16b971a83f0d40fc00005c083a822e00254caa06d1b12cb7ab3e95aec4474976dc0583eb2b55e9608e138209cbab3107728b41691dc3b099130b1f5929e542c2f659f533a2186ecc81797d2444004aa4927803680d6f4438004aa4960d9249e01e24380e8130127781ab7a3aa1c02c83c55533eb507a0f69f537154570238419a034243e8356da9c2d4788009525a2781691dc3b0498741121542ba6132e660991305cb592c1bea6c862887800184ee5fc059019595d1d14,
  0x669413212bb5706cb49302d44448880095583a8cad52bc4ac004a933642631db9200634c11b099cf84a71110012a4408721041d902a6476019707883798544ce41b4665a49816a3378419cbec27c6c199be129a1c8004a90d88162386584f7c6141513385220dc292d24c07696a21ee75ce09310687ef619bc2004004106672fb1d56112ec5dcdc9095ff3387b19f65243c000780ecec1e68830828cd2adf0bde43c0027c7242386f0001bc43c3786b0c6949b81e80600cc0600d02496911dfa0d21e9fd0120004383d07b1f89481802d06675cef009017671fd06c0d2968878000e03f07e000554e743600c6e0438000f16e0780362aa0ec3ca569df0160c1fd0fc000028ef03208275de65e00ca3c80000c01aee8788007242706f06f0d6949b803001ae506f0001bcdc0f006c5541dae5a523be028ed83208275de65e00ca3780000d018e51dd0300e09486f00095201b04c470a985413e1ac3a24c4f09f,
  0x2a02e56394024000790f20001e84e39c724278ab8001e424c4f08772572c470a0a983c80046c00afd1ce3b60ec02cef0320829f93a8881e40004f09410ee493a08e0789c839000954048178720de1ac31a523d00b4198083ae7700801501688ecaa0a0f4379fd5fa0f61a5da8f2c1cb416990b0240008395320cb209594e1e4000790724a40cc169dc3ae054058097f4e52fd06c0d28292e00c4461eddae0f2a641c9594e2beb2c390005d0ba8d392b000a794c927222002f75b91673a4878000e41c0390009542703d392444885518820127790f83206620d3c0f20012a6550f1562fe9ed4190160f60d1de1bc0c8198824f043d554cf7f01d8390083d03c91c2331061c8004a99558403e0787049907955f106446f03ae3ae4aea69692d44c0abe0e5a0b54860f20012a4cd9098c6402dc99531a6c0c13597c2538ab8009524aed5c4733866e0d9692d44c19cbec27c6c199be129a4ac004a90e826c40065,
  0x44421004a1f19c0003a9fb0147781a8337f4338358634ba9506a1a7a92c6cac8750012a4293da6eedd5bb03600e1512f9e00d8068610ce0012a65506f5623ca0c8828341d4673da7f40d8f001a444e4c3c0325007704180a4541d40003706a7700480a4448a83c083500338004a911c1d623809015844f322a0d820c673da06c96832bcd078112e22553a6e5f015371a384c991301d85a4b519c33641cc99bc2c8ce43a80095224c3988311c0c017e013c2e5d2d447c16046a1e02a72347099322603b0b496a33866c839933785919c8ce0007781abda7f40d8f001a1841b01cb9d9d00443a8009521d44709c0e00d81a83900600a828d188e544ce19b83608c991301d85a4b51166720f087bcb3266f0b20cead00e40056436c29675ce96c6d80ab2e63165dcbb34b2c8001c95cb11c200790090148a9cb883c143c8005ea3bd82c1ae191e4002549cf88e010f5854bff060091571e41c12902d0600cceb9dc,
  0xd618cfda5f3ca950178d47f469ea4ded20c0e4004a9954ac623c198340e40480a028799ba1d74508c03608311c20308b97c140c5c11827b57101b543c0496a9c8d1c244c8980ec2d25a8ce10733664cde1646720e4004a99541c01b8093be926238116e780a910d1c264c8980ec2d25a8ce10733664cde164672608001debe60d5fd3da06c5ac40179072f6d2e86c0720001983272f2b40d179000dc9c9b92034dc1c506c99e5ac004a911c2030c839010068f2ce86e03466319c836424cd9082d25a9f6193bc2619ae1509924b41c80013c798360396e13a111811072002548528c6f580203a06b4ecee0540120280a1fb0de5ad1808ea88e5d3d03107400045076445512afb970625ac003f41261d4381fb0147781a8320663c8358634be7a01b00872a7980886940a1d4000f222c1b1555290f63c80009f13c97c1b3737b21a632a05a64458003924fe3784703c986dcdec8110da1a5028f20001e84e399,
  0x1682836aaabf41e9ca1e1000770193d90d81a5029f90007808700d0181e9ca07bc40025041de0d34a4f08000600d5bb1dc014764004a9954656364470f42711100901087cef1e810625c1986354aa85fc90e0d8c00d11322603b0b4d73a50538aaafe334c64b91950012a895b1b21269d699a20003c8358631f87a12abfa01a7810661734ec6ea495932a0001802f4be3f0000f13c00bc1b3da1e400254caa0de1c2238750f42715190e554e75c922205e1b006082012021bbb0040a87cf41322605a4b5065107396b9afebe35a0cd172338cb83a8001f80bc1b3da0ea00067075a680e4381fb0147781903532a24c7906b0c697cf2a5401079aca8690228141c8007aa644c13921bc628358634be794041e6b2a1a408a0532a0025507b104a88c88009532a8470808c600c012a20081ece7b94c3201decbf70d81a52f9e940a152990d463665c8c2cb58a544c50009542483ba1f544200c100007424c1c86f,
  0x12a9258364927808706d01b3b40607a45e309ca2080102943d8783aadd15c03c1069b93edf82444b147a8e376294004aa0de1c1258f206c1e8872800012a83a8ce3f6028ee035498974358634947941b0d40109c4f306940a046caa231bc654cb87858469f072c920c974004a995492e2383684e9261406d3ccaa80407645e294801092103a214ade6b855a68ace6b4534730e91d4a652e8002444b547a911d03a0005e3b3465d178002444b096a8f3c20003d880724654004a9012781fa1c888e7780d0d184e751ca1002124221403c0f61e214ade3ae9f5372b82ac684aa5e011c67041aceb2e65c991301d85a4b5563bee29496122aa2a38528009541bc3824b4980d81aa493b81b0049e60ea00254c1783149e13c288520e4023f40ea654499d93c21ac319e80108101b22f05a0cceb9dc02002d11b960f40e4003764a802818d957f003034a0545e0031025f72572c4e2040007841b3f70187e40480a,
  0x12621c4f2b8724e506f27fb962430b3765673ceb88fe2e4bd4ab8004dd18cee0090147eddd8040161b1dab77126811020000674a52f86c4dc000500a27244b0004aa0e01bc1d07549801017835494780ee06c1840241d00082e0e8960368300101bb732aedddfa00c01624c4389e3bce486f27f064280486164bb3cc362b57f03f577af52ea0e8004a995481432aadbe30660dc1a4ba000673d612621c4f39244f3e4080ce0012a41d52788e01213bf42ae7821409310e27806c2972572dfd231a882381aa2e3b829404454934028613970d98292d49d8ab27a2b4a08af28651459947169ee92c0012a4b5447264c1d828f414a000670a5a680e84988713ce491388e02c051b99dcc320d41d0007e824c4389e72489ea208e9f204004373455864050353b8294004aa072974022807e876449a4c14a1ac31a4a3d00d896008446e7806069414814050390004383d61741803406396258000cbe0e34e4196490e,
  0x45ef54801082130a56f5fc2ac62400032066629ea9890012a65507115711c49c274090a03625e06cfdd25bda02d49c3552d3af0a69aa5c0300290083ac228a0aa94e10020d61aa32a21ed65aca1bce506d0d21aa6a1630b9a7a2ac004a92d511ee913230260195b2d6502e46b93a2ae658df98969c2e4004aa5547b2e286a0caf6958bcd45f789020009532a9eb27b88f4b435427028060055c585075c3683c4bcfdd25a5ca4f8441d429100646991552b253951201586b183b15144eb2d650da230354d40ab9e6c729f2ef3022c4b6b2f1560025496a1de3b223b03264604c032b65aca05c8ab1ae55ccb1bf312d3855800696d48db18369c6580019632861db09570013bcd42e45d24501d0009532a82a0392580e9ef9570087ed0228006c92c358631a87954180810e4390e039000ae56108c50600254caa0ae928362b810a22043a835000010253406cf544988713ce491389002cacdb9863408000abbf4,
  0x3d9715553fa498f6958e0d03402404065a680db0c9db3bef343c4c6079789f84c7995323072d51b4348af4cd9bcb49611471830a5ef3591d848cc64e21a4002892f25dc3f8592f45840025da9f3766d5b01890012aa5ca5e06c92db9bdaa6c05a9686a40275c0c00ab8a9711403ac2220ca71555501ec6f159172b15621181d4002553d64f74b43505d028060055c54bc75eca83607c0b52e24b72e0e8c888029c554acd325468043b228172b15621181d20025495159111d652cb84e520d40c6230356144291733cd8e53e5de6045896d65e2e4004a99542acfdc4701509cf49dc8506254886b0d8aa8f60089861ee94a4b06c3447410820042614ade6b855a68ace6b4534730e91d4a6455800344978a7280314b30d4291000351400009557455685f9b6f2d0200034e350c50007ac9ec349ec010624f283607cf643585f1a8960d44c55d2b30a71890012a65525e88e1ae13aaa8501d8c4bc54963a0ca83c,
  0x2070a4075120580680452b9d130d008780f752c07000954fe1ca8163ae8a041daa2fa5b0160cf152952cf05f100ab416000a2d4a2798a91520006f5d2a2cc858b0a905800254caa2125453100e010466744c30f01ecd5dfd05835d2a59e0be5a89813255ac699599b2ec2998e80e0012a68bc472d44c0990e91ae002548710ae064eba6179a77aa58270bf7c8b51302649507482c0012a4388530697c9fc39502c460eba28106038d582c0be9528b0d773437ee0cd52ec038004a92aa5a8d595988e4c89832819e3d857aff1be002548780f6566e01662d54e19413b274c046b8009532a8418530a407a82dd87e2ab500c168c80b20c811c0106af653a8360b00000e1bd30cacd1602235d00dc19aa5d8070009525a877dd288e3f8991306524ec7b13a63c5daea0d7a3e4bda93e224037cdab471ae000d10ea000538aa959632cad8d0af1d20000a00a3aedd0168da0012a65507188e3a6138931d50a03605d,
  0x4508c2e65966a0a72e41520025496a88e4c8980e90ea00254caa7acac15d4470600bc1ad3b0fc204ee50d5041503a814014060404183ae77cf32848320f03641a6e69700886544a8b81c87615355ab15301a6b441c80095266e0d90788e4c0b5169ba43e47db3963acd8600a90012a854839aad589688d307200254c1b33a66cb4c472603bd7d972274c819a14d1520025499f34b4c223c1b2604c877afb2e44eaea0390012a6551eb738fd2238700ec09d583b639e1f84080b01a8adc400808275d3f81005e7b5b806c0240025481288e09c1ce097ea0129d88e138038440a00587a4ee0a915616c34ab801c00254caabe4fe6f9bfa7ac931323db12627a7ca6e84e1b06f27f44f86408428522dcd0210385372455800b281c5eb09313c89f0c8166e62a40000a0128a8160009532a8558d21b4778f4c470b77cdfd3d64997c849c186e80383586ca88f6c070009526892fc472aa5381b4277b50a1021a7,
  0x2aa538d2ac70d2816990d50012a8369e6010481159e51aa37c6913927cb55683021985e96232229a348004aa29c55561ac7210480004aa4be1b4f30083ca8ac7d8d51be3489c93e5aab41810cc2f4b119114d1f6002550fb234b55680ca1f600255197352b1163ace198468004a92a2424a810812c2543f0760ac15c1983c07606c0fc63004b79eac476e6010658ca3220980ba27adcb39c91a132e535734d1b526f4dbbe57ccf74530fb0012a6550d53223481100403711d6aad03f4330aa0d72d44c477dd264a5e86f8009e6c50bd0d70005448495021144cdc1b76b8354004aa32e6a563ace2a8468662c42a144cdc1b76b834800081100f56e58ab0012a6551eb738fd2238540ec09d23a5205a0cee59d73b86440abb507200254caa0e311c0900439e09c1cd2d0e01a80a5c57eb4eceb86d4f60f12f25c496dcc5483abdb744a7159a64544802a255cb21652cb4021d8d29a818c3543acf66386058a812,
  0x7b4ac43c0361a3065c5bf22105220d10998d0a60d9692d56e4c9986bc2d70a812d9920600039213c1e1ed0367145ac0d0324607700a02e0012a5bc3720a9306850120012a65502e6e511c2905701d09c4789b13b0a0090391b4010ee1cf06a0d1eb27b1f64ddca3923f64bc693c55447a693831a681d834c296f2f570ca7fa62022d4a2b3ca8946f9593426b56e80e000b31669192b20025519929a0ec0dadd3424e4cf3731be304652d52a042268ae236e4b9a8b5630637c000df5d037c0005f0c097ad11390012a42a05b3d24dc0007e1568ac3b00873616c349e625e00255081322f15ead341f6002550d20ec609513997aa1f84402d44075c0b8d20012a6550ab78aa8a23d27a6909deac283230a53fe191a41ac31a5f3caa00041973506a4f3069b403eee94f32d4348001802f8c819a1371f6000a8151590354004aa076dcc7d8d2500ab8cb9a91aac6c8c2ce2461a4690009553bccbac559654491800,
  0xd2968518004e49e4418390012a6554c147672223c18008d94170397ac1c0fd80a3b80c8199c97aa020c89e57283793f8630340f12286c0d2814170009540d41b9c7028024051d73cc724fd86c0621c4383707a0ac03c1957242393d381088045b38390012a65509b07311c1703506e71c0a0090148a1181c93cc7ec4408311c0c70506c0e29003d87897d83de741933866c83d370cb068b48ec1de4c8b53acc10ce4d8986ac83e451de89d2a58170000e07ec051dc064724041e50c60e5c909e0f69ba948360da1a4fcb67c1e6886a15122a65d658390013e4474c30f69ba948360da1a4fcb67c1e6886a15122a65d65839000fe81c9fb014770191c90107943182ea893e5373da06c0b8004a99541c63182e88e23aa24fb03071c0482c39279844083063828363da5629543c60f06d064cd99c20ef3a0d537c105a4761322d464eb23391465901c8009532a84d857be60cd321c984e0600d0088513e4f2cc3,
  0x3480b9de01402c04bb63921c018bb547a644318de7248c42508e146e04f681002e002550320661051f1c94a475c360080e01c5db2b0034655d83700f0e48473814580f40bb6702e0004d8d22be0c81984147c7253f2754a41b0048880e21c1e68f10ca814690003bc02805809728fe8e487b0e00c5ddbf947a1b4348a30c682b07a5c2a641c9590b2beb75659972be00254caa1a4010be8320661051f1c94fc9493a86c010024470711062230860f3d183478ab1456420a899b3388169b9692d4ce6fa1761a400254caa12671e2380a016026139c98500c4250df47a1e03d89e0c72f9dd0f18cd06496b8b6e0e2a33c1a29041cce19b836186344292d23b0b50ed7771a99cc6b1c275dd60440ca970be8001ee5f19996b226d607092568a38400127248d14be00050ea58d816b000618c229d53049cb20009558396aad02184b4000397242386f8000e0948239c70127241884a1477e9c903911c3480006d,
  0x6fc1383db971840003d09c6fc99c0488443e0b8004aa768fd04e08eaf405c228413880b82edda1001ed5737e13205c004aa560ed840d0805c0025525b0b6ae9db2b01022000bb7e7f07103c06101aec00b80095405d1600a3a41001f24b4921800b8009532a807c4740452c2f8655ac92dda843c081002744c21a03683a7389c04905cae11113e28c52b0b6340b8009523b876166642048004a901c04a238520aed99f68540f41d817027bfed960c00402e348ef00a016024e483147a18c613b60e0ed4c8b9246223807a2e01c0004d8df13c1e06106c2be1a451a5cc0c10c079d7184001fd0f1094fc8af8009532a84987b096029dcdfa18511c9687084e41ca43fa5630a21484a33919a0cb8a71719e0d19b8d106e351691d85a876c6b672384ebbac0881952e0c20012a6550320661051f1c94a41b00e8090e01c5db09bc1e9f93a9082a223aa2083111843060f15621e1d699c3374e4b496a6737d0bb0d2,
  0x88f3d48010202e2784d89305c1305520b4921292637a2975880b8009532a82e24b88e100270bc2978102184520296c56012184ac4414e02862a8550001381e9110c200004c049c5158000551455e0bd0562ed11cedeab8616dc2a80009e1271b001a596f495a70065016185fc9d276f41c474dfae22a8550009553fef9a4caae96c2509ca0e6fa5728f50a3705e0009541682d85d41296d2480a08c1141f6146ec03c211cebb2130000c205c1300e813012de8ffa0909e2f03085cab92fa7f882086f6de606505c00254caa0067ad05a495a711c291605ac52c5e4ff02492d3685f0f61e280a789c023841d4a1f56a8592ee17800254caa388df9fc4472021ec3c0129c0130a58d25ac96c86a0b492b4eb11606f4130004aa0b93f1258830869d4868009553e12604c09e9e1cb8830156a9049769f8bc505a49283408260009532a820b8588f4200794b6f47fd6b061492b50b00d200016c2ea0941602804d02,
  0x3fc17c5b0000f0004f58b6b028c05b00095223a9cc472603b09a1359d36245b0009541053a8831542d9c2bf801e2f00920b4920bdbd25901a162c257c024002550610b8db9258401780025505a0b617504a494ea9805b82fc289bebe595b755049813526961c095883435f409000444af83c0b70012a655008012075bc4474120a02da756f4801db08709e0bd2485c0c2ac5e60820caf6c5b0001381e86121f0122a8004aa0980b905a490940f92637a08a0340ea5b155610e6e0478f55d2588211d630170009541712584009c0b822a5b15404d58882158749b700a0c2e09db88e05c0025480fa0f55e23a0237d2b8470654e6fe5e5083b04185dcdca2603b87616626a4d2c7583a4633c5b0b75fe2b0000130127480980013830aab8093a42a8004aa4997cc250aa4b680832b76014748045571853faa202e05c002d400f3a42a8004a94048c22386511cfe52a00aa06748980ec2cd41e7e82e0012a65542a,
  0x49282c1f00dc087352580f0be808170009532a83b4e756111c07a02a6692c2004e08781283a73898034d908889c82ec6a2389e49628c522603b09a2fb1ec5b8b6b40a9e04c004a995426c4f09305d11c09013184fe05524a4160bd2605a0b68240537609c0b525b954e2e153ad41acc20c980ec1dc5989a85f16e23add5641582c6c3b215a6684d014e63e048004aa14e33d6a14e22ac598c1a12e2be859b201acb9d70910162000564eb9d2c86889a1340fa85600095429c67ad422a53a8831663068458beca1ed346b127640d3c598ac0012a8368610b82f125cbeaae03c2004e104239013ca0b02a8004aa0e802004c6303a8268285b6ee7fc2782f0269243085cab92f9dd0401055d5eda020ca04c000aa10825d3c0130012a80925b0b62b00401d026de82002fab892409000954fe0610b60b82f125cbe080138410ac1580025520b4920bdbd3c701a209bfe0410692f02b950222d9115ec11d6280559f,
  0xbd2d99f68540f41d9b29fabce15c09a3b0f01ee0c0127ac1c1ea9fb066028ef00a0012a65509b13d11c090173cc724188324807783180a0280b3079fb46020c3808e7b52f81b41979d06a9be081d84cc99564024000040093ca71c3183306583ca88177b4fe81b01a7e405c000740e118c01c168c8009325054bef6cfd80e0460d834c651a8d9d0291532eb2c0b8001bc9fc1d8130001b0359e6010024079de99e1ec195299981c01b3fa034e2847018024001c94c311c03c004a995403a238250517fd2385301e7ac0200639e038004a9954149b93f600c05c093b47e82384e57a01e26440aae5601740780095403dfc02e49282c1784cbb4ae9db3c701b812eda4b0820b52d813b1403c000a00f688d0f011098000368615740b8004a995413022ab076caea23a5b1040b80985c49610027043c089ce2600d016222271d289f41c07c5195c80ac35820b0e11da9b9b0aa394693026a4d0728db68803c004aa,
  0x44ee5f06c4711020c4007140909ecaaad2064608a1a73410a214817734a9a6e0d9035352c04d5a4a3d85c0b49c80640015018e0680c14d29d3466981a001706928f9034002548ec88e4c0993195ee3d80c00095374cb344726059e6a16a2a17487cb0abaa4ec0b8000100266180e0012aae3bd60dc79ae2808012068352253ca8acee0880bc01de292f100f56e582d0ec9615503e0d6928038009532a818d27066f552c447124200095a907909d511082330a255c2932e53567dcf272f65fb80e00e480ef8070012a6550553c479aff463004684f59595c4534090009532a8420921002803d87310615c2083502d6f41002282d19223bc5462534600c10500981900759f81cd099e1bc23a6283cbccf6679bdd1fa3f8dc1b767a01c004aa01c1eede81f45c535679a133cb8a628d72363b077b2564e5e8070009524202a9512a118c015fe3d744cd09b836e565ae19901c00254caa01d11c1502904672260804,
  0x1d83bcb3b5a9d35907329903000254caa1bce5223807136038499ecb977330c8620dc1b12625e8300c40c5273ca068440a019c0b11561644eaccee9e9ae33cebf865276bd5558b4ba3066e6912834b3e0d807001655ed0160221c502227402460d3883340064a82c65b2538618c618ab9265874034002555279a8b0ed55259aa534a7174170c4c0c8009520662380f3b87a6138188504380d5957b40580887140889d0090323020cd04dc85345ae984c2644c0b396a2a054463b2cba42d6eab386142b40c000954220504f94557211381aaff5c6d1cf3bdabd49d8f415e448d60b4b9ac85935d02d8b140d0009532aa0dc4783509ca44198510a556dce03400254a1c88e22041cd684ef6a8b0160230a038a0440240c8c1a034f3721481a098364638802a05443a01829a53a68cd3030002e0cd52ec1d0004d49ab496d50ba2d8c84260009520c819a64c23728991679a85a884dd26583f80d0009532a80c814,
  0xa4b354bf0ba168cde6c0c8b54cacb60b1001714f605b012021fd4e80f01ee7054e1fabc17a0b215a0025496a2ce060b306c4bd758370367f4f6838a0435669c67ccb190cdc568b1b2a8a00b01800017c04808348772df8b10012a9e6aad1040b0f49dc2ec4f9840ad0012a655166b8a7b02d809010fe8ee4e8be61eefebdb0e219558bccbc531f074d203000254caa49911c375c53d81a82d80901077a741e50f01ec2f2b8b4e060ea8ac2604c8760ef2ce5a8678ad2117f8091a12a89be6219c9d35914cbe86c838c7018f52e048004cac1d32cd0954bcc32c8db255d2048b70aa15a002a74e0b543f4592f01580000c4cac1c2b2705aaa3b65c9e9717b2060004a91d83bcb3ccb2d511cd09543404c8985e6196c957496e0d62a81e0127b29c4ae4e97c6fa0c28ac0009be74d647d0a64dd9af1c0d08550009532a8801080257fa23a6f4b075cd0c2707c058acae28503a1250bf852d7035bf7b2e55899130
]

private def stream3_1 : List Nat := [
  0x12a65548e87711e1e02404c0ace0b687dc06c141c909275a1ec3e4228404687e41a01c004a9a0b11eec00382d190016070141442a8563d60100300705408c14a4300600254caa39f11e138270510a121b787eb4ec4e08e00e044c8a7b7ad71c371e6b8a0240406a3b8795ea8fb0bd4d0212b878a961b788807d7900b2579ba1aca3ccf554fde1499832e1d809597a0d53a705e516a5e89eb3c676610038009523bcb396a9965519b94061ec2cb70120012a6550931362780953488e0600896a2ce4c856dc53cc024041dc3cb3a01905e0f77f5edab54b01c4350cf562fea6ede232f31e69011000188375d60d87952f00806d655ed0160e28a1020cf15a00008dc53cc024041dc3cb3a01905e0f01ededda71581a9fd0110012a83106ebac1b1261e506297804036b2af680b011450e15008839e7356d50b41ecbac088009540605686e0d9759fd25e06cf6838a0434e2c5e6aad10545eca816b86060001ab,
  0x8942f0004a996311c298ba054096610ba0012a6553f588e2704720d8fc2e8f99e36ea1702e8510567d306de941c0885d0009532a85d4470a2148f905c3e807903de99000923f9c717400254caa26ed98f4c4704808e4047f3b80780f9e40227b02e2ba0c47c85d0009532a82a05688e7885b1ee9621482c44900f0f2850ad0c81985bc4b03008e254e717078128a5b4200760602f06d2c2072123a80c819c0d13a272ada214fd3c4568000228450f08f1700000d818022060004a99550ece39c888f0f00d80a392944230324960d8eb36987a1661f2104222644d3d816e00254caa88e0a012b6816c00254caa15b16e239f33c139e2e45e4211745680095406c050114a2060e39c9be60c82ca4906c0f9259c20c6079b70ad0012a625c4a0308450808f1328350dbf60fc2140f21a0300025488a87d2c90ec3d124760eb55f07c06000093136844088009532c6238230530a8e4cc19ea0fe4714a387508a480a,
  0x6e42b43c26c09a0fd264c017400254caa88e0ac1336a3813dc6180095311c120236e4304004a917511c1202b4862e8004a9955074569e242111d21c2004673cee4c283c0d60403383e89e6807817408010a203ab02a49c099246905d0009532a9c74ad7f200e5448741d29cf108f3e07c829a180ca178f981f3482e8004a988e0a4139cf15a00254caa15b11c5d01816c09414053182fb8e501118500d0687e4221da02a2217f010f82024061b00c00011e2284723018400254caa9ce78c5c4138242e0004aa03a06cfaa0b0ba304004a9954fd62388e13883507c7e03a0440c053178304f4937900ac23f87e3bc8445f87603000254c2c13814a16b7817f0bc3b42e422724e38c00fc0c8232701820005fa1e03c2fc001c938e1146000043622111a1a0fc2fc004a988e090159c7392d9af98490b29785e0009532a9fa9e23dd11c2885289216003c3ca142f00c1c73922dc19066a66fb80c0009527210f44b,
  0x8ee0c63c27e3f00f0103f7022000e0cb318c002551f53c67cc2c8ba00083c3d4b217000254caa96231e238530a82e8088c819c08e088241703180f0d20a27c8fa05c022002551e40b87c02faa73ce1e82daba1a4002548ce92911c14827984710e183119c00254caa486f502889c3e483c2c85c043511070ce00023c4521119000254c4704a0aa610c70012a6550ba18e32223a0d3e72d8f1ce79081642e2103eb20810c8341c25ea207f18ae844a8ba0012a40fc1d84111c618c615b2f25c41e7ed07d0d8760f0840640009532aa23826056fb91dcf897030c618009532aa08023896092240c603e78e24c4a43d3a06380095321a0e9cf96308223c1e83e86d128760f0840630009532aa4808f11423a48a1094d208460ba3e72d8f1c840b2172419f597e3141082404743a610ba0012a462c470f0f5c158263963140026c096706598c5000114259da09600254caa03e2e82885240e304f905b0b92fc61bf6,
  0x26e78cf61e988f2746449e17927cef01e3c81710085f84cfc06742484a8444a8960fcac0690009532a82a49991d00a238c704a0a8140c67dc700e507f0fd00c16a114ee2460288405d011008c80012a6551ee3c42da5880300f11c2c0510a51240550a1903485b9c938e17c195f37e01641f24916e00254caa7e600c03c4ba14f46254b29d03586908214417d578d200157de98ce05a358001f83eeae41107f144868690009532a8320661907bc018078974292da518940d6744b24f63382103c9cc320001d83ac0f86700095471ce48327dc7012587f06cf4ceb04219000254caa03883e5908412e2583ca28030898488530a8080631e40b8b04f839fa66318004a99541446305c5807c02c0c60012aacc1f658016863000386710188b80012a6551e23dc1442c2b703000254caa0311d2238110382e04788a11c3223b21242006c3d0861192d85d0530aa7885b1ee7de1983205804e318118244b60d4ea1cc,
  0xa4ac09b8d70008450808d12c00254caa10825c4b0c84500611507912222c2a216178fd41107c3bd825bc2ae93e1483649eb8a1a4004a9954072238d64262344621142c2fc100ba4300783b8c810c1a415025050fb8e50c01040b4121d1502e502301c0012a6550530aa7b83306457e2fc004a917511c0f0690a90c45f8690012a6551e23dc144290583ee7f02faaf57e20834bb80d20006b08412e2591422a1160810b0d60008484908b42e0810c21511a358002194381f46400095290c6044704e318004a995484e2388d1188450b01e0408603ba1c86621a190c017e090118510a4739e882d1052dde20bf0002e0e00c00012a6554d0730fb4f139e73711c400240b6f5d411ce7287c4360410ca3f05f80095317e1fa0d88511c630b70a6150690510a5188640bc7eade05fc608c2300e49c78837ce2005940c2dc004e817e2fc004a995432223a030540a012858380729f702d0fef4c640009532aa4dc23,
  0x17414c2a8b63c47b8348580cc1905b81c41e83442097030028004a99551d445c8f038abe4887f56e20c4239142e081fc9f8061248e34930380004588c42022c004a988e090131c117e002549e039111c17824046730ea25b07a0ce730b70012a6854470561a40021317e2300e0009532a85b81c87625a2388b87d1e803a134282fc4680a7dc094130223c478dcc13703c1e5589d70b90f4f843c01400254caa0a2149578693dc1602f9f83ee088110009521702a378416078348000f887c3b8784308d81100a0012a65549c12224a1f43b93a01c5b02804a151f71ca0fa1f21ea1842cede1e0223e0808360070012a65506992a25a238530aa15e4b1ee96278a4b8070cc160054987a4944eb03600e00254caa0d23646b9ee96278803c7c0a21482c00a8f7429e89d83acfd02501e7ac8582ccf20d200254caa0a8fd43e2b00b6175030d90012a6550d70067ba588078f875e3d8d70012a655054178fd5bc07c,
  0x8fb11c28c7e108090119dc71930a3f8339a1201c71a4040178f51f00b82dc004aa3e4e802e07f3e8838100b60012a6550b63c711dba851052fcc0e0009532aa2688b88f1380dbf50f92f5123ee0a313c131e36cd1400f82339e06c004a90371f61844716d1fa1881f038148420240462b4ee3f371873e6147f9a10c819c80866e38d22240401783107e0f96fadd81b0012a6550ba3c711c10851740fcc3f829452fd0418b60012a65501f00711c0e47d0a31f8420240462b5fb1dc39f30a6847f067201c71fda161782e9f003800061a4315a210004a9954ec65e9f2740fce238820b80a4fa3d404020d1481c0012a61821342911e1888d040060294b603e8d268078452fb6198240470c8e781b0012a65508c0308d401c4688e07a219f33c711028c4597afcc6282303000254a3488e1e00c0517dae6e6802404616c569dc71d7c80c0009532aa5ebf33e43053626a88e0a42edf303000254caa01406c0ecb6,
  0x24e49943822000080524e9aa2a49f418724c575aa821000d199f1af0400004108072407c004aa546ac43d01e0012a84182c25825c3fab1038001b9b6b0700d8f001b0012a623823048dcce78ad06c7800c000952144291fa02200254caa88e0a01502539edac12051474028004a90a61542b9fa00e00254caa00711e5249992923a43c868570ee3cc7491f1223ec9b9032960140781703e180110152c4638530a806c03a0d0391f80c0bc1a57a42881e3e47d02e0030012a6550b716d11c0f0513c83182e0233e017df81e79011fcee9da07a060004a995422c4b4478f401c0f8184288c82882011a78d0c01e9a08d00380012435810a154302340f8009532a829854933251f9cbd3e4e82238c70460a5ea05c0fb2e0489f44640800c0180012a6550077ea2f223a144641f0113986cc78c3c02303ce300380095206e23a0d0392740f8b7186210f482493c77a4f81b0012a428852bd2304618c30012a6550b6,
  0x7260ec491b6532a68ca096000a4d4a1941240008e927252a284580095240223d56294214005ea3bc1e04c8320669b4e983d1080004292c46e17c004a995404004447030820350380420a411ba27648ec4408710a099c919146e060004aa3f6821b9b6b0ca0d8ef9da95a11c2224807000254caa88e0a411a3b04c778198323a20d40db93c23433068210002744dbd603600254caa0280600dc4705290d1d9e07e81c013021744ec8438180012a65509b03911c3e85f84efdc0f59577223a140368cc07d2006c726e49f7c67c22136340224d4ddf079002a466a3499c8525a8b49312663ae350388d66d4df021526084000872588a83e8009532a849d95772901fb81e88e1b01b46603f09df7c67c230a2340221be9a03c07ac1eeea901008d46708316a2d24c4998eb8531ac1c1bb36a6f9f4293042110b09d10be0001c18651647cd79b07d0fb14c95d1b0d881c0002d6a20951af360d4d4bbe82c40e00011d,
  0x3a00254caa8c803c109de078f022387b0660c80f07aa3474e333da0d80ee33835c1e8153f4687005448419b8d2670b51692663ad9cdf02ec64cdb32052a65cca5041480000e814012fd0f009b12e1f5fb81d000084ef2080660c83281d0792bddfb920f41da5f0817ac9f81a83b39a0740009e01e0f0004a903cfde2388403e25e13d0c716782143ba03a0d4e6a3e7000f036085852291df8787242385b2ba1244765d1873164b84ed562c4569a981d0006d0db29f5304a05b0001269f84789223a4a25d28b316488971935403884ed5634e589af8a4000540a8b5113a000da1b536ca7c4780011e1f840a2b108002550973bc06d26397a18f59fd09301e074bcbcd0f00ed3638211c074004a9954fcdd144705208d1da4304c1c02fbb255e0580fbf43c08dc4b88410cf0004bda0f00dc26b9239a8f8e883b08e22c491b6532a68ca0470000d81e9cd12e002548520ae22e0300115a90ded05406e1351f1cd,
  0x64c4f03f800330672f18c500141aa7181186000d41972b22dc0022644b86c3d8a40012d4238009532a81c1f83f8fde2385e4b00184989b01cad5e1aaabc904a6ec1429f054cb9982d44c0761322ce3be65d649d2550d0be8532cddb20e5aa25006ebeb00c00254836088018fc2704f69784201f07f675555e40ed04a6edcc829054cb9980f004803000140221d20380012aa5a86b0e22b52f1f812e1783138d3f8238904d9bc8e911281f0f6a840e8009532a8fd9fa88e1c40c04703a0e1b582712c781babf412e0dc380931369360c0a43bc03c1e0330653300f3da3a74303601f1381e98020516c9f8b51302625a4991502a26717f1765f8cb84193b2e489a70cd7030002ab5ed34e2d8004a90380262387d7b42703d2a8780aa8363002d24c17f2fc2ec2900001402c0e10406a07000254caa88e0981223b12c00254caa88e0a411a3b4860983801d02cfd0f009313625c520090fa079e001f0f584515096,
  0x7182786e8007ad6f04e0a14523480005d0b68182d8009522b62382b19600254b7548625a2381402d045bc1de04673c1a81d868fec040d21961c4fe06ebe53680e800196e306319106c8a5c685f1960025489c11c051eb4474f61b9fe1fc6f21a81883e40c9c0ef88008432ddcba311032c004a910311ee607654e3621abfd0bd0d9ff0d71b90dc65c385dabb0c08cb0012a4760ef0c21c0015c588e3ae139325f70a190bff8725b8aa1498030e9924296a232c6535359639ca7b52196000d49a8346b886e000a8d0e200c001b60025497b2de59d768d8000674cdae259a4106b80064cc84ab0d600031c3f87d0d61c5b89fcb2b7586900013e26dc60c70001f5fbbb906c1b1b887f00007423bf70fe0d9c60c603a001b8b890d933c630009532a84e08e14811dfbc4706d09d2f4ad3bf0a03624c05a018353ae1069c13d87f0fcee5550e816e1dae607818a30cb54cb1d859c779542925599bc29bf85008430b,
  0x288bd01a00071827a67aaa46e1ec0e8001262393aba5106060004a902d11c0582776c270508894ec8de678160012a8ee04108a0d12c05e74c3644807c11c28444aa34ec8dc3c0160012a6550cb00f11c0b00a0540a0128543a073c2789649816c2d0590288300a0009520740b0540220600b000952dd5fac470280581a89603090dbc1de0b608ef91cf6e877c388366e6058004a995414af481188e3042d8268549327a9032003fe800e20b83801b8353b60d4004aa498380268e378a2003e0e5010de41709c1128a47000096afdc284fa7040ec728001c6ec5d909e1c60004e08e12626f068e37ee2784400e45438c0005072ee0004087704eea705061fa38c004a91de3b0b2b171c4000e83730a0380004a99541442b3f56ea90e2389603a0580a0236f016cef1cfbe60d6f924c1a477c638360fe3743587113823849bf97f48109608072aab40752b0f659c9916aab233c0e8007ee1fc4f09001c1fc0038d,
  0x16041fd37c16506c759342d2bf472000aad6d0d50b20012a4a1c479c04d0550000e21ad060710012a42a3787ea82c2e05d0d8059f989c11d8345522c76c02005b793bc1140b0009532a84989b1647700b44708a105bca447989d40402f11122441a2b7f4f6958aaa91533c71c8b1580cc761661d65a89a0e79d2a668891d67f51da212223829867cdd28e410a79053316d05532b2102c246dfc6b9230860e61c8d05043431fa5ceda8aa0006c6c10e7000e08ef83d1c60001802f3be0bc000e51640405900002c38c6381d1262707288ec1a770208454eafe12c08310e0202f3ae7501940b00095402405bfa774fe02509e0e4114ef8df0600c51e0e50000580437908a77005bb6138285c623999e0580001002c31c0e89313823aa20b23b810422a580bc0608b8651c6000058096f28b9fd04509427a5f4cf3beaa81824106b538a32f05e82c8590009523b075c472693a65a1af3795454492106a002a7146,
  0x16025bc845210e506f82f0628e884000954279dcccf5540403d8aab381a9208fe05e0f818b8b05a4092326f20749a700ae2f4bb48400095259c7616a1db3a69098f310a6c8180027000ea74851d6408006147040c07f0003bc11420b794a00202f0183fc1947d000952158385ff1cc1a5ba06b06677804bbb7f04b018aaa0721ec7c80041882c380e60012a5fab9288e15aff8697e70603888a0e0832563740d80ce679de4700244dd9c5541ec450009532aa3208a88e24c4f09b1cc3b80f06c0640c63320c6e077b034671c80423407a6e610c591078d2670830eb1da5a8b4afe168509868f41ef77c4500010cef5e40ef0caaa07b17265c2d1989a6354b8c5a0009aeb227514e1ec0017c2a42e43bc0027e726104049de1dc00267aaa7141e87227e7b210c7300008a129fd1dc016390004a99546451c0980f02666781e0d9065b841a1c8e4c048083bc8b02088a4fc228004a908a1281f4533b8e7223e06,
  0x2d33a5f60300012a6554163b911e0c00901709e0cb977f4eea1441a06004086ba90f04b45419b83654ca419c20f1a8761342d43b4b4c298d73a6dcb39bc2384a80300009b53383d1069a0868006f082c360fa0012a47d056bfe1a438e0d1ca4242284147c9fc178e50007701c809062fe0848009532a84f10903c015554473b919a138251ca02405c678504b5fc3fa8d066ca419c20e0c417c698531a87616a1da5a6358e16723940009e08b84419bd901038c84800954de10586bc1a424228416f29113a8080120bc440fa7b491c718331f400254caa3bc3940480b020de5ddbfa45c0be5f09e99e8e920aaa1542a032da7210ad47812d2ce3b0b50edac93a690a9eaa248484800a37382a70ae2eebac780001e03ad782ee1502a00019b2a4b8966904210002550e60da3e5bc06b21091c84845066de5e480801222041a2b3f2aa87187b1f2000ee0096f20c41c89e772aa80807b1fd6712086a212002550fa,
  0x545279fbd3194010d4c1143786d94e121942d75af0ec1da329a32d52ce10c0018d308a494b12422a002548e580d11cc210084ea62141bf3790a6a829c36e450004aa08a105bc3794881c40480805e8b042191258a8d3f87722400254caa0ac1c2ffc476e4dd1dac270e20ccc892c03f0a1519dc7241dc05dcb45ce511f01009582818b7347a9c8110432c83948d2d55a0330651015890a48235431aa65499b61f20025495320c41e0344720109e144296a2d48dc0e50012a4500560e17fdb937476a1c41992c3227700580945cee4080a0000399bc06b14064667a39140000729dc016025173940200bddca411401a9dd8a000011420a447920bc4427f5541d87280095231c498f91ca3e82b5ff6e41c436544418dc07203022010708a7501002441a2b060000ee0390160f517373020440004a995427a5f4478cd19e3403008384419a7501002471b8210784102bda7ef45817a6d0f04b4545393366709a16a,
  0xb2a0404d00012a27c4dbf67241c4363af134235172790200edd90881289d0468000660c9bb06f0e0229cb89b13e8dc4d08d45c041d90881289cd3a03b16a00050e0d114001c909f7269b00487b0f0779198331069e0218000641341f9de48002c30b771cc0c00023e0641341f9dec288f4048100c609c6f839724ec8480290002784fbb904e00254caa12d11c2902404d0a923cf5294404a62dc04800254c470560a4138160a2149b90160012a40b08a060fcdc60561f4de038ccf46f86c3d8160012a65508e13911c18043560ed95d0808cc02d163b53b8040040450822d47d37906000254caa0de15aff86901a01308a0847311e3389a0fc20432c684a01b05046933a66c9a16a1d65a45f30c614c2c5a8b50003d0b93346404105f000955466ab0d317cb10500001cc0b8500f96f0448359dc01602516b7902010cc8ccf47210c004a9955269ca44705e1291d2413be0c70506a4e48f41150d93aed444115,
  0x17851bb81019409c6980016a2304508813d532e58d30012a4380ca88edd1fc025066024ef0b5000fe9ed08a01677019e111c6020460009532aa2382302b0aa7a94a202401680150012a91d8291940c0218150c61bc38a403fcfd81e8100102784fb9502a00254caa11511c0a8331182544f09f72e9e00408910674d5883d0761f2333f74db45a338788d08dc96cfb8d31a8800ed2671ada356436aa2cd811d532054000944f0e5c4680812a0004a89b468250004aa11022441deb562234000090162d4460003bc0240588d72e0544609c1128ddde87902a000538bb1148dc4408c1289c93a83b118002552b17741f00822e176000470931be8b81e83b0209d1fb88814e0004f015a182251bbbd0f2054004a99552f80abba88e1f23301084e436339ff8501e23406146e21449e0f9f70a4544698d454c8399c1d83b4999698d6d18921256b0d20861131f0ca85d8a76593ac0a8000da398650000c61bd201fe,
  0x13e26dc9094016dddca070142ecc578009532a863b727e711c2907112692db9c180202bc6988e1382d5fd08ca8802c4409e3b8e053f833c23859fccf31e63f577af52745fd8288c0000c8189dc3aa02c69800952e484f0f903cf69bb87a016f01551dc0d80cc5b20560074ca899c1da3acb51692a0bf8bb2fc65c20c579721df5566b8af0012a412015bfe31df9b72126148388d322427047113a883841904a3bcfe8058150012a65511047d11c4f4be0d909e3320c85119e341183bc4340480b0f183dcbbba1511a63510033866c839530203b07696a2d31ae149ff67238487950bc2384004a90678453c009011841028e36e69b496c691d65a8b4df023000088033c22254049100002d41911013c3e48980072410c4f0f9064129bb9de0164480002f1a6e484f0f903cddc0f80b3b80cf088324f0020419d34660f4433da1a6002548701942d623aaa0640943d9deb380247c8001382386983207c77888009,
  0x77624c048083bcea1b704211c0fd3f01500007c3da6d4cc9ac1908c0012aa6623c7800c83d9deb38024320000a8e3c2b0990668e431e1b06600152bc11102241fb914f602c3e1de4cc0c82b0000f61e11c8540012a6550991031b51cc470f628850a66542e463700b3bc0cc1937d4a6022379d38e008e388ec1d65a17b0330016b2a115a046002548ecb4911c998160012a9bd00b40e778320684b20ec21256aea74c3180849adec190150012a6550163c0fd223b750a81580a83606e00413096498164730010012a65508c15f11c11801498ddc059de0660c9bb06f120e493609e0f61e40080095222b08879010278483827ec0ec2909148a2400026d7b41e83ca370f200254caa0631b1fb08d00711d1a2b746eab0360918cc1f102a7f8ce1943cc681411a4768eb1debe448800a1824c098310012a6550700a815a298ca3c0398e43f46ec16400a3b0660a4ef036016025ddbf82580c44d3f73aa04000800,
  0x26c4cea95641e84ec5ab4c6a0474c82865186cc6500031c6e94d28c23a2d40054235265d638a20012a5faa440d081d2080901611032091a5c3b07596813e9b43c07b46e24c4e5187f49c436dbab24c5ccb8640014b9d888e136271caa2e02024400064a5cec44989ba18af5cad410c80025509f13ce55368780f68ddcb893a1810aa0a480c80025539111227050ab65588dc2a0811309b422000954dc9fb37806c0567ac2a4741102a38f77a2203203b07a93de006602a0025526947a1f031aa30c8000368704141340004d064e44ef00b0640004f89e0880a43806d4141100002907e10c3406440e02405b97c22241bd04407a93d1f8660c224554267106110004a90f0ebe2389303c2384e0a84ea0d0761331da5a274d642222440039548404031a001200003d8a1a889b43183d47a1900004d064de8ef00b07e00254caa20240223ad02940d80003706c0543820a0b21b41989f13c19033060b4e231d9bf9,
  0x298b4125a477e62f433037a3cb6866ad80c6181faa0a1382382d3fa78eaf405880a8a8183437956a0204422c4da20c3c5151502b18b8ec00200254caa4748f22383783c1981d8647e61fa9709b12632a8606f0760003786313e8295eab474e1b44188e7f08d80486f0012a65545371e1902209c11c1bc3180b4f69c1ba20a40e3cc400687508e55991701107e923bb8421084c8b50fc92039d42352b6d639040fc002549558446844407307a0dd3196926cf9ea913b0e6000c91b1378a4079800a846a4d1adb1c2000320630de8281d89fa5cec44dd0c12632938ab474e1f041b9346c0241d80013c27c6526d0f6ecdfcba80ec239c9a7e012108feb870d169c4f800010041ca8ca000e3c2200b40e1a01d8544caf044083b0012a40386676311e3683611c2727aba7564aed3827b854040040888dc2001db958de8e43f470a2a32a38d42352b1d6d904076002549691101cc4009b0d41801b8ec4c6ae413132,
  0x302c20378b30de000e99df07c264000460bc1180000802009c3f00008c7f9b68780ca1001f3a54e277c4187e08c002550453b802405bfa0ba0991d0260012a9dbabc0120202f1dc4667f83c045106931b685d080f09fb888a4c5e9782f41f0220004a92ce5a8760ed88e4d4440f82eac249fd55642c9886088000c398693f2f41bc44000952190768ec2d459c341753025003787e00065cd3cc45923403c0009b1556654ab642cdc820c96461bc0030960c4f434000a9c5d4c0af00c8001c605a76831c49bb75520240407a3b89fc228423a677c1f0630012a84e08e0569f00583e08077c25a3c7e972c4985a00013c251df0ae002679914720ec0038c7282701580018e0bc0ebb71262704702672877c1383e020e0c1300095413c16dcb7f533c01a464de09c4f0821501788baaa15440e934e02f42b9768260012a44b447056054004a9954006238530aa15c608693c0054240260920ee154f52024001b0ff,
  0x1b8182586200013c2bbf84f1330048831c68cc4704f0012a83106e08c13c178573be8f01eb6e010e5c3d8827780f4004aa4ac934200460012a82a191768a891c87c102261162a7010040310607720980006c0d60980103b99e31c4f4cc03a1f9fc2aa09c0243d8e34f023841a33004001c600218e24dfc0080127702304f05e77e7c2450820f53a3811062391b0020012a802842082930e985d080f25ec88708c0013aa7f1121e9548050012a9fa3b41382380139476c0bc2ea3a0040025500201714c02a7c3b810020a4d4fe16c3b24654e1780100095413c178cb01714c011df4749142d83d560ae8453820bc021fc0d7b68415622c52c6008004a995415c3183b99e1fa238c713c0755507a1261ec130a81109304ccf811c1741684e4de919fb85e6da1e08b8650c859cb50ec1da1bc9a8b308c428860ae5963dc9f998208c21999a104c00195b213382cc0010a218cdd6599815c000ee3cf20620c34175,
  0x839220008250500aaff82648efcc29a0b0ba1712584009cdd0ef8486e41483601005a31c4980901077031a4c082014028009540bc251dc476fe0208084eae044188e46c02000009016eddfc02b0ae024004aa7e8ed0454fe11c271160e476c0200800b7f0820328d7b68415622c52c60400003b99e1f86389e3a6aab0307b4f0e5dc10830122391982d0012a6550510aa82c0a8027ec0986389e07a1802e23a49c0bc200420dc1140580976efe01f1df05a93c339fe77604050b9604c00017a097ec1a8ff00876eeec508824e2114004aa05e1092600b3b810422a4f19419cff042000de9000571941080003d0fcaaa6781d0f61d83d04f085330270401c6db84705e5780f4004a99541891e24d78c1743784207c77c16a4f0bc1e0ff065412025db87c0c859c760ed0d6108001d5c28db9b600d3a417822a4f13210821000339328378000d64296fae72b61ac002d864256c83ae70d6000270403ab850e81d3,
  0xb196c19805a00254caa0ecef1df2a5b6d07d35c218ad15c0251e20c6716c00b0012a61110b214404d088901601116c471d65a213afb8503d49ec295fe2c19b33a8b43322c3586ae638020001001ed3282a0012a65506d01aeee23b74100141329dd0ee051e1aab216428809a18dd07e37c218e108a390eb2d03b076c736065e812a412f0cd85302066a484cbbe47c047814000952040b4a3f66c3dd991042b0b2012800955508cbac658eb0c620140012a61110b214684b49681d8c0cbc17a66c0400006a0e0904068009532aa154479ea4048014c06cb7123bf30500244989b01a9242404906edce8606672d4b804800954164060660c0b3d6c0cd01a0025500d01892c240506e8162972cf774334d509c5b0b5c3095e56a9f44300c0012a9c789c7220dd24859010198302cf5b03340480095422925b900a0020004a995405223804
]

private def stream3 : List Nat :=
  List.flatten [stream3_0, stream3_1]

private def exports3 : List (Nat × (Nat × Nat)) := [
  (795, 0x18011000000000000, 0x20000000a01000000000),
  (211, 0x10000000000418800000000, 0x884004),
  (767, 0x11003138a00000000, 0x4000000000000000000000000300000000820000),
  (1250, 0x10800000000518800000000, 0x4004),
  (367, 0x2420000000000000, 0x100000241000300000),
  (1260, 0x3000700800000000, 0xc4),
  (990, 0x400040000c000c00, 0x800a0004),
  (1320, 0x6000600000000000, 0x440000),
  (429, 0x21042100000485800000000, 0x4800000000480000),
  (206, 0x9080000000000000000, 0x20000000b08000000000000),
  (208, 0x400000000130a00000000, 0x302000010080000),
  (278, 0x4010401000000000, 0x1020),
  (240, 0x9000900000000000, 0x88),
  (221, 0x880000008c100c00, 0x100000000000000),
  (270, 0x40000000c060000000000000000, 0x400400e06280000000000),
  (272, 0xc0000000000000000000c600000, 0x60),
  (298, 0x408000000000438000000000, 0x300000000000000),
  (113, 0xc080c00, 0x1300000010000000),
  (277, 0x538263000140, 0xb008000004e4004),
  (400, 0x200020200000000, 0x4800000000000000),
  (241, 0x9000900006000600, 0xa0008),
  (251, 0x428002000000, 0x80020000),
  (417, 0x8000000000438000000000, 0x300000000004004),
  (472, 0x42000b000b00, 0x800a0004),
  (504, 0x30001100190009c0, 0x880000040000),
  (480, 0x2840000, 0x2000000000000000000000002284),
  (558, 0x400000000110a00000000, 0x102000010080000),
  (231, 0x82840000, 0x2000000000000000000000002204),
  (269, 0x21200000000, 0x10000000302000000000014),
  (164, 0x838000000000000, 0x10000080000080030),
  (604, 0x18021938a000001c0, 0x4000000000000000000000000000400000828008),
  (299, 0xc000c00, 0x5000000000000000),
  (621, 0x6000420002800000, 0x80000440000),
  (642, 0x4200429000000000, 0x1000000000000000),
  (57, 0x800000000007c000000000, 0x500000000440240),
  (342, 0x881000000000000000000000, 0x2000000000000000a81000000000),
  (405, 0x6001401164280000000000000000, 0x408003000000000),
  (393, 0x418800000000, 0x20000000300000000884004),
  (515, 0x20000008030c68280000000, 0x400100000820000),
  (639, 0x10000000000418800000000, 0x884004),
  (656, 0x478a06000000, 0x7000000000a4004),
  (184, 0x1a0000b831144200000000, 0x8400004508e820007c1200),
  (392, 0x880090c00000000000006800000, 0x70c000000000000),
  (217, 0x41000d000d00, 0x20244),
  (232, 0x2900080a0000000000000000, 0x80000000000000009a0000),
  (233, 0x8000000000438000000000, 0x300000000004004),
  (43, 0x6008000000000008, 0x44),
  (116, 0x290000000000000000000000, 0x80000100000800009a0000),
  (168, 0x15c200000000, 0x20000000500000000821240),
  (170, 0x822042000a000000, 0x2404000000020000),
  (281, 0x400000000320a00000000, 0x10000002102000000000000),
  (287, 0x200a00000000, 0x80000000000000008a2004),
  (290, 0x10800000000011c200000000, 0x102000000440000),
  (212, 0x200000000005200000000, 0x400000000000000540000),
  (250, 0x20042020f000d00, 0x2800000000020200),
  (310, 0x200000442, 0x800800000000),
  (344, 0x40200000000260200000000, 0x2200),
  (56, 0x810000008580000, 0x200000000000000),
  (162, 0x10001c00000, 0xa00000000000),
  (222, 0x80000000c580c00, 0x300000000000000),
  (300, 0x400000000130a00000000, 0x302000000001008),
  (355, 0x4e00000, 0x10000000000000049000000060),
  (362, 0x50000000000000000008520000, 0x802000000000000),
  (379, 0x40000002c0000000000000000, 0x40000000000000000000000068),
  (45, 0x8210020000000000, 0x208000000000),
  (14, 0x80000000c000c58, 0x300000000000000),
  (18, 0x882000008c000c00, 0x100000001000000),
  (13, 0x810000000000808, 0x200000000002004),
  (22, 0x101490000b871001200000800, 0x20000000102192800be9240),
  (75, 0x10c0004b061000000000000, 0x1128000c0000),
  (115, 0x104100013021000000000000, 0x400000000306000141010),
  (24, 0x10c0000b061000a00000000, 0x112000ae0000),
  (25, 0x10000b831869a90002c08, 0x700290000be0210),
  (171, 0x1f0f1000000000000, 0xa000),
  (176, 0x1000001b021000000000000, 0x20000000a00382800000000),
  (17, 0x90000004290000000000000, 0x10000099040480201),
  (187, 0x60004002442, 0x8000000),
  (193, 0x2420, 0x110000000000000),
  (172, 0x8000908, 0x2000000),
  (192, 0x90000000900, 0x20000),
  (74, 0x8001c0, 0x22000000),
  (185, 0x20000008286, 0x0),
  (183, 0xa201a, 0x40000),
  (205, 0x42024a0, 0x100000),
  (191, 0xa201e, 0x0),
  (199, 0xa00000000200e, 0x10000000000000),
  (216, 0x82000200040004c0, 0x10000800000000),
  (104, 0x90800000000, 0x2000000),
  (190, 0x2000206, 0x8000000),
  (2, 0x1000000000002, 0x0),
  (6, 0x908, 0x20000000000),
  (9, 0x800000908, 0x4000000),
  (16, 0x800000908, 0x200000000),
  (27, 0x200090000c000c08, 0x240000000000044),
  (29, 0x1004900200000000, 0x100000000000000),
  (30, 0xc000c00, 0x4004000000000000),
  (31, 0xc0000010e0000000000000000, 0x102000000000000),
  (33, 0x520000, 0x20000000000000000000000072),
  (124, 0x200000000c006c08, 0x1200000000000000),
  (26, 0x820082000000, 0x2100000000000000),
  (32, 0x920204006c48, 0x100000001000000),
  (94, 0x10000000c004d80, 0x1008000000000000),
  (132, 0x118800000000, 0x100000000000001000005),
  (138, 0x10420000, 0x20000000000000000000001062),
  (145, 0x28000000000000000028280000, 0x280000000000),
  (150, 0x8000818, 0x10800000),
  (131, 0x850, 0x2104000000000000),
  (142, 0x6800000, 0x8000000000688000000000000),
  (156, 0x51000100000000000000000000, 0x400000000000000540000),
  (59, 0xc000c58, 0x1300000000000000),
  (149, 0x20202000000, 0x8000000),
  (181, 0x400000000138a00000000, 0x300000000820000),
  (55, 0x400800004008, 0x1400000000000000),
  (5, 0x8011760a8e245c58, 0x2000000000000000000000005000900404a0225),
  (70, 0x4018, 0x1400000000000000),
  (163, 0x18100200004818, 0x400000000000000),
  (182, 0x260200000000, 0x10000000502000000002200),
  (194, 0x1f091000000000000, 0xc00010100000),
  (196, 0x100a00000000, 0x80000000806000010080000),
  (197, 0x100140205800580, 0x800080000000000),
  (198, 0x9000900, 0x2200000000000000),
  (213, 0x104110c0000000000000000, 0x10080000),
  (214, 0x242200000000, 0x400002404000000000022),
  (215, 0x8011000000000000, 0x1000000811000000000),
  (218, 0x1000100010000000000000000, 0x40000000000000000000400000000000000000000000000000000),
  (219, 0x242000000000, 0x10000002520000000000000),
  (202, 0x908, 0x2000000),
  (90, 0x400000004c0, 0x800800000000),
  (209, 0x200860086004108, 0x400000000000000),
  (220, 0x100000019001900, 0x200000000000000),
  (126, 0x200014001c005c88, 0x600080000080004),
  (225, 0x20600000000000000000000, 0x10000000200000205),
  (223, 0x100019f00060c5d08, 0x400008208000004),
  (23, 0x2000005020280050, 0x700000000000000),
  (28, 0x2100300209004980, 0x200000000000000),
  (51, 0x1f091000000000000, 0xd0000000),
  (52, 0xd4a0000, 0x10f06004802000047),
  (46, 0x1004180, 0x80020000),
  (226, 0x4010000041004190, 0x10000000),
  (230, 0x10c0000, 0x40000000000050c000000000000),
  (112, 0x20000004280, 0x180000000000),
  (169, 0x7021000000000000, 0x2000000000022000000),
  (177, 0x400000000938800000000, 0x8100000012000000),
  (227, 0x8000800009000900, 0x22800008),
  (237, 0x242000002c000c00, 0x2000004),
  (238, 0xa001a000a00000000, 0x20000000200000000000),
  (245, 0x500000000083d200000000, 0x8354000000820000),
  (179, 0x850080a1022938a00280000, 0x20008384600000800000),
  (229, 0x28000004680, 0x800000000000),
  (253, 0x4010000008184810, 0x20040),
  (257, 0x6091000000000000, 0x20000000040020000),
  (263, 0x242200000000, 0x400000404000020040022),
  (167, 0x80a1000000000000, 0x20000000000000023),
  (239, 0x170f1000000000000, 0x404000000060),
  (264, 0x2810200009480900, 0x200000000040004),
  (249, 0x6000c000e80, 0x200000000000),
  (268, 0x30120000204a0000, 0x200000000800000),
  (228, 0x10000000000000000000000000, 0x400004040000040040054),
  (275, 0x20000000000000000005e00000, 0x400006540009060040054),
  (276, 0x8580000, 0x80000000000000089000000048),
  (159, 0x40000000093aa00000000, 0x8008),
  (189, 0x240004020000000000000000, 0x100000201000000032),
  (35, 0x30802080000, 0x8000009),
  (38, 0x300000003000, 0xa00000000000000),
  (40, 0x210a0c0a0d00, 0x200040001040024),
  (47, 0x2020e024e80, 0x200021040008),
  (66, 0x40000002c0a0c80, 0x200000000040004),
  (137, 0x900000000000, 0x4400000000000000),
  (153, 0x3000020202026200, 0x140000800020),
  (166, 0x880010000c488c00, 0x700000001800020),
  (186, 0x9800900000008800, 0x400000000000020),
  (140, 0x80090000c000c10, 0x608000000000008),
  (147, 0x800000000000940, 0x2200000000000000),
  (148, 0x480090006c084d40, 0x60000000000000c),
  (210, 0x89000910, 0x20040008),
  (174, 0x3008e004f00, 0x2200040000000008),
  (48, 0x28000000ac020c00, 0x300000001000000),
  (120, 0x70009000b0024180, 0x0),
  (21, 0x1184000000000000, 0x10000108001000005),
  (34, 0x800000000491800000000, 0x4800000001100000),
  (83, 0x200000000004280, 0x802000000000000),
  (85, 0x2202200a9e020e00, 0x400000001000008),
  (50, 0x201690a9e024e80, 0x80006000100000f),
  (139, 0x304000001c020c00, 0x4800000000000000),
  (53, 0x10800000000, 0x10000000000000100000d),
  (62, 0x88000c000c00, 0x21040008),
  (143, 0x300088423042a800, 0x40000000020),
  (49, 0x820000000e000e00, 0x21040008),
  (76, 0x10000004180, 0xa40000000000),
  (67, 0x2000908b202c380, 0x400000000000000),
  (144, 0x80009283000a900, 0x600000000000020),
  (161, 0x800000000690a00000000, 0x2102000000000000),
  (180, 0x400000000000000000034220000, 0x80000000002080108000000022),
  (201, 0x3000000030000000, 0x34),
  (158, 0x493834024d00, 0xa00020000000024),
  (224, 0x800000000692800000000, 0x2120000000000000),
  (242, 0x11040000, 0x400000000000504140000000000),
  (114, 0x480000000008850000000000000, 0x200000000000000000000800000408844008980000),
  (0, 0x1000004004f80, 0x40000000000200000000000000000000000000004200000000000000000000000000000000000002f),
  (20, 0x20200000000, 0x8000000),
  (42, 0x800000089008900, 0x400000000000000),
  (58, 0x200320200004280, 0x800000000000000),
  (89, 0x800120289044b80, 0x500000024000008),
  (99, 0x1e0b1000000000000, 0xc02000000000),
  (103, 0x40086018000000000000, 0x20100000),
  (119, 0x21200000000, 0x10000000302010000000000),
  (125, 0x300000000000, 0xa00000000000034),
  (178, 0x108090c0000000000000000, 0x804000000000000),
  (1, 0x10602090c4f80, 0x9800400002f),
  (69, 0x981088040000, 0x4000000),
  (97, 0x89084b10, 0x34000000),
  (106, 0x900010c00000c5800000000, 0x410004c),
  (110, 0x20200000000, 0x80000000a06000000000000),
  (68, 0x30002e1019044fc0, 0x800000020004),
  (37, 0x10400010c4f80, 0x1000400002f),
  (4, 0x1000000004d80, 0x2000000000000000000000000000002100000000000000000000000000000000000027),
  (7, 0x200910003044200, 0x400000008000000),
  (11, 0x80c00002020990805044100, 0x10000000300008208000088),
  (8, 0x9080206d700, 0x2020800008d),
  (12, 0x204420000, 0xc00000000000),
  (15, 0x8204000000000000, 0x20000000000000000000080000040886c0000000cd),
  (19, 0x800000000691a00000000, 0x102000000000000),
  (36, 0x4c000808204001200420000, 0x2000000000000000000008000104088680002000ef),
  (39, 0xa201093a07467100, 0x400000000000000000000000000000800000000000000000000000005008280080800af),
  (41, 0x200000002060000, 0x4c00000000000000),
  (3, 0x3212000000000000, 0x1000000000000000000000002000000000000000000008000004081280201000cb),
  (10, 0x2211293a16460600, 0x40000000000000000000000080000000000000000000000000d201280200000df),
  (44, 0x1800000000081a00000000, 0x802000000000000)
]

private def stream4_0 : List Nat := [
  0x4215219f8433d8164fb82d2fa16dc51f4012158ecca90007c4f78562fa0021ab85116209a01e405209c091f92d87eea0043a86cacb600086814c2cbcc2fa8412eb530f8ea1fc060a86ea5fcb2b7f410d799cda8a3e47d3fb32a448ab0e32d85b00043542cd5c392f30001aa49af32ce3ec7a26f2c8be04916c5ef1f8b6000586af8764930010d5bfaf3926ad1af167a8cbcc001f460adfc004342af5103948a1da3b179af3000a2d4614f60a0004487543c8400043486b51de6263a935207d0f2276cfc219cd7b83e6550626ac9782dca932aea1fc1efa60ea5fcbaa7f4388ab10e2aeff1fe97d4203ec7b2792fa00144a6f3168400008b0a61800421054ed229a0ed238dfcbe90260a5f40054ca9b52d07d490010d21a9f179816def38aa9495d3054d952ea0ca93b753526a74aa5123ee5500029e62d3a54e0004fc7da8c27e0021a35942d525efbe0a920021ad4c4da9fc7a1914ed534004351ec3ed3b54c,
  0x12022c3eb3f696d352a8430ea1c4f61e30b4188c0809a867c42db8a4c09301da1e40d28c7115622443c720e35765c0b1a30a729b8a41280008c060ad51786413a230000b7062274a9c5217ca30000634c58f451a8780043486a09c1a1f83ee1741d9dba652b0441509343e89ca7851e3d0660d41892b4711561c6b54c080086a9a93b0f42a00021ab4005209c1fca9a86850411e4024540f6043668e2c2e08f0e8770f8a0f43c1aa6e8f61ee8c19d48431468cd21494e533e4894e302a6a418ec1dc4a1779280010d0ab8e22acff16e8d3348000d23fc99edccdc18148e604004342ae38a923cc5ae439fe0001f44e947272314ce8002864de538c52914600021a8593ee0b4be85b3e8158a8150000d2da6d484280021a012668e29e6043420d2c4125d4281f1d43f8a8a1a9d4bf91f4655d53fa224388ab10e1c6ff087957926ff67c1642068c19d1925f6b6ca818a526540001041f28c18b9024600021ab53,
  0x10d446b45086e2c378766aebe0004348f8e1595bcc11421421b4504e0a4e680a4613a9ab260940ea10aba90df515d5157224b19608ee4c40021ab533b295c3b54d6ac3e49d85b41e3ec7b2794600021aa894de6447a27941e0021a8fb31c9e4b60008690d59f3cc2d8eca97bb37684a1079ec086cfc4808f994d01a606007e09c415433c8cd0049280010d42c853460208459e46800241483f04e604312d55f0988beb5305a181c507241ed783520f0015210800968c9782187ca64be0004340b706807322668f31c5002086841a9a5d0f8ea179ba90d54c5d51951f4558ab91292659cb22fd5f03056a8008690d5a5a147995203133f302d003ea550ea1c4f1a4b013534362760b6175c52603f087a518e22ac448878e41c6aecb81634608c0004353b67c6560f90687e12398b524a41430c74ec0021a06400800d38a6f3bb395e61aa1932b4878e41c6aee4fa470000fc139f43e216cc08008690d4943cc,
  0x274a39390b316e9e5469914c40002c8620ac9899c83404e0a59f0340010d5a008e7fa0fda6b8b3f21b821b5742a736500780c016d2f1d96443e49d96c41ecf8004356731f1a008e076ff59f34d7160c44286e3f2d5e019d90c09825007a42a8a01a0340010d21a8317fc04004b2201cca5e63561e43e821af87641802dbb33f076dda0341f285a4d0784bcffe004018052a47b19150d00c0044d80447201b6e809008004341c455871ae4798598872a5952000d31a25212680033e3900259f00086a1c03b3577fa0021ab5671616cbe8343ee7e03033e0010d21abd43aad2de63f71142163286e03297c1d9ea0f01e9fc2283d2855fc8347f4cac189c7644fec71157224aa1608ee6720013133e04e0fda034b114215a125f0141dd9ca620002390bd330de10dc5b400010d21aaf88f8f50f53453aaf31a58437ee22842a5f0eefe0f4bf9014fe9a103138ec89fd957224b05630ee67c002a627f4daa005c322,
  0x3449f87b1d3592b2c770a753474c0015c928bc4004342ae55a4a3cc224b04771615debc05c1d30003d8cc49d2d60013fa6d5d22e06480049894c3d8b30002344734c9ecd54428760dd1952985b3b69403c0b305409c1f8544100a80043486a10c0582a3a6f302a3b23f2ecc18d2f76871d78b3f4ee9a8d28f51669f8a7403192660e844d2bc4a54b9612d6bd059800681134af1296dcba0848eb6e300c004342aef324a10e224ba1a00008686447b18f798a0cd2b3921c55c894945d0cfc0043486a3e49d49a8baa45e61a54fc6447b3391c4438ab157224a964a2f15de29d7880089a57964acb14ece4004341c4f30872a5a2e740004350540a021b95016014eca4b3a0cfd9c88d67d3513b9a5330a253f14e054000c88f64fecf8004351f24e948a723302dd4327e322ce4004350287e1c603605c74ce38544967bea6939274a44d299841e74c004354c4030069f93a6540c88f7520a04a09d30010d47c8fa,
  0x698d2c469560010d4450856840a84e95c5e00fc189c82ac8d47b16b1f63f26e9d36ae1dc39b4052ee2c759615982740029642a3b88fa9a3a60021a157810558720e27983b8892c60eeada0316b0c6d4c3724c3a6cfcab00086ae2c39b5792b376420f7274a460300086acacfc8630a8d4c5986e5e0000ad95c582b089495c0010d244c99798bc0768e81d90214ca9a100470949ef58247c5129d80c1de03ab80e621c4eab513a0021a157798b04894080010d22691c3df01c8fc0881302a3cc0700071cec8310c6cae4c8008685ade64032ae558871121c4bc24caf0000ff41506305400195b8b07eff57c3fd0010d644ac11dc5856338b6561cc18b573df2564cc990003247c93a50c9bd488b8344bc1780001e23c25e4040010d11abcc768ec9d9c03000a915b0e6252a69a00008688d5a03cc2ae438890e2582b5cb08b85d2cfc004346dcf30841032128d5dfb8f780e423eb9146a0021a8f92749c9488b7,
  0xa660fce680a4613aa5035642c1bcbf00086879531c894baf31913a80ee6507d1957531b5d51122af2297e8ed2f60021a8d73027c4fc9cd0b614c05260940858c145a4c65ecbf2421ae0021a86f3e8d5aa1b8c4aed22a693b32b53982a891f6608004350c415a790d7a660fcfc9cd0148c0c117e0c11d6503566b41bc6b8004c7224c117b4868c46b8d70010d21ac7c678d2de652f068239d90627666044ebb468a0ec1887d1207212a87127216c2eca04c07e2518e421eaecb197058a74c0053502401cf89db3032b0a81391f457029a4b0da74d3b06048ed187a18b60aa19480c72720021aa1e4e29bcd50fb4f274c004354f49e0fb9412b8001a21f401416ced89d0010d62b34d6ae1bc1a0008690d5c3bcc068ec8ab1ec76622842828087011da02a77c15cee4050142741500086b1f01525f0ee7a4053540b6940374dd6aa3dc318606567dd9d48428262940a7229c0a80002a8ca85daa86f0c6e2c15000,
  0x10d4ae0532fc16cfa260940ff42eb8c3b295c13809a9a6089d995426dfc9f8f45129d0a793f0007c4ed827718180fa260940934e9d4b2a02e87b97e2fc0007c9952fc74c000f11e4540bd80086a7e503139302e317c05da87261abb5f0d8570004348f8e15a5bcca5e6041a08e764ecdda15c0a640c2e8603b7280fa0313905ec38874959535268f92741b0bf19518b2b4720e321f27d5d9030015394917e0010d21aa556aeea0363a9a5ceaaa5d4c2f60021a9f87187643e9034aa1c481800272018ae2060e20b4e41038e0176a1c982b80021ab574b01b0ae0002a05707d1390010d21a87d120f312a9390b6982504a31c843d5d9632e0b148180086a1583138b8f82403a3570de5eda58821ae0021a4357ee74e3e3cc1142144108b764d15d98270525f86b9f113a6042d9f939a98250053014fe23a2167f2609fd1e54c6175910f232a4edfdbb460a390719121f7229898ec21040d8409d0001583117b,
  0x274628d1a920c6e2c47b543488d66795b53435c002725226287000086b498468b56aae2da30600c67e4700311bed66320600010d66e86c1eed7cc8191524380002503a01dc6f80086b1f26a0cb4be7943b8096a816c302503b67e49c9f71eece86b98a2829c94094e1960014829129c35c000b511ae2c2e8633b65700517e0a8d506580086a1d04786f4942d40043486a164bdbf713af323e043074ec86bbb3206ed0458821142149fa674be7943bba88e8fe004ba97f22d5fd4890b8176369f4716c899583f0e83e8cabfb3284e90e35760a448870e221f168a08f4914c316e8ed144df9c08e013a0021a85340c7e46593930276c7b94f30437d38a9251e2d45a80086a640d18be0bad5d4845a29c2fd9018830cc618d0d81be8e06f80086ae2e42074346d5d3898a3040007d19551e53c0005c0bad583a0cb908504d1b7f1960021a3aa32a3e8040043caf30890e351443e451412ba3b549ab51965917b8cb,
  0x11a35c0043486a32e79bcca5f49541b850362c442b2c0ac1893f9d73303f2a627b0989f4d2a6311b1dc710e321cb50658008690d4278470aecb0fd4f379806c9783a076075c28851140f8eda920143f5a228b0f6ef911a1277e1b9e00cb1c438c722d4196001e0a9b1960021a43509c111974f307c10800b2d65416a3088b6a695c3b08d68c8950c0778be1b22f03e0010d21acf408e15c4eb2c70e04c0a8f3a1e76c275283f918288029196d31aa88b0ae0003e43b3c2024459e26a6229080cb0010d21abcc03a06ce29fb0822740043509e7e81d03b0ae04c799db09d180fe0570010d21ab86658f300d81d25e715c28421147f02684e3b6a48050fd66ca2c3d852a6475c2b8008690d42304a3aaf3002ba67ee035d95427667a80dba72500a84e95610a208459ec1140a021c04196ed02bbbe3b6028304893cad4c6b8b36ae1d081b8b0f67422bccf2e4a84150001bf190818009ba0287b0111ee3806b94e,
  0x1f04cc7a31b518c54289783a80a8004340c81780cbcc03073812b8b9c3364f433b10e059a19f304e11d9201e0010d21a9eb3f4d81e6016676e14e207609206c141e16d6cf03e0190010d21abcc0320780bc580547ac22bb58aa3c0980f10ae014068f270c12c6583a70a07697b2c08e05c0043486a22842bcc0754954181b162cb02b0624fecb4eb8c81f810c04a7b0987f13e92c22e548d2aee6a64ac46b440740021a43509e11c943cc3f4cb01d03b0364bc1f1db5240287eb8a688a2c4687b77cd451188b77ed4de0171782a681d0008690d4ab3cc11421425d2fa4aa0cfd81b05010d961fa65618ea084b0010d21a847250f319601d0364bcfd8410740c8e3b2d3f40242684b7c835d4588b0dd16c7da656a49f4469a54f850daf07668c2aceda921fa12c004342a854c71ad42500021a0f34231361e1622525988919d538a75f29a124cf997ebe7156df8558005f2bbc509120001e83c45c1e6001aab53,
  0x3880541450e0760021a4353e6f30238490ace14eb34d3e001697ce19eecb52aa5804a1dc3d03e0869dca826a27a3d47a2804f66305c0d342c854a89a909815c718e421e12c26000540a75690a70ae000b51602dabd026000566b80b004b0010d47d1944f610c0013894b1bc1f0008690d4fd1eb798059c2b3b0922340f1c40360a19633c02a0ec0000501acb59650e0820780043470cf30028150260780c81874473812824074059ad9f308e124ee34c68e7583cce10f818c2c22e6820ec138286660640043486a7b8e305f012964e14ff0eae8c16b337488a41dba50fe55c711581cab208cc7b57a58c1d80086b234a814932c9f81d800676cf66c83a0010d21a8083d6d800cbcc02c17dd933b70a730e23b30ec1d424827036cf4f0b873f81f43e0710a089da2b544a60be020099bcfa9da3eb054fb25e3ed1ea3d09990e1c6394aa83a97a40028b15636750bc019000b90b3ae657c2dc4fd08074000c84e8,
  0xcef300280d0fe0759dd0e11a1059e8760de9280c8008690d5d0b2c79811c24b8569805a7087b11a7ada6a550fee8831ba365ce901fba597c5253bc8d27617cf707f0010d0ac0e4574f308787f0010d033bcc036074e20670010d033bcc092e1d961f302a04c0b33b11a2d4f41e10ee19c0043486ae15e60163e67ac23ba23acd1c3187b0ee1e52d34c4d22383b3a30200542c3a43b0cb81f84c0bee2a9380a04e7383380086819c263a17dd3f1ce001798645d2d3f76438c711582ae021d9bb41461fda63558ca1300013804a738050f7714d08c82fb2c43b97a0f45bc2ee5db77704404c230f1460002c49298c4d4168f80147381393640228c5f2fb2c4b787a07f5eaab07787f0012ee60cab47e8a4809b246428c000f51e91143f82762a2f85c9015e8bed19a2f1464846d4517061fc004bb88440885a330fe001a0d2b0fa1e40043591a540a49944fa130004340c8179e603b0301300b38509207905b2c,
  0x10d420c30007340e70253f27d8140cb000d043c88b1054d8f2839012041133549373a81d8000760ac55b2b0be19c778cb056002838850820da1800364688e6282427073a6b8f71ea36a6a32e0dd369ac0ef0001727527228a3680043486a0a1e61f904a4e1d14ea39d35e6a4f665c0287a8fa1161b9d1cdb684e9011ba53e0740720e231ca956b95e19600046a534c21bc5580086b234d127b4d63d4338008690d431b2e7993527b3b20dc1d9d9a4c0be2acf5c656b0e8812023079011d19ce4107c1da3a40b00ac3393874b320e84bb31c0ac0043486a084110067987e40c3a2746e9015c8744a090119ce41071c2c0671ee645d28f62b03907148f54b2e48915e88e2ac004352a12347d1a24f619c004351162141582700c7390400a0b079a630679783d47a2780560021a0f7322e947b1583a03907148f54b2e48915e88e19c0034111620a9b1e56aa02431b546560d81ca229d40a41d8008690d40c83b,
  0xa0cd4e8b2c7983c803818a74d49330120a27607c00086a23c4188b44a884f283895e7322a12b534a848c0ee2de5855e2571c263c788f65923c8004358ff2f8d39344d838400041065248e38096a4d50478820f688465800042cb83083b3900c019441a6cd0d2906e07600004d38a6cd481d800868cb1e6047092ec9953b30573866c07b11a0a20234176822c415363ca09e7001239c0ec2fb8a166d59304dd7d4161df0f61ee3809d0cb8063b14d29b2560ac004340b04dc11a6e1e8fb5f63eb3df3e62bb6f256585508cb0010d21ac1a002820fd06774af31d13a47469502c32b4c297a2b917258add5095e0760021a82b0ee32c2fa536a81b80900a6aa739a50636560d81d8250721b0fb1eb392870144d34513088590546c8dc7082b0010d21a8ef0cef31d10cb0c73d9aaba31161b9d20b34a0e9471157556aa0b10cb000759958cb04a4e0e74d71ee3d46d4d465c22c3702242a32c0043598a7e4140ef,
  0x51ca3cc88761a8531a32721e84a62696e2465c5662f21d80ac004341c4561e61115565c5792f61d84a4001451ea9c89400086a2d4412210ee940858f79969f13d1452320007014c28aa3c858008690d465bcc0beec8fd3b31f0085d60f11eccba9b343768174371dc49e3dc858870f08951022271e4153240d75a202073ae89b03dd7923822dc6091050010d0ac0e201003c013cc68607488b3b5823b0772d95de3d07a8bf180a3947cc134a5322218747ac588410b0010d21a85f0c21342e86377a169c804a0300740d80801e009c2bbe7227e4fd9f6686efc1a88c0dcf00f5a4f8fa1e0ac0e22a8ae1528ec1dce4de11715b2bbdca3c32642fc60315629304c38dc61a4140043597e6893e27a28a3e0004350767e82f8f8196235c483b0010d065b897981ed1138f040cb47c343a6c1b9290f80010d07c0b34c0d9437390070e44e600a6a423c41a213ca400ac0e456cae0760f8000e4a2a29a25640000434,
  0x50831868a6f0621bc36130450208188006b0d683b8540010d0450540b93ad1134179882418c747644b696cfe76652480bb492338d198310010d21a93211a1ee70b4110622e771e504e0fe700121ec739a33a51eee91d1a5449045e6fa5e0b09bd470f52640022b92c22ea855b95e22e000658630b8830ee13806c0947bcd71ea3e93928418c3453790568222d1503f29324671a33480404990002648a48283f20a0005a8821164c0360df99f134990006d4da03bc641c43916b95b2bcae4980008690d514a2829008c361c94953e5d1cc37486ddd2a3e7f92446a1050003e1c488d9c2d044188b3cb3b8090299994a87c000051360658630b8cb4ee1381ef35c940f8000cb9aa83f8ca32c005271661b86588d076e241403b0013b9a083f104e28f28091960004686fa4cd540506339d3881d8008690d415bcc03006cf5cc50767ec6583208217d969c73f4414090211f0235970f11ec170ee1191ee42c9424a,
  0x993728305d1c6438729dc2aa0aa8412a236af415000a0475826000a061f0049e20760021a43508e125951d605018db6cc03f822c12a2d682d08e787a9b2048f01c90fc0b9148310010d21abcc03a058f99eb08e125d11d60c60c40a81170ccb8ec08a10a0fc16c658b220a8252b9949703bba37480ee93b8a04e028e702d0010d02fbcc0ce131d2990322940710e32b043cab86c0767c9b54ff0760009b03b5f60ec0004c0b0130002501c13547fc8e51c25e2983b000d091480a05a738e102705a0001888a0762367d3419de20c18800196d5409c6539c0901d80086ae19ad8130dc1a8e74fb4b6db5aa83904e0e004d0087270d1482d0620021a43501a015e63867642144502b7660740b32c3d611c2483b7454bc2fbb40ce3e018b8911a1ee70b4110622cf2b430120fe663463e43191122005a0ac0043486b381d2ba47469502c1174bc318001329b032c2e0633b88307b93806c0966b8541ea3e8370e0,
  0x8690d43e87105cf31d13f198cec9d1bf2044ecdd207e8080d9da04c0ce821f99910b0388ab9586d028c360234260b8004340be12a763cc4a710dc553d9a7476388231ee640870e32ae56276afb2143b8262f41c03f8260008690d50b20d4153f43653da3c1628e90e1c655cac04c2a04ecca27d0fc0021a3f41ee64078bcc7eabedd90ee766bd1843b41e83f8d78a39904dd3a84c0010d21a82c04e010018013d67ecfcd357987301143f68ccdc1749c3943887190e9ac6bcd69b96048d88102e0010d01504c10a11c249d665418c1407e1173281db550540021ab4111ad567b06e0ec2cc2f9f96501f80900a39809e601c94520b83f0009987883c07a4581f8004343e6e1d963cc73a2084581339809dc653611a2d5a282841617c28538a08ce03b82e694174eb38b9c540826000868e19e6013764731d9827062dacf9882a1a22e9b39d44f3641db450500b90585f0a0d5129c438080483550545ced012a1c,
  0x98a711d602100a0359738665a21410041054d0da2c380360021a4351161ba05bcc4a417030a4f05a7d83c08744488d0c88d0607243c8524c9035d6c0e75d03c3f26b34466cd328e1f90401502a0003d8c78f13220ac3f00086a13135a701ec1e4001a2336a39378fc0980021a82e08c9accd9a24df1487e02e0003d87ba6f08c0021a4350c814805bcc4c8e2dd682d75c0b93599b34469938c5225e3f01582e0003dcc88f11ec0ac170002663d66b82d0000a9d7b3951c69415800868388ac0462a811527a510eea94b895e5d0bc87d0c551e0a800434114231e638600a0a41381b03a7101380086811c249d60520021a1f39b4f300b3439ce09c0043486a0ade602d38806c1488a118e180a81339809dc63439b22243aa1f4b20901285f6d88b83182870ecc1c48128760900043486a0a9e6015020e199608508e124eb0633b0cb81382939c02a7acfa9ed3ddf81e20f20b91606c8868542f8223f331814800,
  0x504654120004e89b8ca8190010d21a9ea3dcf300c0380473241e1ce9f27b691a3e35e6f4dca464854888231d63c3e80b000868065e60240c81781381b07ce1802815052e1cf9a0b11605a6d5363893641403b68a0540043410a0f9e63873e6cb10588b02d36802815a6c7104682868a0f80043486a11c248563ac014069d765a0481f32e0447ac7f0f51f83e93683e0010d66b9384f69e8d10fe0010d41f0ff116209a187e1fc0b44b9eba52e281285c1140f8004351fc171ab06f49828c7b26a0863f800435684d044b82d1fc171ab06f49828c7b26a0863fc004351ca3d87e26b4f46887f0004de9b5380c11ca0021a8f61f86613d0c60009b5381941460021a9f03d608c4b80086a0881c9eb3e008e32b427142082e07ea52d104503e06c8892f4e09ef18d2a17188c0f8004350eed69b54df07c9dc2183e0002252f0776b4da83608a0001bd25a4d0ee2240007b9c29783f0008690d5e601803a06cfd1eb,
  0x440e4210ff010794f51ce0b804a683302651f81182491a7b4289360010d21a8f10d81e841008798795d93b3768360110390843fcf51cc0b93419813299208c0cd219f23d07a9096284d4002020c2cd1aa03c264064120f43183d428a9550a7fca50c1047110dc1ba632c5d1b0d81b0000d014b8924c80043486a1b43a06b09c3fde632b0c2cd1aa0380791fa839cc41243c190186bc144f7beb7d84bc230f71e8fb4c60f51c6554aa11052aad17694a2964ac542eb5f42989780086a4b5f6c374d85289780086838caa9545c24b4000f929e43c00022072108f88ff0010d02f8506a8f323f016044fad95b347d809c7f90e7da3d4ac1102aa38e49ae32ce09c0001986e52c870008683d87f84007a0dc07804798fb4c60f5398560881551ef24cb3afc5ee2a07f8000329c0a58ff0010d21a8510700fc200040027d4e2200798090e60232f748dd914b26eecd359507683d07a8f962ec50850270000647a28c,
  0x1275ca1800654cac2093f0002084593b27e3609784e012028eb9cc3b8144198376d23600043527e13830b2a3b8cac050ffa6c2d4a09431ef1a935c491ea4fc00128892a38d11430010d4fccea9985040043486a0169438c6aaf321c38b1fe0883e3b23ca881111e7072ece57835399151951ec25815411a97910a85090a11403a05396e9be4f4789381ee3d9da37059ea1d7c9062f24287d14217ec7c9f80086ab8ccf8f54d84f4001352754a1c63557161ec2125e9b01559513b0010d43085c65619cfb32a3b83dc7f0251b43d49d0008690d42f8d87981405986e26a999c3b52030024fb1d70a24d8004351044bc0480a3ca75ce60b50660de68b693ec1449a8006acd504792f000361293520dc02a6a1cc11a1ec19a221b00004108ba51351ab08d0247946c0008690d5a734f79820845c859b21d047bb23c8d0d25389766048353ea06a88813a5925e4d49b2020c2cd0870f01b0ed01380086a1b03d082,
  0x18a3094797b0010d0aa8e31c45607206609405205bab010ef1c6806008e85f739c7d00069aa51a720543b8fa54aa3c628c494e9ca460f41dc29e5415b0010d4fc1f74c80841e06d0f48489b0009e2731fb0060660dd118770f6d242e8586aa9983d05f4c83600043486a09e83bcc10aec89b3b31b0e1c0c13f2861842a9d82b7175c64380f61091138b71e0cc1a9cc3d8524108f11ec3ddda16a29c560888e40e6b05af8ec100ad8138002a6990402208a849e5b8ee1d8b24b500029c5700006e2b61041ab8b12221d1124f3d21ec3d14e92f1b8930a958d2dc7715b0010d43b0910de928488008690d42acf10067f5c49ec7980169f0422921ec46bb27163c47b22276621dda15171e0ccf494229c54d320802273a5b7cb7210469b715b0003b87611354c44c00434720ef5c8bbe8faefde01530009c2248f52a20021a158798445632c11dc5380043597c5349a43a4d869ca48000820c8ff948000999a9051,
  0x534278732da21600147a8e3463500043486a36005387798f721435203017c1605c0c2ca8fc8352340c8590f71e24a085a8e51e941250ba2983503b8734e4889118f43220de63929673134f7923966b3c7702c0010d63527b4d63d48d00011a1ed110b20010d21a8b27981ec46bb2444ecc1ab8f066ca8fe9ec292154210f71e2761da0f605854cb52640dc2011015b22693d4d4b72c44694b02c0010a6150872628953793451052e5911c256b2cad800868f7615bde858f7e16be06e0f89f19310010d0711581c81ecaa82c570888770ec5b2bbc989341702fd444c134f1ce2217f0580021a4359ec0280a3899a8f30190350824d8373be0b0942278730f0d19112212b67e66392818d149479a288e6945927b8f4ce4711581c844552c94972bc8538b2000144ec4472b7134b416e30461a3c17e8a03a8ad8009183c4230ee1e83d566186000280918eb2fc3c47b4033040021aca72f6bb0d326b4f62d8bf000,
  0x6a817c309413b83c87c8fd1ee4348027a99e9e13d8b154233d6696121a0021a0e21c838de62e02203b15390d0010d47a9454d8400000d42503c8000e21c8a955215e1c20021a43510b41de602c10422c7090b11a1ec5908fa6c79510035066e3c8d0128a947dc51ec2004ac11391542e40b92601e40b000355712d502e835014731a50370ee88c858008690d42f90b738f31c64ca9a8ec84687b164eccf2a2006a0cdc791a8a8ca8e68e10aa3dc78bf31eced0a9bf24aefc1f89ec044451ce8f244a92c95b9e542a69cf8a81d8e816c8e1000384868e10010d072158570ad87611a0010d4a48e104295d048581c20021a9ec90e08c9621252ea86444cb1d03b45613d21a0021a4350b818404004654771e6035234029d90b21ee3c5d98d47683d4940da1f49c5391f92820dcc80ba3462f86894c29424511a6f40c7948590d1c4560721105b4bb07615e124ac16c1721a538e7218537a5e18710b00120e67925,
  0x7683fcc98f51b47e4a50d14e69bd6d2d806e4840c1a317c3b0d00d268cbe5034e3125390c29bd2f0c38bc0002d45c4b91820e85f95087c0ea888bf00086a9252c9871ee3c4c10f65343b0772c93040021a9864d69b0a51870010d47a98a4f4618000f71e23507a9a04e2b4c5f1820010d43a2975423b4740ec0e45252844c2949b0700f72fc0014da981d85a80043486a1a927249798ee03a10d0f84f42f861654770bf16a898529362721ee4f40043486b33c1ac3001000800929388ee806bb93a477108a2044208a8d075396a84a09721e4a607e8f71d03b0769005c45f80043427a931c505006e56ce60f51e85a878129774ee5100889105c94c0ec1dab309e8001c439071aa41d83b4a496a001130a5a754e86a0ad8001ea3d1710f7320a3ca48008690d439075440ee5dd1291c439071aa41da4f59502f064cc01bcc94107d82813d00142828d0ba12b85718fa27a001dda975305c89480086a941c4872,
  0x1ea63168881000268408683043d87ba975d29c4d486800061d709693040021a8ea2b49a9371a0178b3c4d0001282a84d0ed52e23dc4b5406a60a3f2222d243d769a9318b621d27119e250004340e81c8db8e87983b4a4bc525c388721583306e000434364f30882972d45c8db80057aaf8b91b20003b0768e8292524001cc06ecc1c53320641d4392206941f0390003303dc7b1903269c47a8f42306600043532c5e22626c294660000f51e84617110a210404760ee60c658001671daaf8be0006284088497c20ec111ca3b6144608c000214421891930010d0b53cc2ce5c8bf29e78f0c5e34328664b80043486a3c078bcc4d64b878800869289e63b4764eccbf00086a524bc44c2949b1390f7292001993892b65e0004340be184ee32a7980d4bf0e21c838c881582f01d0c418749c4343e0e14441d4868001ee6406a2711ea6200043486a20924a59568f30c386c2e25c9d90f71e23da67222766350790e0,
  0x3126588c0f61ee64c4a00086a53dca80f028018023a17dc064c926a9e66805d8bc7391b0c9894a7e410760ed974c244a00032a3e53894f0001f43e4d4398770b48372428045e8511ea3e8c914c000b8d7bafc17a2f40043486a0392cbcc8861a29b1cc3b83fc19837444cc1c53320f80601947e694d78a614f9625a8b91821d83b63b10920e8e91c9850d00021aa6a0323945d9920006dcc918c304608002ca5da3f075ad1324000d499c4e2608004341c8560aa8e3798bb170910180ad17697229e000c914f2980021a068234020020e3686f30710e421e1f00e1106a8e255a47e2e46087b0f73262507619f4e49c4a60be660bb41b83c2aa820340001e83d5bc31420e67c002d75d26dcc60940010d4b51721281a0760e837270935a6c294335c4ae233e1a0000f61ee64d38a726003108110920ec70e10001ea3d1661b90010d4db88111ed51c4c7e06a888878681d22693626b2941a0000f61eeb244d000,
  0x6e09b5f095d7c0a75ef9090010d21aa54444f31c795319c0021a4351e8628c60f57db12549bec2d2facf51ee04652c95a205a62ec5d8008690d47111a2b038c723cc220ad04084e2c81704a1cc21206486a6a17e3dc7b2e84da3b0aeaea5b833866a73346be5421551020021a1951f43e5e62db528444a5b3021a0021a0f43146307a88f0e81f44106f72a04407002a6aa4d4ab883be5545d9581c62f5768ed1f2af05e31962e6d88480020e424813041780005792c66852c95a8532a3e461af55f42985d8000720e19a0940010d21a8741fecade60612d2cd01b92b0787310490f030205af8f4312628c64495d8b857694b1aa3dc542eb5f4298408005a8b605e0bf4e2bb0d18810010d21a8277981749e90d3709243405078a2509716a11e1bcb91676a8e25a18812fd1f81aa2203205810c338650c50d8186604dca5a6b0d00021a0e32b0390713cc220ad0be17256510da191a0f8d51c4c7e06a5304a0f4,
  0x1e2e85f70090ca2081e4c90460d43553f25e338f6cf902d48a730020010d07111a1c655c09806018011e61105684b04085f0bc7b9c4935079324118353db3e40b5229cc204000811767b81e0234107b4b205671261c7b93826eb6d429951020002e4ea2e22ec9238930e3dc9c1281c0bf8a50bb0010d42b0461ca9a87e0f932aa396f0c81760007a98c314a4c408008690d4343cc0bc191a787411f36524a596861a9f50812d42ec7fb2b0c25a44a3343980f095a090304347a18c1eafb624bec296fad69acd6e67a85409514c3b0ad0bc53aa7d8cb1436a6e86f3100d00021a90d21e438ad13d26452d4d26b1dc3b04d10d000b613a095352bb89e8000324389929a1dc3b04d10e0010d21a8ce432f30ad38f2124b8a989a4d6434a10fa4f0434000e81d8ab49700029650975ad81cc434000ee1d2ab48480086822c271640b8f3067094398f705dbde032424caa7329680cf74b01760021a4354d43dc4d0f6,
  0x1e83d45d85149c338721581c64415b9b22c25c8c6ca800400279c888263c0b097259ca60c68ce0010d5452783202ec00435788141e28164921d529a4c0f80580043486afa40b3ea1022ecf521d040fac389f57d878c28bed1ca2907b0160010d0128263987c4053eb660fb1f68a41ee4dd38a724dc3105d80086a9a935a6c1862900043472cf19cbbc8730f25e5399796e69b8b9b1020021a0e21c8560719550d0f30880160e2ab95a07d02c000f180902c058001672e4b1c3400002c1955a17c3300580007d120ab95d9980ea3b5aa38a17856c7a98b31a3d17b3141484288410160c194004353981c95a0250fad740b0008690d44108b3c8f31db0090d011c24cc50c68080c34f04a73a6c87411ef7214536492088350812d40092c81681a7ba7512481d03e084116e3048010008680f264a087990a898c2b85f0b21742d02c0021a4350e823c2f85e094e540a3bc71a0180139c3a550d95b853dc245c4a4a
]

private def stream4_1 : List Nat := [
  0x102f7915bdf854f8098c2b7c30be1642e2640000b05149c160c68ff66729cc80f751e334004340be1546f1d80e21d52706d19a390ac0e32aa3395d8ff248ccc7a18d02c62e539613212a17a0af15e00086c4c2480006705819c0021a8ff6665293627208c510e610d0010d64416f19a3fd9990d8985293627208c510e60cd0003d47a18d02d29e409611ec3b5b7b6e210434001630b005a260cd21a2ec740fa1f84913693219a00075a9c264644c7aef6e03b1b7a993624c8004354d89e4a50d233accdb81522f45e4b9b212640008690e1d84900043519a329362d0322640572fb19a001752e0322438004351e0a585d8fc592674c7a7921a0007d8ca5923c000435492964368de0010d0710e42b038caaabb55c58c0b44c19c2ec660ca1f6bdd6c8ed19c0007e0fa5a8b5e9c9911d8331750ce0003d47a0bb02c0021a4350040e9e633b70b3642486169e1743244302c964388753c6025c53540e41f0ad949,
  0x821080800e9e70dde61c10ca070fc0b24454ca2349789c0dca58a0246588b00991ce3c05e36f896908bb00e0010d5c738f28454d322794f0684328000c80b28733b0822459e8260010d21a80269d315e6047092061d1385683365a78640c6ca9a806e118924133a3748e968a4a70be6952627732e008004341c455de62aa2200980043486a009a83cc1161f448385448ceda78490c82be2186519a9252ca1a7d4f141282610273115bdc850028431326a87c48b3eb7dafb0010002644c8000ff6664207ba724e26a08b00086a9ad3614a2100021a1551c6391570cd0010d21a8710eaf30f1812714d501b95b3983d47a0cd7b90a1e29491feccc1a8413e2e768d865910e80b7b9f73c938289f822d47011908a463adb8865000a90cb0ed2100021a0e42b038caad26330461e62bb1da42884101220a9d8306515019400434264388721581c65548c2bb2144208096360c3b076ae25883d8c7b122920021a3dd,
  0x2c429e5417b1520007a8f4892698d12ec1f2be47716214f2a0bd8140002a45000e3987a41b8330f088c0700001ce540a01301e040023ee006020e23886823d84604604c544a10a24441e00700072a05007804006711c434186e194322227161e83ba6801c038000a01ea3d03c4494440cc329cc118280001e949e2805000086a2369944d06e5a0b71cc15c3d47a449118688a5a781522a4000ae0c93cc7b0f711864423151198588890ae0010dcd106534c52c9b0a91943ed7ca6f2c42b8001a615313e2444a1dc3a853af65d85ec5480049f25e259606de5dcbb245152000438763d293cae0a01450dc329a21648889b49788c652271602c45a0768991552dc782ce15c6ad768990010d07b0f7118114432702852dd4d0b22c525c780a21440021a8f51e8e54030046a3124461a20ca9e05922292f118ca44e2c02a4b409996eba8570b85da280000f61ee64db78ec1dcb24460001d8398772d910c0021a435,
  0x798038fcb2b7581042109911a1d80a1cc06e0ce991363ae148070000142bda2513029134918b88dca66278ec1dcb25678fc0280021a3ad818eba06baf81cdc607c128222e00043486a388ac0e31c8f3088aab1521e2278140a4384af1f818c2f0c98b85b51247a814000698a12e86283e85c0000282b050aa418c544d32f25deba0bd9620280015424f2c42a4000993987a41987844426400434014f30578991c4560888e45823b0548bc1320021accd3af26c180520f67e10902015e0021a0997980cc1038f2a69903d40d75a84a073ae06103dd7cf9823126091426282640000a0204d85922288cd103d0772471b84c800868154ec3cc132e2c2080e1c4560719111c85555581496e3b05e0a93987a41b8330f088c070001dc5383c44f4440cc100a91ea3d18bb142142a4000865b63f07d93e6293e45480011b4c81b9cc0282b8d31a21523287daf94de5880a00086a9c1358f615c000d31a25d83e57c8ee,
  0x2a6ef9c88e21c838ddf92e55af005e099726f09ca3c36281e40043510e1b9c5b570400b800435020cacfc841084d883735705a080592193f14c83d0770a40dc571cd29665015c6e88c48c15800868388722d87982a48882b0010d21a80e7980aceb8524c899a0685c0c27e595c0e08503ce483005d20127b430da038004340e61dc9e2237983d47d4101c439088ad79160b80043486a049e63520c2170fc9f6656eb020842056d0c3724f0e63d43c8524c8eb5d73af1c439088aab132578158008682343b01268b2029949b0dc1cc1b8fc1ea518e687905c14a7ca6433ceb4d0ce375cc54158fd056002294493441cc0043401ce31e6042656e2ca18550ec1cceb9e92b82bc8b0b2100e3d3215301c0021a810025290b690a1cc3b8b00af58c7de4b03c6882bc0016a24f2dc760ee52c458002c358249c8500086a3b07709a58c2704ca7b4f0508578001f83d47d2d7132001d7b71760ec40a0008690d437252,
  0x67a0380043486a179e600e70b4399d8350822359e8760de869293570ee1842a8803d1200ebc970544983d38c0427ddeb02b2c0f5e10bd8844f661236f84d09c070008ef1188a0a90560021a43572af55afbcc042488fc46e538f58773d7372f60573d9334dbc1500086a2140702a3ae149af26606a15595842040281ab86e01c0021a435012d49e602b0b8185959f9084105d60a00dc93dab82e0540a80034368a2345000086a0ac080090f2154502576c4109c58af1442ca234779485b8938a72562a8b02c66886e4a40ae3453c0158001001bca71e915e0003708002093c579361400d4198e71cc734dc8ae0ca508460a000028808009164866234970f51390d923244d105780077a54dc78a20010d21ac1a02001c02806a0e4d9322660660d43d1cda1cd75070af0403a8acb2b9421102ac38140e20510ae0ca2800010925c2644d4490ca2bc004341c4f3088aab1522000043486a1dde621971e0b92bb90,
  0x8d65e48500086a041aba4d215292234771445805512b14e4510c9b98c4d10ca10220e521ba95920e0021a0e21c8560aa8101c6a89519942c0b85762b01ec3546b0c01b4a00958a7688e281a83244c510850f422c5e63590a000dd98c1012e93f88b000897111be97f214000c9cfe2e84198c0fd000bad6c0f41b4000d106f01204057c468ee4adc53449e052063800868388718e42b0555514d215e000574491ea188000410842801700086803a62bcc08e1240c38568221446d1606e08ce602e01418857cf60c60380002e9a13d82f93a15e0021a4357df3dc175137e0e25aa3f106a17df90677e63dcc89371c455cac0e40c418daa86e5562bc152500c40003bb58a2ed90c705841146491d18580578772ef15e000068086563f89c0f51f43696c2846aa688d2add18ea216d15e0c40021a8620ac179959f63da75c168fe1f83e93682e0010d071157550aacb102a0010d1c3bcc04c06007027a1ccec20891,
  0x3ae7942950a0ded79ab83f8923d4cf0fa4d69cc5d1a329a1009e2a096c1e40012b228a7d4d0a513cb689e000868390ac2ec0800021a4352962bc2284a07e0e0a104000a018020014ae929461cc0c8178d480c016028ef13a3b44d8959d7540a60ae83f000b4d4d29f14c4e80043526418a24d0a1ea3f07d43a4d668c7b88626ca6d4d12b26c0021a1581c838c2500500c745582ec1c44ac5fad826c000a58c72d44ae2329a53e3b0770a61e0b4d461a92640021a80901475ce6052066d788380068a8701a8d5000388720e318e1bda191a2641dc6380015ea89a187726431c0043571895c289d70f2188090c734441c6a94b070730994468ee4ac3c8008683888d1581c86509192b1b43b0772bc2640021a0591e2cd2993cc06a5201922279c898ca3cf288f406abd17a511a7f3d32d05d9bc8d50010d0710e42b04b4aa9235d83d88512117e3006aaee1b4be8530d5000b0d5f8ec246000538aa5ee3d537cb5,
  0x1fc3d8fb0fd28c0007a8fc1fa28ca300086a38da19e59600e47f91a0247d0e64e90b86503e34405e95c1a94a3f21487f0f51f8b50518f71fa50c004351ac69a69040544ab4608fa0d8be5472562be4f0003433ca48c8d12c328bb5762e11803580043522c75c31009344251c516a0c295dc60a216442a230d6158250000550a281d980330147308b00086a75cb55320120d5c52230c26503ba579493c2231601546e536a6a1ec428004353ca5aa9900906ae29118550c21dd2bca488c580538aa37324113144072bddb81ff1f89bcbcc6b1ac0021a1551c8560718e21290e03d9e5234250000941280003202c058000138940a4155c52070140cce60940010d4ebd320120d4a538a446184ca4d20ee95d70aec2463d86b0c0500bb4542bc1d83b44a0da2144587b9cc1280008514422c00126aa9236898a22f71ea45a359791280021a43504c0b995bcc04ee2c0c05e11e1d06a87920e185c5094078731af936,
  0x39d2214baa11d83a07696e14e5a0dc8bd1f43f13694311b1203611b426250004eb2361ec591a7570508ac88c5ca50c0053223652a6211b0010d0721581c65546b08d9a54c9118351280021a8946565300485b71418a248521ea3e87e2574e69ac2e1a317c3fd423431402341a8d540c094a29cc1fa3dc2d8000b6688a185b0010d4eb9e50a4236432564ae524360221fed702e14c000725a282f06a818a48000125a9c514911ad101aa230ee16e5238c1aa4a8b885c04aa854d3270de3984f0ee54c16c0043486a6883b8420443fc08009816eac043bc71ae85f7003738fa003b87798cbc2d85c02a2092b81a0a53c2231ed25629da24900b60021ab430723fe7485c4ae2885922388d4c83b8a7920524000e41c6388a188d292e31a28d506a5287f0251ea3e8e62d40144e07bb8a5093a82e02f4e33345d0fd2860021a8390443fce61f40b80292bb440a40d4a51d7446518ca0f74f4b507a9490010d4a327a,
  0x54223c3a09407c0021a0e42b038caa8d60f600195b8b11e1d03d8c73ca75c378520aa5241e03f40c0fc0043486a5a9e6094686e30500d534c1bc3096929408c6384e2b48248dbac6cd290291224ac2e0638000ee66c84afa5f25b48d80086a7fd2405204831c004352564ca230614ae250000c73ca2bc3787b00016e7bb8b0f7132248f50b60021a9a21281eceb9e50a4234a48391fe088e71f4014d101aa2340c6503bd20905448f52775084e03d800012e283d96a236234d353289a0d4a516e14e2b0b8a235f3121c64d219e15d4b490044574ac9ed0f600045b430723fc961ce9d2a854b96e14e258af0ac1d846ca187e2360021a4351c8560718e20f6234d353206a529119949a4514c80f65d03b0508da21c33c7a2710b8e301c82239c3f4f52842701ec004354f4b507a9450010d48d3430f66503b839a64898e703505e529031f90a43f8a30f51eeb503d80022c75c048942d4e2830b8c0723fc1112c,
  0xe8d5a5912b2e2e301f000540a614d89e236001ca8010f6250770a11ab4b07f0ec1f8b254b19b1ac0021a83c0443fe751f909cd58119ed1221bc292139402840043486a390ac0e31c42867bb56124e302e1884f45147d0920010d21a9581fe0f0fc8fe1ea3e96c2d45d85887b990124bec490002783586ad2c1fc3d47d0995b02845080086a0f07f9f91fc31c7a8fa09d3a9370d60010d47f2571ea3e8292d83ae2844c8c70010d6758230607e43480007d0e0d30690f63b863cf7964d583085571875c9596a07c0021a8e6128185ab06f18e3545052c2943b0b52a62d21dc8da482b431c004342640887fbcc3ae1380d052048d606380086a95dc647788c4ac4a000868a6d4d3cc1544acdca997181b0b8b560e81ec27209170eb03d80086a9200c87b0010d0721582aa1a42501300c011d0bee3a33497653573800460d3f5f20347710905cae67bb562c41847fb8c0d20021a07b0bc1281f1e56865a89612b,
  0x88d2923b8ac2dc2a8b003f3725653526d1ec044002ec5d43301f80007e1d807b8b8e31348d8220721b053a13920044004341c438c721582aa1d83a86608a1283204901603007811816eadde38d840f5409806008e85f739c7d0f329cb4fa6a055d90b11980700d3b35d4ed0770ec01cb144c8bb2c003c0043501604d2b83e21446e52446198580b68aa118ba8dca6a2b20fc004341c6390aa958566100b00cc5d40f80043486a1282f02e290014009de3aecf4090760de95c1f09488d291c516e2b2582782ea198048004341c6390711552b0a8c20160198ba81f00086838c721550960b00043486a208458850581e5e60270bc16c1b9cc0140fa248f51f513139a6b1742f8d18f72a21492ba5681a0fd958695082844699e09c356961f126e2183d8e421838c200da5602b0138008681568535611e0fccf04082046e07c0e412138b24a0592a74ae83f000795a193607e000d114b07e0f83488d34c2488d8d6,
  0x122095c5a230826684242122c7a0ebd380be1862e8390e29784908c21005a113d6848f5e12bd86def69ed8110010d0710e31c8560aabcc576440952c51dc480542ea5ec304bd8fa2c42ed5606d8a28ae5302f1240021aa4a19a2325390831a0e40007d0eed54f40610144bc128008690d42f3cc022668424213d0029c50550c275c1c87d120890208250e29784908f1189e5030bb3420bc7e4881fa4a8a24976cc044004341c438c7215501eaec6092a1fab147b0a85acb9d728b71240021a85543416c1288f1189e53c0d216c3f06126d1fa342221842fe9111e10604a0021a4220d30914ec251dcdbc47800868e31e60791c438c8805b0ec03c38b8b3283e87f8420440e50925e1761b228a2b94c0bc1c8008690d4464a47981a53c27928e7dd030180f20021a4222c0dbe124250d20021a4351c438c721582aaab8ca03e5d43b04cae84f03d82d80086a88c3e9940ee7a00538a0aa184ebb8c0221c52b83e,
  0x1240021a0e21c8560aa8cd8e6aec3892a4bc096278390b01ec00183308c68368002fec54c99761f82ec2c0001e83ec1ca6f072000492c51e83287da6f5be588128008690d408bcc0c2d583b06f0440950ca4803008c2707b412398774c71d8268780260aeb40cd8110010d4b01591329e0130008690d43b99479815cb68254acd780c2067584885c0250011dcb49600a40fc3d959290094004341c438c721582aa335518773280f82003f1983b84f28c5d0a98cc8220000468ab8c0ec1c59eb560823fc1105540cd2012d119381b1ac8110010d0710e42aa0952f2bb254098cd839896c60c19742ee8ec128001e8332252df07200115ac50d8589528260001dcca00f04a0021a8944ae0f866994022000088260c8458128b53342119e9e80154983085f3b11743e8390e2040464a7210058c68584a0040004341c85544900a020aed25b632541b64dac5456480080004461f485b550c2094004347aa01808bcc,
  0x5100400043534c5280814b06e7300500f6a82d42a8610becf4ec4d40821f4088225a45b8b40231184213f0b916f110c217f70003c000f41943307d90d2245881180086a4a95096e2d0aec4e0eb1d4a783624a0e2a5c761b92103dcc82fb0440021a0e21c6390ac15519af315d8712204a8088ce2487c47a133889304bfc730220003da5e3086f0d702560713c1c90162a0440043486a1902f0117986684242101ed583587612008a5208f2daa30d482f434920118182b2818914c77582305c2785383e8772ea01e0021a4153280920b15982ebaa0c0a6832dedbd1c005e0021a8550c21b4eb80f0b023c4607d1209e53c22434210515cd628e0bc2d9be4828f5b90db01e0009512253c16c00079718160004341c8560aa85b8e603c2c0c101e0000880d0fa241123560821543086d3af3583dcb22d0248389ad4bc2c5b90d91bb0d91da392ed26d03011000564952bb1620021aa1922aacd570eb2b2ac52406c,
  0x1c438c969540b2030023534b6f31518f71eca88471112c064d44ab033e5356d8a7584368a58d266911585b0f35e030004352880dd1199401c169af07466ed180480e0010d5c58760ded78838d56ae1480738a3ae52030a891ec3f096c7788c2b0550a75ee0380014d26803a3bc4692c29c8a2db01c0021a0e21c6f31519112c0b6d5812101c0021a045094f300abb2a180700d0f1766f3402c1401aed00150701c03c2384998ae140c08504620845b2a9b13503193527617c010000c81782b1d7656088118001fc3d47e0fa4da0880002770b4399d83511a03c080226a8028e61e806e1dc4222301e0003205e8923d47d44c4e70dc5f0ba50e0441129f0461f44821a6ad344051cc044002522a00ee2105622312408c0015d2da49432007594db96d12a14c39c4ab8b5962406929b530a14d8159600ba0810dc1a319811000868388718e42aab5d5995d0220021a8550c217cec06215c1907ac5d4f6a507b1aa,
  0x2ca114000fa32aa517e9650380021a0c0088bb66c970a0e41dc50610aa761438f60340021a43534c688070a001e7340534407852c0d1420380e5c58e21c65547205a5165354685d0c2116562e13283e93027809e03c0043508a22c472574c0a882806c6be114004350486504284f05e9583604500046e2692b0720009682517c0bc004340ec1bc0e28b35209c710e31c85555119404a0700013a2364ac138001c438c724d25daa8c58025000288710e31c8055511940380021a81a0b4800fb84f0340021ab8b0ec1bdaf21932805623477256068000e21c639151960560368958150000cc1bd32688028079dd0b4175b49d80aa03c001077161d0078008690d419035798038e600a01e1690035e09e1d0fba2166ed19d61940ef4542ecac25b1c4b544d1702a8070008690d424013716f303b06f6bc8646ab570a46520b0773ae934ffc1709c0320c47788d2920c91415429cb0159373189ba90201e0021a435,
  0x5341640043486a554718e4034d742504f0d89580d00086a651708f75242e85f28604a14c362560340021a43501e069e6074898e2c7a8f40b42ec279f53d40cc1a9cc1400289a344a260e4710e32231ca3fae45cc59c0780086a3540d2196ba0d41984f398029a203c6be1b10704a12846c8a15a256a940d0001c438c722a20940021a8770952908d85b24e164ca9a30340e5c5b460b4029af1cc06606800435352068379146ae068004352d22b12bc460b60000d05b5dadd07589b3806f633b076224080d0001502994d29612c16c000454e62947a9b95285942c80032a06a6c8eb1305654b09e2ba6e4ff0a327c068000475c229456a9a5d84ac0d01a0010d21a8e21c65547200d79844488047716169af25706a0cc2e86139a072299a35461142500086a0715186c4ac13c299fe0494f05fc400380002281c2e0b85768be03800037aa308a070d19a95c2bb45d17014ca1d5815d150a98238004e63d54a2fd,
  0x580547b2b31eee28b0193896de18c17401a0021a8851162081700f3d6cb42d01a00f1307a01609e14cff0321404d0040610bb2813001d502a2cca8070010d53ea8d32202000435010034038053d695c170610ba7740501c2361642f07794013cad1fa97f26ce389a25c01c004341c438c7205f2aaf303b91103868e1f43a49a3d429a940380021a84a4a81b027a560be0003b81c0be24d760f932aa480e00086a07487ae14ac300362ed5465c02f80009e14c1224d17f1000e8003446980d0740be46e268a715807510a250640e45001a0006503bbd4008a594e85e2ba2582e81d3b2566a681d0010d0aa8e31c8074ca0c318288512832a6e280b80385cabe8e616395817c0043486a1c43a3d400e00c00b2ca02b85e601d320a2c7a0ca4e21764f32e67a084459fa09e14d9f34803a0021aa570c2174ee81a2361642f19b940dc0279b420c410fd2340426011c01a0012914b09f2baa712686c0bc000538ee,
  0x21ee29d64bf0434ec7bb8c1ec64e85036948178910e95622e0058001c438c0aaa313c3b9530360010d40e04100a14c0f8217181382e9f565a0d40280086a7dcfd03503e0021a9fe64a2b82784e1ea3d14a2054f05345d2880380021a99434c6680728151613cd481c0427e8fb83501c001c633809c9340d4a4118178ac8ee1d2b800e0001c438c7206b5465744c8bc632c50d981a0010d2110510654d679bcc846e11269fe11e138710e31c80b088b675463dc7b160326a25bc14d35edf00700086a03807a576bc0d5969c70ba44d26853a1443c0591b0b2178058001c8044cf8150001442d032082c98a406209e03c00435328698072576bc0d5969c70ba44d26853a1402c8d8590bc038004341c438c7205209a1901b01f00c01000a4f3bae1559ab0016120ae97067a265534ae14e6a65a2ed5d2320058000a41680f14849a75ca50d501c3306980d237118460570b6164ac84b52c2580700086838c72155,
  0x1c6390c9aa333ec504f0bc00a0021a05303f2fde610f0420a07bccd8363da0e19383a0320f41f948db8ae80c0010d0710e31c8554088155663d47a09e6282f006000868698ca3cc01814c2905503ee2810baca7706c0341c33507545c1e3326a40d41f948db8ae8060010d50e25600c2e25212200c0021a0e31c85542b0440900d409806798acd9601823d1600f80e97eb85700cc00c0007b0f702a64c070008690d5929fe79813e0bc1801807c10bac6c41842738a4080340701e334a2ccc9a950c3dc67a781ea0da52170244b4c5c11f538030000e21c63916a0360010d21abab4acd79e63ac8d2eb4ccbae50c5007ba781eaebc710e31c8b500700086813c2d013798cb40694a06a1390280c8426682c02c1c438c721111ee3d951a89326580a6b786f86bc06000408511432923320340004e0190665247788c580ac9140b22aa311b9204dd4060000183306980d0180020a80b8420380780549a14c2a81f,
  0x2a000d41aa95a04c004341c6390aaabb0085c0b90f431a62d73a8b3500100043501c04d024880605c8b54a33ee8002800e0010d0719550b4f30021101e80587a9b22f8b88760130000d80244c186010004350a6edddc50a02d130a5a74350010074ad4d4314070001c438c722bb5ac5c0020008681901e804002931273cc652141dc01686e52d3a1a802203a569aa002000710e31c8a916b15d0220021a129910ee8b83b96e46fe3400e0010d20a87c0fb05803350104174309e33ba02403875958e281b80b4089381906a68a6dc1c8e81da554060fa29eb8cc500b0010d01b0e31c8554c52e10180021a053a14f30878167645401b437766f3a0b94b768f3e0c2747a1064d1bd27a6de5709802ea3a17fa972e402c004354921a8361b71d03b076aaf00e0019e03a0820180043486b41c46bcc00f4382083267a1d037890434d5e0b0773d00280580601e014063253fc2b8278f51e843d4a2781186647b8e2,
  0xde9210d04a6ae948278850c21550c9d966228810a573f421c19a4f39925cac90925c268328ae4fa4d0058000ee010038850161e83725249e200308f36629902105a7160100043505ce2c2d2660c2154eca5766202405b4609e0f01c4803f4990fb9cc0d82024bc4d2b258895a9b1cc2784d09904c9eca100b0010d6a69ea3282b87a13401002c0050e67a1040380086a1d837a4f4a4201ab85c92e155988210082140287a436d7cb2a9c5331b88e9cc0080021aa578ee0ac938050010d21ad0e43af30191260f47f82781f3f403c15835335084348040000166cb4f70c1680580410422cf1b5076c0240385d0c21d4eeb8a95803894bba03022000c880d45c8b50010010d009bcc4420c9dcb457700e52706a0300002104168a04c004341c6555e61103643b47600e1e83d57100e0000d80a8fa346b8c0700000d2e10d088106174308753c6775db009958e281b80101c010098151e862d458040011313a14b,
  0x6ba0d43e3610120029309105c029c59dd0ba01000434002d39e608d11c0100580710a068372520c2154ecb317fc024213467160e01e05a3980980744d2560a01084f3fc92c0e3ff0020021a9f73f4084108008690d5f98181183d87b86672afb9e63f22c43d0c9bf07e2dc04310420cc051a1bb0500021a85f432950279fa042230a10f415c098004350ca2b93da7d16c0840043486a0b9e6225716169330610aa765c62577fc0e01e1cc01c0e626bff2560714daa03fc3984f0ee2b213c4d0993f40680d000869002014010380021a0e21c6390aabcc222086478260380383644001932d320f91f4bdcb28ed5f42f0618c48842b9458b401c0021a9fe03813cd11fa5c20687d01c0006447b0f75125356da8b1e809800018408038364409969929e04f0420021a080556f308e0991780380d1102ccb8d721a201c0021aa784f67dca101a0006447b0f750c060004353f413ea68f962e6b0da23701c0021a876,
  0x3c0f310002c00434006e19a7bcc6a0d382e8610e2774f180a6a8e283e15b06e3d47a0040a281127018064fa8f93eb7d8fb4718e42214dcd91611dab880500086a1d00b0504c07d5261ea0d40819e8040010d0220497a800c6b86100800c004350160261e8510c201221b4e4b2140ff35d0641f1b080900002c46b4e0f822d0d00b0010d5253610dc1c020b3d0160021ac3d0c201221b864b2d38281f5
]

private def stream4 : List Nat :=
  List.flatten [stream4_0, stream4_1]

private def exports4 : List (Nat × (Nat × Nat)) := [
  (1356, 0x800000000083a00000000, 0x804000000000036),
  (527, 0x200000002840000, 0x2800000000000000),
  (1170, 0x8a008a30000000000000, 0x30),
  (754, 0x1002000210460000, 0x2000000000000000),
  (380, 0x4204520000, 0x100000000000),
  (531, 0x300490002064900, 0x400000000000000),
  (825, 0x400000000011c200000000, 0x800000102000010080088),
  (419, 0x41a00000000000000000000, 0x10000010000261000080033),
  (335, 0xc00000000002a00000000, 0x22),
  (384, 0x40204020000, 0x20081080000),
  (724, 0x8211491a22c66000, 0x8000000000000000000000000050006c0080000b8),
  (363, 0x800000000000802000000000, 0x1000000014000000000030),
  (526, 0x805000000000887200000000, 0x804000000000022),
  (559, 0xa020c83a0000e800, 0x2008008006e),
  (801, 0x800000000483a00000000, 0x34),
  (1177, 0x4000000000094000000000, 0x20000000b00000000000000),
  (609, 0x99e200000000, 0x8000008040000100800c8),
  (829, 0x800000000081800000000, 0x400000804000000000014),
  (463, 0x201a000a00000000, 0x10000200000080003),
  (824, 0x805100017021000000000000, 0x201000000000),
  (178, 0x2002300a00000000, 0x200000000000000),
  (200, 0x1840180000081a00000000, 0x0),
  (362, 0x110800000000, 0x1000000110000010080014),
  (752, 0x2420000000000000, 0x100000243000000000),
  (1026, 0x1100110021000000840000, 0x2000000000000000000010000000000000000000000020000000b4),
  (1027, 0x100a00000000, 0x100000000000010080007),
  (1176, 0x9104200cb10, 0x40020000000),
  (1031, 0x200c20000000000000, 0x10000040008000000),
  (341, 0x100190000001900, 0x200000000000000),
  (51, 0x100490200064900, 0x800000000000000),
  (312, 0x40000000001aa00840000, 0x10000aa),
  (180, 0x100200000000, 0x4c00000000000000),
  (222, 0x3012104a00000000, 0x10200200000080003),
  (95, 0xa031194a4086f000, 0xf00002010080047),
  (223, 0x104000000000114200000000, 0x102000000000000),
  (258, 0xf033104a00000000, 0x200a03000080003),
  (156, 0x110000044108, 0x4000000),
  (214, 0x8000980000009800, 0x200000000000000),
  (242, 0x17021000000000000, 0x800820c000000000),
  (273, 0x95008400000000000000000, 0x20000000000000000000),
  (22, 0x100000000cd00, 0x4000000000001000000000000000000010000000000000000000000000080000a7),
  (57, 0x300020249004900, 0x0),
  (29, 0x10046000b004d00, 0x200000000000089),
  (66, 0x400000000028000000000, 0x800000208000000000088),
  (74, 0x2c010c1104000000000000, 0x102000000000),
  (86, 0x300110019041000000000000, 0x0),
  (126, 0x10112020e00df00, 0x20008000000000d),
  (102, 0x400000000138a00000000, 0x300000000000082),
  (170, 0x2008700a00000000, 0xa00000000000000),
  (238, 0x18001040000, 0x40010000000),
  (280, 0x100017c240180000, 0xf00000014800044),
  (295, 0x4000000000104200000000, 0x8000000000000010800082),
  (202, 0x3000920006029200, 0x100000001000000),
  (247, 0x202013820e02df00, 0x4000003002400018400a6),
  (303, 0x1a0000f0b100c000e00000, 0x200a0100000000b),
  (260, 0x1001b0000302110ca0ce28800, 0x4000000000000000010400000b00a410010c006b),
  (278, 0x1e039000000000000, 0x2030c0080000),
  (83, 0x2004a004a0000, 0x200000000000000),
  (48, 0x220012028f00dd08, 0x100040000480000),
  (58, 0x6000000000004008, 0x1400000000000004),
  (40, 0x400000004108, 0x40000000000),
  (44, 0x438000000000, 0x200000300000040020082),
  (69, 0x200000000005200000000, 0x400000000000000000054),
  (75, 0x20000000001d200000000, 0x20000000340000000000090),
  (26, 0x200142820a00c900, 0x4000000000000000000000000000000100180004000087),
  (125, 0x1040180c000c00, 0x1200000000000000),
  (136, 0x10005a00000000, 0x4a00000000000000),
  (137, 0x1040da00c20000, 0xa00000000000000),
  (150, 0x21202020000, 0x20000000),
  (162, 0x1200000000021a00000000, 0x208000000000000),
  (197, 0x18000000000, 0x1000000110000000000094),
  (228, 0x1200000000025a00000000, 0x0),
  (253, 0x8000000000438000000000, 0x300000040040000),
  (24, 0x200200000000240a00000000, 0x408000000000000),
  (35, 0x200000000000242a00000000, 0x408000000000022),
  (254, 0x44200000000, 0xc0000000),
  (270, 0x4c000000000, 0x8000004080000000000c8),
  (300, 0x10c00000000000000000000, 0x10000010800000005),
  (320, 0x6000018001806000, 0xa00000000000),
  (318, 0x510001005100, 0x4000000),
  (327, 0x401800080000, 0x14000000),
  (333, 0xc60000000000000, 0x10000080004000060),
  (338, 0x1000100010021000000000000, 0x100000000000000000002000000000000000000000002000200000),
  (144, 0x100200000000, 0x4800000000000000),
  (347, 0xc60000000000000, 0x10000080004000060),
  (215, 0x2420140009089940, 0x200480002000000),
  (378, 0x400000000004c000000000, 0x800800000000000000000000),
  (304, 0x1004100010001000000400000, 0x4000000000000000000020000000000000000000000000000000000000000000000000040004000000000),
  (177, 0x20000008280000, 0x1200000000000000),
  (211, 0xc00000000005c000000000, 0x500000000000000),
  (281, 0x838000000000000, 0x10000080000000039),
  (266, 0xb020300009089900, 0x200400002000004),
  (224, 0x201a000000000000, 0x1000020100000000b),
  (241, 0x400000000015c200000000, 0x500000010800082),
  (255, 0x400000000100200000000, 0x8000000000000010800082),
  (296, 0x1c011000000000000, 0x40000000000000000000000000000000000000000c00000000000),
  (346, 0x200000000360200000000, 0x1404000022000000),
  (361, 0x80018031000000000000, 0x30),
  (389, 0x400000000018000000000, 0x200000102000000000082),
  (390, 0x400000000138200000000, 0x102000012000082),
  (391, 0x5c200000000, 0x4000005040000000000c6),
  (375, 0x200000000360210003000, 0x404000002000000),
  (381, 0x100810000000000000000, 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (240, 0x20200000000, 0x100000000000002000007),
  (279, 0x2100a1080a0000000008080000, 0x8800000009a),
  (113, 0x10344009083d40, 0x404000002000000),
  (433, 0x210c210000000000000, 0xc00000000000),
  (438, 0x10c231000000000000, 0xc00002000030),
  (440, 0x100a10000000000000000, 0x2000000000000000000a2),
  (401, 0xa00000000265a00000000, 0x408000000000000),
  (188, 0x18041c40000000000000000, 0x0),
  (334, 0x200000000044200000000, 0x800000408000000000048),
  (187, 0x1a0000000000000000, 0x8000000000000000000000009a),
  (301, 0x8002c000000000000, 0x100000000000000034),
  (316, 0x200a20080000240200000000, 0x80004400000000000000),
  (103, 0x1004180000000000000, 0x80000000c08000000000),
  (128, 0x1000100010081000000000000, 0x80000000000000000000400000000000000000000000008000800000),
  (163, 0x600000000120a00000000, 0x0),
  (186, 0xa00000000004a000000000, 0x404000000000000),
  (21, 0x4a000000000, 0x2000004040000000000a2),
  (221, 0x204028200000000, 0x8000000000000000),
  (269, 0x28082c0000000000000000, 0x804000000000000),
  (263, 0x600000000120200000000, 0x12000000),
  (173, 0x20200000000021200000000, 0x14),
  (168, 0x4020442040200000000, 0x20000000200000000000),
  (183, 0x1000100810001008000000000, 0x4000000000000000000000000000008000000000000000000000000000000080000000800000),
  (19, 0x81000100010000000000000000, 0x20000000000000000000000000000000000000000000000),
  (152, 0x1a0000000000000000, 0x800000000000000000009a),
  (114, 0x800000000047c000000000, 0x344000000000000),
  (127, 0x2442040200000000, 0x10000200004000003),
  (161, 0x1000100010021000000000000, 0x100000000000000000001000000000000000000000002000200000),
  (159, 0x8000000098009800, 0x200000000000000),
  (41, 0x2442000000000000, 0x10000244000000003),
  (45, 0x8000000008009800, 0x200000044000000),
  (97, 0x20000000000469200000000, 0x96),
  (174, 0x6000000000000, 0x20000010b0009000000000f),
  (290, 0x88008830000000000000, 0x30),
  (212, 0x9024000080049000, 0x2000000),
  (63, 0x90801000000000000000000, 0x10000080000000009),
  (328, 0x900004a08c009810, 0x2000000),
  (324, 0x10c000e0000018000000000, 0x82),
  (147, 0x1b025800000008000, 0x100020000000),
  (198, 0x2000000a8024c38000004200, 0x100030010004004008a),
  (160, 0x2010458201486000, 0xa008000e0000000),
  (282, 0x80019031000000000000, 0x0),
  (43, 0x2c00001104000000000000, 0x1000011200000000d),
  (17, 0x8080000b161c0100908d800, 0x20000000a0019001400000f),
  (61, 0x80800001104000000000000, 0x2000001000019200000000d),
  (62, 0x80809280000000000000000, 0x20000000000000000000000),
  (142, 0x1002100011041000000200000, 0x200000000000000000000000000000000000000000000000000000000000000000000000102000000060),
  (108, 0x1300100000000000000000000, 0x800000000000000380000000000),
  (15, 0x20000001000060200008200, 0x40029000000008e),
  (33, 0x439a00000000, 0x30000004004009a),
  (34, 0x30a01004300, 0x3001c000004008a),
  (1, 0x100000800cd00, 0x401000000040000021000010000000401000000040000021004010000000000000000000000800000000a7),
  (36, 0x410801001006000000000000, 0x20000010b0800000000000f),
  (38, 0x60010001b031000000000000, 0xa0000000),
  (46, 0x10801001006000000000000, 0x60000010b0801080000000f),
  (56, 0x1f031000000000000, 0xa0000000),
  (68, 0x60006000000060200000000, 0x10000000100000000082),
  (70, 0x200070e9074060200000000, 0x4d0810000000008a),
  (90, 0x1b025000000000000, 0x81000000110000000000),
  (73, 0xe000000000000, 0x1000000000000000f),
  (88, 0x12021000000000000, 0x80400000000000000060),
  (93, 0x41b051004200000000, 0x800100000000000),
  (28, 0x50266200000000, 0x80000000e08108000000022),
  (7, 0x8220000000008a2000000000, 0x804000000000000),
  (14, 0x20000000000060200084000, 0x112014000086),
  (30, 0x2a000840000, 0x10000000),
  (12, 0x800000000000c5008100000, 0x20000000410000002000000),
  (53, 0xe00000000000000000000, 0x1000000000000000f),
  (5, 0x1300020209005900, 0x4000000),
  (11, 0xc00000000000000000000, 0x1010201000000000f),
  (16, 0x10060000001a000000000000, 0x1000010100000000f),
  (20, 0x40200000000260200000000, 0x404000022000000),
  (18, 0x9000000000009000, 0x44000000),
  (4, 0x1b467840200000000, 0x300084020000),
  (6, 0x4100000009005900, 0x200000004000000),
  (23, 0x85000000000, 0x400000804000000000054),
  (0, 0x10001000000010e02090cdf00, 0x1004000040000000000000040000001000000040000000000010000000000000000008001100040000af),
  (8, 0x41e02090cdf00, 0x800010004000004),
  (2, 0x800018000800d800, 0xa00010004000024),
  (3, 0x20082422010c4100, 0x2000004048000000000a2),
  (9, 0xe0011e02090cdf00, 0x1000000000000000000000000000000000000000000000000000008040100040000af),
  (10, 0x7423040200000000, 0x800820c004000003)
]

private def stream5_0 : List Nat := [
  0x9f2be8004b1a9223a6c396d7f44e7fac95661f2a48002e859a94ebf0012c5603ce1081f3113db3801a1cb5132cd5240025c5f424c476c250d360424ffa27aa85e8bb216bc294ca22d4438894eca81425ed879944002580ee8b44e9a0b433193b00006c0d1a0a6c0009601f31103b081a1d026818b444b1706ca80e5a898ee2743b4ba177610548c6357944002584b1580f3a2d0840f9889ed9c022444c346aa72d44c851742eebe97810e9b15035fca25f4002580ee8b44e9a0b18319360004b0962e3a2d0500a8155ca02304db576b68c105b650abd081ef3c3e88a1388ddd757c02c13436869d3ce5f4da4808c42b6c4280baae5306d48526e61542b1de3bb1c188328d010a800960278056d38251684989c0f613420abd8281b430a1e72c05aa4bb709611d04a608cf28c326cbdb4a16652159aa6374e4af95d2b6764d8d1f2950a8009612c4768ef2f5aba9f80a00a8558545a9b03b8c693c9acce085a15,
  0x7b78881d912226700e0a5c9040d641a659081b0770ed2f85ee6eb086b0ce85d96828a42977db569ab88610ac160d44970009610452db8982916a416530f920c89113380706420ee2723b4be17b610d619d0a8215a85bab7325c4b8004b0cbe1001925b4f0f6e2d653be920a8011338070641c841dc4e47697c610d619d0a8215a85b9afa0012c465e6248d0504996a5da19d1280d5f40ec2054e9f295036396ca45a8004b171192b236d406a10cb19134ca1b17aae21944296d2fa000f5c06388076101f52ed0012c5ec3e00f61141dbb67101331716a0012c44187c7b032c004b096303d23c5a13e2785ec2e825a3330893cec1be0a04506682ed90680d99c74390f2c59dc85913ca8b75768cb5b79e73d8790f6a373c08e17a00037062ab8871c924cd060331703307704ea73b3416be84187d9cab266c093139b08424ff72daaa8990b17a5d35faf05da970b510e2253b2a05097b61e45e800a92972512fa,
  0xc9419e51083104f5e510009612c5c488e138f6b1487c0ef04d64ac2a570db21437944002584b1210f396045a9c17145087c86c0862462986ef7a1c099c42b0dc4800ca7939c45026d6002584b1cc59104709c46eb25d880cca62261b04c0900df5f91386e82f23c382258ba098452ca19d2a24b0d99483ba72da9946761685da002584b18282844187c196ec559e2906b0d905c3701ae6433a4bc450e0770ed2f6c1cf98004b49701d96a0002784f96a25c0cd059f301a24db58835da19d2583b0815392e4f951c1f66c396ca44b8004b157e2117d0677b61e43dac15841b1b5800826f5d3287c5f4002584b183d0d24dc2c8ecf3a72c5ac641f160084c4c9e1ed8450cf4012e3de86a0c71404c86ce21ed437ca77d21c113380706ca8ee1da5f0f89f3610d6202952150791b59f30012c258c148b420c3e2b3109204972654f4f7847067d024b8000310649e13b08e4ca002584b1c4c90406afa8269e83392e,
  0x21f3717b8130001002620107000009879bfe1eee128d21e6ec8708e5ef9327b9b7c9a04c004b0a8015b3986f0720e0098160291b8054500120140300444caee2d65c7677a20a66c90e21022c11910d3546e8536399644cd591452a45c8ca1e04c004b0cba3bc7697bd5ac2a6d99339cd359b8bb69a0004709ccd1500004b17b09f83ccec000bb52e03306c82ed90670c0fa43c9b17b6a3a7c88411d95ed6cd5944000260404037d2ca9eb3e2ab4d899d5566c40068c6d600258c650089186583682813c22a540d8fab1d04c0808097680072d9a8264f93e6002580650c41ba2d12e2d4ebe1a9f35dadac199134160365103171219e760831053943ebc15922736a436112ec61be2e870594770ed2f740990b202a84b8001451f23e999b3f215408004b160e1f03cbce0ee1ed612c10d93b0004b096304c413077121f03d87711cb256143686f0e07717ba8ec65c48009612c559c3686f0e0770ed2f6c1d83800,
  0x6889092b6c04ac002a055a7712e0009612c4e445a0def384e08e470ec624c1602c1202644b41721c412bf112ad60907708b4adf025c06dafee15d921e438b13726e0dc4749c800104c3006749cbd4228770f2971f483690e002581b14ef16844c4c8311360cc1ac063b4bdb0c28a61588af50012c1cb45a0981210580d3902384e2377ad1260b09811312d5f882826180339b149c1dc22be94b80d8e4000962acd5f87757e002584b109c0180142642882de6c5a8591d84c0891218fd602371051260b413896180339b149c1152e036cab7fdf4e4eac643ce410a5ba720004b04efa4e2d44c8311360ce038346c4004b013f9844f4126d7168499f30df05022ca20c714512db201a1b009839066bd73dd4006c9e9469b10260003daf576610026038be9654f89d9536a60ceaf50012c0e79b739c23a7b8ed2f65f19d2f50014a4899125ea0e4004b09629181b4ec0260e1474f911d5027bdffb843b4bd97c,
  0x2560025817b1dc5f0778ed8b55109d0f91f54f6edb605324854c800d319156d1123ac0015b5c20eea18e4000963395e6d7d0de1202620b82619f6a24b256b86ac912256002589742d0bc9741d625600258e8c026ebdd81c80c68940692b132208a909c11cec51c1b13442255a877d745517eb021f404c004b02f63b98cb172a83e9901b10012c559877345a5caa2fd6043e8d10009605ec770efd44c659015434400258bcd580224a900096054a2d09c11cec51c04c0911260b41349d12c300452574d81c90fc82be17bcee3ac4ac004b05ea1e43b9b739f850d1089c183bcbd97c256ceb0c0d3256000d887736ea1ac5e7a21e43b26e4c34400258d7d79cf34260481302244841349cb011b8605a2ab4ed9a22e94bcc41522a8cb6af8ca2a4002580ee1da3bcbd97c2566087d360344485ae9a2000d81b19296c0000ee9db3b8ac0ed8006cadb4ee3600004af50ead6e6328850ce66e4ac0053621e6f17baad,
  0x2563d09707b57a1b430b9643a1381680c7249582de8c5af049db8cf08211d79a600c804c004b1c0fb4c20e8c0f816d5ea56af60b4970001383d07a0009621d89585b8cb1420eca185800cfea2941fac52b4608692024dc8d87d2b21346f7240b4098664b04197986919ab7095800dae4ac004b1da79bb46083142199799c719ab097c8691e8002584b15aa141c762717a002584b19c116a22c4688e85413821051121ca0530aa2f497013d184add789fcc2278f98938241be0a04551c1001c249c740d83386c51a98112879066aed5abda5da2136a65b8a362da690b2143d07c8fa67e04c004b0cc84ac4fe6113c7cc4988e1381bde0ac9c753fc420670d8f295c0390f26de84e14cfe5ec7733225600258bb02565484709c46eec4d108956a1dc3c9b1d745517eb021f44ac004b1344acc3c9a20001f4412370184ac4e3b109013105c130cfb5125a4e07672044cee0d94d8b41cf3acaeceda999e864caa305,
  0x79d3962d07c142b00d13da1090da40bb64825661bc8206c2f241d000cee64190c235c44e421c01dc3b5a1308318b917116c17800258ae15c05b0d700096043c8755b2267021c1c12f83bc76b581f5a8685b753c8691ff0c20012c4423db064f78360392d82f1702e22262f0004b021e43b3faefafc2ece90bc1845961c1c198c5ecbe1ae369015bc9af178000260357bd928339a200011421a792b2003309f3cc904837845828548004b081f1689588e138a2d3bb9e0981f0063b0090114970620ca1bb252490ce0de1abd7c8791dc492b0009392886725c002584b11e9168310650dce2124bce9cb0d43e307ab74a4870ca5c04ac006647615f424045098939288671e80025845083b286330098b58fe46c6e8b10921f4ac0159b3624110262e02ab94050098fe8130012c1c72198b40a029b94170002584b102118002c3490126e2d01320c420838bd0a414dca15905008c1338e0a12cf4e8b848f03c4f89e,
  0x8b40a0138211786c41212b7986bca90934762f0003af1382391c23d7620303b84c4ee8141d9af0004ac4f09f35e4ac004b00a215afd1b10012c2589af820881c88650c614b20248cc28992303609e24c4e08e01b998d780096014f13ce08917e8659af0ca1bb3141412613e0603b08792833bd7aae035d41af0012c730a4812613e0a06fcd42727ca3c070030d78009612c5d7c0fc881482b64076091827a480ca8891006f0c59884e08e470ec56480c0980dc44bb5c8e4ac004b04080ec5e3b28221442b24f49903c311522562f00009c1268f4a90009612c42880642916802028ce04ac004b01781442b24f81e9304f89e0c504b3868c08b9da0a06f178002583948b414e22e2788d38223c48178ebc4f89e184188373880188f1d9893123989e70320f89e05e000825987460453e7050378c20012c095c5a13e278a90620dc925c424c86a03032a2217824c473c67b419c3e64a82810c5e0009612c731480,
  0xac4ace440f3c809411a53b44f3f1a09c11c139e8a3d470e402e05a0ee0583825544cad1c784b103a6820e9476fa5572cf62e04ac004b17648104e04447ae3c3b870568f42f91e400024ca923b390002584b139116811826b4494cf212b13e24c4f2150e0e40276d140c27021a3c41203495800962e3f450448188183222601b865d286b0969550a800962f3ede92b138239e823740cf443800c09c1682e38f44c95416e9409643ddbe99104f609580096294e0789f126278f205b0e1a00f200096294dc7b6b09a1050000c479866f309c0d6a167725510816b3a3ca3c8002584b14084ae2d09f13c24ce402508411105b8f01a1c03523c76b799c809c056ed825a554cc0c7439d6227ae5e385e43a925ed6b20f970ce9175d8e3bc76e0dd6bae0e400096018829a493ac002584b172303c299b40ec1bb08dec434e4b6182b48e7200038f078115003900181bd1e3d61386d0005bd7a103c3804471e4ac004b0,
  0x5a8854003cc1385484723947a0303ba054ee0ecb80009624ac4f89e2e0270471b40b61792b0494f6ed43e00c7824ac004b09639aa0945a0b0124122563680025889fc67986073ce0b739c3e2564f6124b8000963911f73e109f47c41412cfa4ac004b096204002c348b42f20712b0440a4d88242e072207852c8094c133af138239d8a387a88f41a83702c1df20dd84ee9c9c808109ef5d2be49a9a225640bc0012c2589708b424c4d89e368854f24487253802795a20c42083a57d9a999c8a20da21784e21c478030b800096014c3121c5d8ba4060ca478ed57509ca1d325db1534cc00258052c80854000590ae888f20009612c7198cb8b414923026368195112208181be0a04f08682806bd776b760251b4000e3c2484f7206d20822013823831a26ccc034da0000de6d3353a31386d0004b096303e2d052c8094c65826760ebc2789c11ce3dd8a380ca1201b81644591eec6417ae5c0004b0962e3a2d051,
  0x8ab1d2742fc7a192183c725fa98da90b5c41f8004b086243cddc5a1dc3b49c97d2f8d5add989314674f11b0bb4da8d292f00179ef6bcd7ac1ee7cd934ca82ef80a7000dadee40f0f21f80a9fa4040dc262937d811435a510fc0003f07b0eef1e0abd69761902608244d9f5d981a0fc00258bcd7782254907e7301301ba519721ac062c37662083f0009612c612836054116fc24f88aa280605588c2311e1fe0fd64c25ac397682c35c5943019097ea6370418dcc475d1a94e31c21dc4e8beb161f4d15a70a70fc0025842521e4388396188b9d623447d4b3f8770ed2743c0be92625ec59ae8fa29a538ed2ab6ce798f28a7813600978009612c50c8b8c67168299e4890091c8c10441382739092b041cb812b02b2d50aa6613e2704728d0b61792b3c109220c3e2734cc00258ae6236b942c3c2c381820a3f009ea34004b179d3943e27358a1242785b4d6998004b1c892d5f0beea3e20a7e84f7e09ec30079,
  0x9621bc29d10859168f2c2e88aad2234781050be23c793cd0c23d00d4120d73e4151387fa3dc32d4d1f61990b2b71f8c809898748835bfa5cb4d8989ed23a745bc9ed000a4e9019020355a90990000c1588190320002580f01da5f1879fe001799dba8a0627980007b0f2fbd4982d3ca00127e8c0de6944d89313c29c0a9b00f73e6c9a654137c0e300078f054320354d08242283c01ae82f31b0001a31ee0770f21ede3c150c80d41ba4e526114d28009612c45c219bd1168126330a67911039009e95c2d85e4ac128959c87a4f867e92b0012c4a689b1262793d87c2570411e04e01a9611385a2560004712b78205495800962f84410835a971c3ca7b29a002584b18b40a010a660a26c527a4740814f3f42e0761c037a4c0fcec8a69c8466225e6ac502a1f5cf87e0012c5ee12f11222963bd60fa0551c94d0008cd1887725e002584b10fcdac4f89e14e054fd20206a130ffdd0be0035d9c1376e22830159,
  0x5681141e0815141f8004b119a719b5a570560d81e2550d730d4989f1262795f07b3601be0808e7400300ae1919a002dea9355a00258a4738c7180067e72093c15a990001c0e336b0563344f89313ca660809c11c6c034aad0640d6d481601a8c1d0a261080f1df4c00c1491350cd00027c4f2094d00341e0367417600abd555a002584b10de14e3b5f18b46c23c07b1391e72ca3c8f41ac0b00dce28263d9bc2c00d49c8ed2fa5f10131007857c809e671e7b549323cd621e9fcdd5f046d4c800994746d8b4b69c2b54900028e50da59ed00199709eb0108798001b07ac054d80009612c6debb08b47b622bed88c2704753b0780c5c781598a9995a8823ccafa8f00d0d6fc504a6a0d3476bc2bbd23460620cd2135a623a8db3f48a908cd0012c0770f01dac322d143272cf546800960238f287951516834a9388a9a28ec463fe1b02e4597e144041447d4a3c09c69f62e511330009637516211daf07fc004b0,
  0x71c09065a5304ca004d89313d55d66bc6018b0dd38350868069983c76c1ec43ac89aa404a53011780025817c1dac358814a5900004709c5860d5db3a1078b0c0039d4140f16180075e2384e3b106a8281e04f514a00004b0077168141c650027c4989eaaef1806201070f792507c06afc9d404538c002583af8b42384e27773ca2c3c8770f80302640c514f19250431040dd05a80048a00001b013e27aaba4138c002584b175f168d802448c32d6608a7620dc1a84cc8e82209bde02c1e51c2800fa6c00020b2560d6bebb11426c0004b14949181912b0012c258b8a8191681225219609a1a8bc81c24c4587775e9ddec09ca98209d8bde59a0d6b14364150dc66c381780025817b1dac30a2946622334000bc12622c3ba724ee208203de1780016656248224442baf7620dc26647406f79c587902ca011c07d178002584b117916b025ed0fd038958513627f4132045321c0669c87642704723947a0543bb8f,
  0x12c258853b451690c95704c014086cda5303c5b89e13e24ce31e83681612b67306e129db4f936800258a22726b9c1a9d14146d02283c0bc984da000963031d189c11c6d1d36ba0bd3241b9534ab04c2c00c7847a0004b10d18ce07b935ce8881ace93a2828301b409e876874c94c2058a983c40a718004b0963168141c6891172704e120e418f98530b5041c8b9444001484824c1339d2c4f00b6b470e06072a0327507d104fc827cc07e026044d2f1e43d93ab3207652481a77736c022e8378bd7062fb5a53a7a081800960b69fb45f32a65a2f2a08ba0dd3aa7500049cee4b85b40010f01502c8141da6108b0484f0907ceb44005efc4e7cc004b1bf493d238b84168101983200a0401dc0f4982784f86279ba30f9bf20d0718000640d28885e8009612c429056bda04112c5abd00161a0670c6889100691791202c4e020e418846275c0b845e8ca2b409174e730c4e3c5e0009612c511225179168e340e,
  0x3ca00258ad75ac474da0009612c4b01072bf168da44521656e2369188e1722c86b986a4f528ee2723c09b97dd3e510a1b2b62e650414783786edf84796a02263d0a9774ade3e4fe8fd7cc6d8dc6ce2a4004b15b8b74e99bb4ccad4da0009612c42986fa20796fac1556827217bb33fd0c2189e8d4c46c8e95b5ca64035cc3320000d2a4f0de534001fa4040d4818009612c6f42258b42f481c0e71d8cc124489c041c831b44400e8a68264a61692c04e2a226d5109e4ae1782da6143c9580a816a9c0e8004b10821252aa6138c488cd99852ca88001c6250ac9589ee38c00258be17dc20ca88002023c581b102a23c4004b15d0b98e89e8000a85511ee38c00258b9182001484e0911c2710c85a4b13c02dda697695c4104f7e4fb84f093d8e534004b10d0960e303a09c94cf42570bc16d30a1e4ac0f80a81629a2784fbb5074000248414d2984301e8001041c888e13801484a199e016eee060cd4f080a9c6,
  0x11c7f60adcc2c80da93015236808e5cfcb1f37a211ce3031062019372b6d08f522107a8d7fac11623d4c3b4315200258993a2d32441ac1326002584b12c1754181672c80b0020035b91682f394376b04e5879881106210ee2fa3b49cb0868a610e580096018829e864c259d468006d68980a8103fa40c1a83c7e01ace8c104d5490e880096014e886712c057d469ce3a36f0379d10012c02983c7e37c43d9d11386f289e58cca5f47697c524c40e88005f13748da8d0012c27ca4f0a6794350620e173d34a614bc42cb3dca5b67940009bd1810913015020e1881835078fc5f83dd0de1b2e35aeb516fcdb960236b74f28000540ed27a4c0c48980a810206534004b09636f607c5a7dc0143822602a40c1d83c3fb0381a94d3210a1f688e138fbc549b42aa42cad9e5986a4cfd42b8550a55a082a5e3d8ca2fe2865119f8a90003b87869f2865119f9fa0012c4865dcd31a4572ab92c63408ea8db5acbd98104,
  0x514016f3103018798004b09628110336b8b41341304108e0b4fe1934aa0151306b81f80449bf28181905480085a08e1720b4080cc190a910a694350704d3038c81d1723041278051380b4fec15b98168428009616fc298624bc42cb22615b059ce88000760a92624f0c4694005bd7dc640001906d627c4f1e534b038499d1326215eb410138214004b096224cf28538591da1346f002f5af88130f627217a3ccb30c00606b4059c41ac31511ac0428850001a4343f23ca002584b107810db5a70980e3c358680217c4fec2f06b0c20a87b13904029e712c10c4de15f2fa3b49c97c620624f366b524744004b10540ed23a4f326f367cbd60d01beda1a500005408103326001b5c0f7dc01434864327038fe83534b7d60a89c820eccc800c7308081e1900012c01503b51493d261030a60540b5e6430f343008c1214ad1e1930012c25894d15303a2d093136278f29d10e01aadf269b7f0fc85a8d7230400289c,
  0x91eb39f94419202f356491885252498f10012c076c5a276c30c21856222f0004b10058cd2be8c44c7f02685a10a27c49e90511031d2db910e2103207b138fcb570f19a82a4003d179e270428009612c45e45a074144d888548e086072091521c0355be4aa9610343f0865444f8933a22793485a4a609ae6410074002584b14d3168131fd00a041512014c20582f5e64788844e6af5a2ac841c41583101348005656fc8990b885b35590005656fe212b20016fd58913217b35592d10016fc85972180ac8005ad9aaac4004b11de3b75698430acf1888c00f2b71609bb1800001f03dd5e271e488412ea2151000961041c8dbf8b4270470052167f4b2036d5ea0cc98839a60f8e91ce7e5458770ed2737475b0d0376b71348009612c52bc5a1521141e1e632627c4f2a244c9a4132533fa1692c5b905a1ed2aabe0d62a40009f13d9ced106b06af550100c5440004dc1072227002bd62061a0063d54d200207dbd,
  0x49f03d05a0476414c029a5076ef0c988979a2a4004b09621482b5ed020f30e445a44a2f608deabd00161a48088a18c338241531191022278a94c4587786a0993ba7275e27040a39762a0224c1602c0d41ba548308150505809ea4e569af95c17e57ac91132061b48286f20cef0ed2f63bc770cd6181fce8e2f28a518841652cc44e42b0e88f218c5b5f68848c911116ee17c004f487063a82e9c20e778004b0cbc038048040023c62d20742e1fce8e2f88b200b296622711a239af59222640d509044f4768ef1dd20e9a48528a51a4330e6be62c91922688ddc889af0007c0ef1ec542744004b089512e0cc4c8351368393da6913a0dc4f838dcaa19aaa166bc002b757c224788009606be2d028152002584b10758122d0050211141382505311a0720971c108230510ac8110369d04613a23da24a62a42d8704aa0b61f8cb1e227c49a88818e944205e0188742d51cc140e8004b079eb522d08e1322603cc40,
  0x1220a010827c668cdd223d41691c0284312e534192883ca0d5c983a0012c2588a98b459a2282904f79c12c46822824028100a21082369d748811034471161dc11848568ae6d12535782144089c0b81691c25544d1260b00c05b0fe8f8708968856a1af88123c5e0898832403fc911bd24a21eab8882a4004b02f23b876c5a276c30c230e1bc744a61de332a9db892922eddc6f00033c67c92b68554664cc80096105e0c44c8331360d44e83713e0e3713bc00258911218cc599ad618e744004b00c402c0480500c0100700150916a2641804f1360ca09759068211c8c06e91e78ed2763bcbe8ee0eec6938c1b89c6120e44f1bcdc4861119a7b43668c735e000919286bad794a0de1bc0025848e88123d44441920226488bc92524f564941780025840f00a334289b128a1ec4e3b25797b8299660012c1da23d8b41ddee0213fa8241a9450012c10ca250a6169e93d4138334004b079903a2d05105008413e33,
  0xcc80ad5a4450fa20a2328a5720f83085d7e0e56618f111360ccc85c8b2e61f7d6ab1042caac47d4a3c0bc8ee1dad098498335e002c7cbd19e2a6bb1990012c258c290f30a85e0690c8e61f7d68ad761dcad83b14b105e000ad760cc98009612c61289788b0ae23199730fbeb599320f756238bc589a962c8bc0012c258c250db115cac46bac2a56205c8b344352c47332002589bb5acb5ec48a90012c0780ee1da5e8bec5a2722a44531363a1f5451990da651ca80c1586202e89712e002c1d5497a33ec49d5ac2d10560ac0012c46795b5ae33c00398ad62f0af9bc2c1554f6929332002589b4372b9d7411d29a000dd9bcbaad40dc8b46a44a40056bad23780056b0c217510d831780020a87e0da2083eb957e14ef4f80c11250ca231d32825c2ed83a22cfda134119c2a4005557755875485c18ba384b800962c65626a40fc0025845a050098fe85f0012c25887e8b40381d05f1527230f3cc48103828884,
  0xd9a72b479f00012c2189bb37843c7797d2f43b69fd3563ad58a48b335e42c5cea735e0019ccd318faf8d78009612c607c5a00a17dca41040893c1582a8507f45e09c11c6bcc83ee47b7c83c2b4178002584b10e1168d7c45568b19f0c460ee1b51ecc3b7aab56228a0b916688447d4a3c07769f62e510d7800be46bcfea8a05a0d81f3b47de2083686972afc26181a02c224f81b921656cfd52f328bf8a1944aee6bc004b15af758e99b90011d5c89b15269aaee00700b30ca2a3d01a1dd10ab90ba6bc004b0962eb336990b7a03838209b0a0d41b1af0f30a6151b97c22f0190bc0012c258c250fa2094503e1789603686972afc05601611242cad9b88567c00f97a3f44e4beb1d372650c435237200054dd6158002580711040f8cc81f8591d801c268de0162d3f00b804ee9bbbd4d61a158f01dc3b4bd1fa2725f75231d15807c0011037760d6f85d216ee9df05c374bd8f800085a2f2170bc0012c258c25,
  0x9612c43c07d3e116a092481130a0fe28750a27042a380da03110e9b72e1755cc290ef0a91ec2b1043bc9de38d3e620a331c3e00002702b40c7f00004109aa14450897ac8e0368690188874f3d50ba038412b9d9c8f43b9f00012c43c2208222f43305d44e03806ed61041f51bab9da86bc2684e490818159af0012c00242c8ed09a37e6d822ede2d05f0262703b8850f288036e377abb3c7717a277a5889e9f36e3e9a09af0012c258878408e522d04208882a33ca301c035e80702db04a1402b11224336a851382143686972a8841f0310ba99d5c85c0ef0a5efa3d855a584142b1de4ef1c69f3105198e16d0005b52696d0012c4408a1b7aad11e8780f0002584b18d01a43207010a88736d53731049243d17581ac30889120262176a8104efe17c3035e7c2d19fa2dab956b10b2da00258ae35c45ccfd0009610c47797d2f54fec0b251f47c0004b1949294d79f0216b975396d35e00258ad65ae5b463ae3,
  0x3380025800dba08622d084c6e175f597a1dc5f49ce39aab4f601e3b342705bfaa1000041d010301c8254a00005a0da6020207ca00003c77841753f0009612c6c281075d7e22d02d01c8090583e7e01ac368617e29644542e4e29c95a879b3b0a4ab15f8550aeeaadb23b678a0d3f4e20025817a1dcc4e2d1394e400258d780fa474ea864b2e33d6bd764e200258d78a3aef8e4d695ecba0ea9d50005b4350704d56f81b607d5e27134800390eb0d780096027828c7596ce4527c120540d81e26a0d78640d00c41240cb68009602f34ec5a04f79e2282500a042233cf88e1e0b682335e8ccf804e1780010bc140da039048464befc82e2d4134235672380ba03110a330001e1033d0084039049f00012c43c1af0e07c15a2333f89a4d780096285c36a267be22844be208881816a550ee8f53f4c34d200148bac0f2954004b10f09212304d44c85d19800962173542c40f2eb11e87744c001e8885114a1d0b800,
  0x50130d5f5b49809aa14be238c1721563d26269cd5552338a94426392404a0ee5732f44e4becbfb6c58ce0957966e00860da5e0de8b59000012c258d858b4a022286b0da186234d182a9608e9093a422a174472009c95a879b3b0a6cf42a282500a3c2b624c4eea89131f52182904200002584b185e1f6181d54e240150a325aeba06791e2185705dcc635649c9937b200002584312c057cbea328b43b4bd2942727b48f6be99ec758516419c410c4ea767333950800962474489c752952218d37200b5ebb9000012c07697a8b44e58eb0a208625942940012c2cec5a863670b015f2f43b87817d26e4e4880d33dbafa6d2322c900ce3ea7800685388009612c43836b4e224c4709c4fca5036869078a0261abe7e09aa148310b92fa153e2c7a67150bba77c210d60009601dc2ee020551621200a00a01c0242c84c8f719bbb4427f70205f17960eff16dad50ac85cbf1dc3c0be9c068500cc198e3dc6b0ce36c,
  0xb1f32e231102ac57c8591b39711ecf891ab4c04c214028efcd8b19ec04de0f19326b246c004b09627488483706c9be22c4688faad6089138f5698099130051da3b2c2c865c004b09620d9374147e5114070610db11905cd14b10548e9093a50b84544732e9c8ce18f3aa7458eeab284508001041ecc60ea800654c74a11d1000c0d82904338002584b18ef1e21787d5931e6185a08f465cce431864fd581c3326a4c7564418814b479333218571bb9970012c0bd0ed1dc5f72bda00840c188979612746a2943339af94a1892c65926b0916722e550d7699c670004b032f0a43d5a08630ca97c2a8663ca15b3332e002584b11da3b8be9791e136ad017a3a26718e997687446ac0d35c55c8cb800b391f0dd95f2c04423f56d3da8c8cbd2c6c675ccb8009622844e0420780ec160308ea011df5554612d8e4d69c0ed0e88b3317634d714c199a4d5bb99c0012c258b6bb670522d20201c0f10590011c2720a86d,
  0x50a1041f4124ac1a82da207ca1988000050eeb84200e482074004b0408e5127c1072316815428056014d7e013fa9a44f0153584003526ab7c0da1fa0207c46c4988e1389f836c137e40683e081412a0c0e084a02076915375ff23e204908832468b81c0012c0bd0ed2fac222d1392ad6da6881d0012c25883d06e0640e01d8b10921f4ac0150b23b00384d16e9c2b34de0ea9105a88a50085c4611c424cbeba88f67e649815fe3d49f306038002c7ccb21672c858009605081d8074dc1f0408a15031160ac460db04c0d209280210cf55aa4446cc8cd13a4424e01d488f67cc3b015fe504e3b472360002e9d4997686e991b236000cb9c023cbad6c95b3a80025817a1da5f4773188b44e4ab4d13a4478e04bfd7d660671875d66780009f308176da4d799674a5e91e380751775982ac00258ab3a7016a91140236644c04d1aaa7488499730ecb1a396428000181b041ea2c58c1400012c02e83d06e9bccbc45,
  0x492f69e39d239d835a4b12224619aa1000012c00e45a0be0a01182600a043009af9d0278fe1002804f8350704d76f9c986d7a6af40607c402fc81f01c000dae0901d08224de223c0ba031c39400008802e91b4c2e482080e75a825138934780310e85a0d097d5e8470f7abc9f00017a19913e8c01a0751e0932360008d941138238a11007240390493e0d56fb57b930821b500a61018175109000005033213e0004f838084cc8400800004405082eb924c203820a09824edadf0470b6ed52f80c0db4e8a100017a19913ed601c5080040e03a9f450b6b1089040766e27c199101410002043e81d20024c4e0842364f9c900e412500355be74dabdc983c0da9850085d0188848d8009601402a4ab008f5a096330da1070cbf202c11d011400001c008bd60d21b5e561901a4f8004b04411688585d046e4930ce801c10504a2776d6f8239e576b4e80b11b0012c05e8660ab2ac035b944e1b406e1921600258a88,
  0x5e4c54af153676504004b00ab1d401c1401c82513846084795d2a1e01845c004b0c0f1682084d089a2dc401d40c16e30eb20182843e0cb1027493e8848c4701209428c60382d0d27325d4a0af222e438578ca38fa275b8af001aeead18030ecb1a38af15e000bb15e5be504004b0282e975b9752f43b4778ee1a4c606718767cc54871535e4cd4af0d2000504e3941001b315c14200034aa446430061dfe1e9342aa4a08009605e8768ef1dcc635dc5a30e4388793c68ebc85795e2ecce1a79891a4cec690009601d82acab02201a164766d704af604109b09a3781d026270472207d042c85800820e5102042088826093ad01c03435070126270473b5d5e12d339008281f04094078c1750e6b2d67aea6495320000036ec1d67adca00009612c417940196918806c77ae5e4bd17dd836d8e91cec70d24a4912638d50c49000000c4030044084002207cc4c9d0421400012c363bd72f45f4770ef0c21b760db6,
  0x2a63d416c0c78fb2c2106d414884068af000174a06ba283324a125f7bd04c2d18127e3d55c3061083d4004b02f5b24768ef1ddace2d0842784ef641530012c402ac243b054066b2827acca09420012c258ec139c5003806d00c01000e338b5acd6121d04a09ef280c201a2dda9400012c02a475c090500280e412118213f274a1843680c43a45c0060708211026a0603a2846588305a9f7658840ba9052d80ed94748e06bdab4600c399168faf8e3d75d7842c0036b8241042204d03a24c4e08e818f582e86d7d1a485d0004401748586615e24c4e08ed6245c6587c107ad05d20944e118213a50188743685a4be2bc004b001c0362d21c1741b5cc9412f5b24768ef1dc4f09d884d90ae0e91c039c1699f2e921c2e8006ba99254ca08009605062d3b5d6e5eb648ed1de3b89e13b108c2364187380738baec562a54d9ab481742e8004b0d16113653a58b49f0e91ce2ebadce017a1da3bb6313cd12c2087187
]

private def stream5_1 : List Nat := [
  0x8d529a35ca71752a254e8f9542f0004b09625f4be0511e03b62d13a1742f0da2e536c2e80016237643c8733ab046daca4c2990584ec29c178002584b123a468338511746d29b2e81762e80016237643ac15941a6355aa4078da6ce363716ec4b05d00096015af6c1100aebebe87d1e8a28070484162bc004b1b8a0e923c0f00aef2fb0861120391d20b1180cd4503a0012c02b5ed798016b109875e835e5d7d1200dc25be37c81801d0009612362c42487d2b00545a0741402a055c662f00e69dbce09413c6000a043009af13c400118af17434849a3c7880340605d412874230420daa19032bd1081383e3c93ca070004b175a1042204d40c074658830f80b53eabd4fe213570610da21d5d241ab48776900e01a348358703229535968b30e748e39c0300d1c690009608812d45ad95184e91c08c434a318d2000dae0904d03a24d1e3c422e0348de8d1740005d0af0e01a88589313823b589171962043e6b4,
  0x512e7e52c6a94d1ae538bad1f2a2554a9174002584b146890e2d5f60f41e622ac579afbdd94460fa131cfa8a08611505cfa512939f846794729435c6994d7de354a788f1ac5d68f9512aa548bc0012c02b5ed01f04402a0b6d6ec02188f001120f9ce0118002588d20742305788f13af71458770988f4410999761f16206c5149442283a0012c469bdc48f03d26005432ef05e3b2104267462c547490c4600e51482c2188c0012c44487858af345e0bc0012c258856bdb0440288258ab02b10d30001b8eb1a5bda015d7a0d06eec4450a1138b30690000742bdee40f0ee1ec02a3d4321e43e23a11ca294584308a13105a4e4a203835e7e7861901d00096015af6c1100adadd789c11cec54504c086114970af0012c41d3cd58b7c857bdc48f03d26005432ef05e3b20f290c0720b06440dd980c0740025808a1121f6c628b8b4a283784c88a10c22c469f482d273f08cf28c0706b8d290efb87988e8e544ca5,
  0x376444b005e8b45f07693aaba4007a5b02d85d07ab5117edc5b83721d22fc00185312c2c80000334675ff8f500051ca43281e80025891821cba0698009601e6b600e47d1687717c1da4e877da89ff3ae9ec7c8fd7cc951e16cd4314d8b23b3590590001780340620b40010c5e000b522f1ebc130df8a05e000c34181153b717a115270bc0012c02b5ed8220144fb6b13c8345d6597ba19c1b2bb7b22105d0000f223c4987b17403905a2508618c338bd7e4f181c00c1740005d00d01882d000431740005d62a0def5c5d000962e5a5a04c494919db867b52115270ba0012c2f6c750077a2f540e4871680280e0507d51f22501202c420bd59823c004b007402c4786e3ac6973f05600a03e08a0d44a0d81b867c4a0e8004b111ef7123c0f4980173f2190de2eb0e68c76423c004b11781dc3dac67de1305d3b24741e45d0009601f62d28a88a10c22c464173e9272518cf28c06e7d0c81ae34bb57877dc3cc47,
  0xc2a9ee17b9388c3d2184472542fe9b1fa2d81d0001113786eeaeb50b605b0950009601bd3839306f86d252880c16404208a4472edeb0640fa3d5e397d2745f049a3e0f2f747a11ba6c7e8b611b0006f0ddd646a07c4f596c38ee075a9bf2360004f088390b314406f06ee4c858009623a05e06f1b8e4ce43b206eb143edd773f6a4060dc000e49150430d682deb80d1d000037a4c7261301be1b494370300939f2f1c3222301b6a5dba4e08a370004b158a90c3e879c2c10ed4ba0018370004b0128278444113908f428bce4861e9ec86f06ee4c5e0009612c45c4118b40171389f6d627a22a0d17911807447416894218323ca2f5f93934441801ae1b7ca2104566a9761f63c42f1eb1e6180ee1de3b49d47a164f74800bf6233fee79482e65c9739608f91f885b796ec3a4740dc5542c80012a6c6d71b20d6216002580ee1de0391f45a17e4ea9b6a61e85b08633daba2fc0019cab4614822fd1ea00258431,
  0xa6cb9ce70a70006ecde1606ac624a614769cd407d96c6233c8ec9b296e3300023e0f2f74800f46223ed8594c17e4aa9b16c2e8d005f800b202044f86409728006004198edde3a2221c6ecde564222d39a81eb3e26ccb99c77042fc0008813c251188bc0012c002e2741b1683a44588f1183a000963a32e2df2390b14468009612c43a4768b42544f89b76587a2900e179881e724358ab48260370de2367d4780c914d2528473e10e3cc540c16423d4551991ecb017d2745f1939898ac2fe2b8740007ea9b6a61723300010ea1adc0cf8bf0003700720b0860c885874390900422cc5101bc1bb930e8002584b12376d138060446795c9837c36a2045084976f583e8f52fa3b8778ed2745f03a093a7b73edb3c72e744973911377590b0591364d588029c81051d88923198412e48740012c2588740fa27c2104307603802806c4e0121647684d16c0080b0137e9262475a6f222d26b0396d01902385c1e4f2c45,
  0x6e192e79731a6331742e723a1d00000d01cedee823c8281304506f82a42c0004308a82deea4e01c1ed0d06f0c8f1c7a8009612c5de3cd58b1684210b5a446d05a3e2060c843879986031dbbb33caf743007d82a0d87a97d1dc3b4be13a17e2fc000f420024c95103065718064f9826edc3786001cf1d118641e80010400d01d742f33ab1089d83c92a0012c02b04308b79d2720b7ba93c0680e0f21df3f40d0c81ade31000012c258bbc79ab162d084216b488da0b47c40c195c610e1e66180c3caeddd98647ba1820a87d78f5d0be8ee1da5f09d0f0200c447a1041f64a985d362985b0ba3401e8000889bc21c6eda635038e4a80000d01d051dba430de13043c15236000219594161e40724321600053a0d14e00258bb2390b15de07d114212d2289aa290021da51b8002584b113e3722d00e41610c8183201904dd98604461a1c98a706ee70450849761f6ba17d1dc3b4be13a17e24de3864b9e5cc698cc,
  0xbda8340290b0010b45fc2e1717b50d24c0de37021832b52031d00f41262393d23a0f2370004b158a90c3e8794f43d0004b096282ee85f001a332f8de61270bd3b23c8618f43cceb1b8191f58457404a9db8360996407a0f57aaac0931305586689610bb5169ccdb7b6f85c86e00021e6ef33b7f2dc42c001d93e2a6c7a8009601aed41bb86243cbe8ee1da5f1ab5bb1e8002b33c30d6370004b158a90c3ca784ec1f46600001e01505843b52800060bf0012c25889e17971407c1176482f0f05612091dcfda90182e8004b0962188371d634b7b42b06500b201c4411a2a8340609f06c29c41e260f8acc420a70012c2588b214e23e2d2cc0f221240a794f6f69ec4820fb20d6448435d95853800127799e33e80ce10d258b200023d660791089e53d83214e002584b117423523a4c8b50b8590741783705389f1e82fc498f521682c818320193e609bb77668caf306010888c345277acb1e0abc72fa3b4be13a,
  0x18e74538009622083cc750092d9c8ad4bde1802e3f072a9604481a018821cd8371b800258a0501a03302ae74b13a4300a77988befc8897e029c0008242afc044898a5e3d87927514e002584b1c6614af690b48c01432a0d4400dc1b04a0dc1884583b13423de63c512623c0051519627d3d87911e1dc5923a01823a0588f000349d780bc962384e28b13400258a4740b0300600d43619c45d151262451f3cc1321e53d88b000ebc4d3c079822c458009612c465c9500400523a500e82682b09910491539c0a0161dc071b081c268003de59b88c4500b76226800090112b243a0009608101d83a7281442b24f074002584b10a61544603a14e1d08580b174371d909510387050ab558b8a83b88e137779cf84c01904c1d00096243c4a89bc3cb152180f0fb3d84d5a4087546d28950012c25885317e8683790fb520340658ebbab148780096282ef85d05122283eac721e0004f8dc6d6370004b149091923836,
  0x14e94421da90c81af0f80c58585f0ec2fb550c218900000dac4f0dc70c4aac9a0901a03ae823c11446c8020c1b80027c91b2008300700b4110541a92a0000d81bbf123600002a0d1b829e7c86478e02c5f83d4f6fc03c86b78637000593096e4d0480f1b800053a234161ac95a5106c29c0000d01d6a5dba6808a29c003dc81e1ec02b860759f80700b4165142199011e0025806f0dc144d8c75008fbc1a837416e300680e0d68630720c0c81152703a0012c258c5a04e0841d1b10493a047c48119172700520a641c831589ce881c8c100ae4240290fc1216c2e0a75ccb9d2c61c1783701d92a0c0e540d00c9d41f65e08223609c004b14c25dc27af0824f888c07d8164a8000f60c13008d8009628a0076059e09608780009213dc6bf20c03d8004b1406815c8849034031f16050fa2052c4bc9e1300303c143c02c6e000962f85c887d1033f68fbee09e29c1d8434ee3709797011202d140607e0e543f81a,
  0x408158210444120340700fc2293847a280d62570088d7ae22c003d0c6a1e1d90950001903788fc0224d1e3c713823c003d10f6271eebd94882184780096023e2d1b1c660910cda22160161a4350ca1883720d06c0dc2508b12a24c4dd1578b3e53d8cb5061e51d63011c3d453ac901d3fe1b08444b0de80067c870e0e08ed2f84f59d40737022c003c1018f5c33e2a44a888078a7000ebc4709c504ec44080b01e1d1c823744a10c060677ae20b24bc50ee254004b0962811c745a0ac23d23e011270b84a8ba39029c4f06a0c48a12668301c0f27ca0b4469ec2187c3ca97a0a83511e00005a9972003c19a0b174001b589e14e0c90480ecfc3a0028a70013e45d0a700ae190d00eb8082c1b5c614e0007420d01c29d059e508629c000ba00ae18950ba0008347411b01c979058331740003806f1b8ec8e461c11c270059000622545d095000401c30bcbbe46e09b8c0d6400004b09620145f80f41a0f41da0b,
  0x12c506b9306d7012b8bf000598c80950001bc6e03ac0224c4a80e01682c5f80570c0d60a89c0f68eb2c8870d6eed1186407400106b9305a2fc004b0963839062588b42561720b0642fdc30bc06cfc05386b77688c320950002fc02b9317e0030e68c764370004b09622fddba7007829d440dc1381edd965956627835a23bf76bcaf9bc2c03b4be17d27395d8853f5259ac5f800236279d9090b5537ae20f820a1ad8e31e5966206e000110fc44e08747429c0000d01c8f30e09c82a03f3e9fd236254004b096303e2d00570c0e84e09d0f6ec8ff2b48f02540700b4167981a83c4b0e623cc7a8f66d0f411d5ce2ee9b2e10d670d5b83a0012c258e0e4189601b47971f1ea3d9b43d047573d8f1761ad70ab757c7084a80096022c47c5ac080a402a047281082b20949b8551480d01c03c352210c825700e0b390f5f4608b0012c127c5a0a4159103940ca0908588f0012c0298558b503845825c080a67c005,
  0x683a803c8ad46c1bc3089d0012c25882d4ae9a1c7c5aa200ea22a2488c1ae23b9501974e625fcbfb7e42cab58534663842a8e30ae390ee1da4e4784736331d0c73170f2ed11b1050c21bda12e623a274001602bedd5b81e01c4d7c378003d477daf861001a23531100b20025880d72b7710fdc8ba4570b2167b1f5e16f2db2c0b115a0c139ebe03b8791a27311883a39b7475d5ad328cc01d0009612c43086b0bc1a42c86f0ac0f01dac57c4b115a3b73689a03cdcd074002584b10a6156f445a81c15815025c081092f25300a8243806f01a038078dcbcd83a0a89c13a8f29709310e910150000541883706a4c2979c838cb9602c0709539d6fcb395c5b60a8004b1074e412f00b01c25504e011267204683513c2fc0282a1d00d92bdc005400258b8cb8c7192b9aa34e0f1562613363a0004b09620a8009af82a962f8c5a1381ee175b4b8c8e91e06bb5c21c065fbb5e40caf9bc2c03b4be17dcaec414902a,
  0x1551e71db418f458cdd95f8f8b727f47e8e77ce3a0db6ba274004b09638390645a06c0eb008bcc102b43489dc0a17006a1f17c1b42ee0b72aafb1c88e13824c1f23251902c4268c986faf1b8322f45f49cbe2b6d8f46083a0012c40f05f81c95d345c8ba42384e093a4a0cad495c2c963d19213827a316f003b742fae68be0012c25889d8b41b705e597e02384e09307ca33464c3740031192211081771bbebb865e8be9390656d9f163d182274004b01100d816eaac6e9bcad8ee1db2fcbd17d2723c26d1c1a7b00dbf9a1182000e011a23b2fd6ec2b17e001f8e1c138eb8568009630392b88e13824c8ddc00d2035342320656a442413d18aec35dbab5087ee415f2b8592e689d0012c736e0611c27034a8b07c2770285c01ae5436a574d0e3c1d5d220f63c1d0009612c44ec5a0db115cac46034032e9a09449312fe5fdbf21655abe22ab0a68cc7088f0aa38c2b8e43b87697a2723c239b198e8638ca317,
  0x112031dd3bb0ba07c004b09620c07880c85280a1503e7e02244b090774f842ed8303e07c00097bada98e99605ba258004b00a093ddeb9505a2244503e064a2d4087d06000258a597315a2c9bef72a2700640e47c40c4b3f0120344320301c4ad00f5831594bec415b20c570792e739436ca217f6120780014d327628180009605e4775841e03b41803e058078091fd75960cc98ac61381260588a22ae4add76306d080f0001e35acc9d8a1c4002588c10350b23b4268b6070ad9062b825d1f0f1572ad02ed835c62ece50d11b7480a217f6123440032e65851c6d8009605e8770ed2f2c25a09441a20025842912f0aa15897001758da1d32c0b746080043e890320be0012c258c0e8b47984709c88a0f1f7c464ae1a418d1044911c3639598603149dd313b7e4552b40ef378c7194604274000ee1e0c5d8c98e154002584b10d370078c5a1121de385fe776eea38e378e43b87697d2723c34f983286c5d8e478,
  0x2884c0581e36d806c005655208c8488900012c258a1656716ab2884381082cdd9957156a108fb844bf21183a0018734606d7596e9cc83e060002584b10e11681d00b01c82c5f0350d78d261b6b03c27c4f01f2daaf82e0698e10a638c2a8e40c01b280980030193bd7c495c45084c7a1f6ba23e1dc3b4780939b42400f0009612c5d4cbe4da2384e09388a0c2234c0064f88e3257c7a240065fe2062582c8842b64188642b77d11c770ed2f45f65f8f00ba66e019c15e94c8b59286e20c0002cb7741744b000960885dec5a0bb8dc4263977c3b89c97a2fb2fe9edb6806707551a12b6dfc480009601a41e65e4da40c06221826ef71b8321dc3c07693938c6a95619b24b4c9521e16c8d70bd474b6f1cc876860600004fcc36d627927d9282b64df809c06ca440f8009612c55683603d8143489d03e2095a3e18520ca153950610ac4b8aa138078005d6d4c580882dd5b23201800003e3c4f308e0ee0f9f8395,
  0xb3c624160009612c43ec2f8609c550ad75d033c8615c99c2ee63294a026ac9399c7f663c188009612c4e38910760b08e82047ceb03cab55281f61799ca6f0c0c4c315f8b5ca25770580030038d0d40c0004b096307c0d5ce01c8320a45ac1c0d8508a01020c222a830d51190f85d4c20c668b9521246836c4782ab1b00d4e23a06c4709339c8c8421c00741c2f02b89a4357600ab1dc3b4bc97a2fa27744d79a8430c7fd7a6942c05a31412f4c6009260360028755a9923fc5898032261c5831f5ff3cc559e012eda4558009603b8769792f45f6bccc761030cc3b4aaf42d058097628abe9892613a000d09ef6dc25c005e442c1c00007c3a4ae25fcd299378d0b189adc0e8003ac1207483e03a036210e0570ab4600c898768f554671c79a406c004b00ca1783802c06d4e20f01bbd88ca2d002002028e389112609812821456eb51555a52000e9198032261c8103240a985a3bf42c868cf3d201b6dd98555e,
  0xa5e4104e8009603b8be97a0bb16b1c9398072fedb53d34270659b7f2b60e8004b096266f0105d08008007007c671690c2093fb60c2cdfe2b70ac862e01dc5f49c9c12c67029ec035e8dfdc01ee2d6399be831000ab13099b058002583ac81c6422d09f06027a2283688ceb40f86a43e8902f2619a20f8e910923b11c163957e44783e0a1106a041d08433c7033799130f66b440310b54520a81f000adc1d05a82a0e8004b10da9601607c14220e0a83a016210e009da90644c3d9a1400c4c050e993af85882c0012c50b2d5d0843850000b335c10b09d0012c559d380628ca8a03a00071c48d5a300644c3b477e8310d19a06ec0c4004b00cd05005c151140b0489c946447a67ec019d5c66617d9a00b0004b10cc0812023e0f2a52a45a0592acc3e82c001a320a00b0581ac0fcc30b88fb3908403e002584b144887e2d05d88a986234d107c4248e9d27e479623bf14b222a1702c46447818ab54e41e6ce99c,
  0x828eb85686911cfad42884036001c88053fa0780da0906a07c4e08e0580d81889b1262f01d06a43e8902f0aa4c20fa689ce2122830286872a032ef91eba6ee8e9084381a225fd412b606c004b09629be0aa58017052f90a097977d18c1376a210e007023b406695e1186582f117d2f44e6bcb4a15cc7daa8fb140000e907c160280421c09a55c1ccd1414000119538a282c0002b6108700504bf2b6572a08a0000a6405dcc82a1685500096223904bf107581436bf00640f9f12615182042ec1443002c0628007400258dc04ae0e8004b0962fb9f7a8b3211683c081c0a0fa2280b504ad223299a211c21492f0db11e38c2a7331c8065feba68591b6020ba87c350599890ae398ee1544dc9c8f08e8c648298e0c2d04378310012c258b8d4191683586a0170571a05ccc86404f4c313e3c566dc67e4718b68e8852210d51a78542741617d2f44e41e5b67c534f1e8310746dcad90c97ebc0e096b5e80b00055a,
  0x96011e6045a3caa20d4bc21095d0150ee2f44dc7793c3a409ce05b639c66051b3e554ff416128a6409c004b07d0a1d48a558b41044208a9861b66fbc20555d0e90273804dcbc93c059b34af0d35e40c40010e376bc8af171670cd0c48fb6220b0004d3a34578872f1054000e91c0cacba7530d32bc09c004b0963648fe47500217e2d06d01402c078214398f8066117a6f5df10810420000780e3f88300f80009a1050626101c1911381e0012c2588270371682805181d7a1c7448052092701072b44180f4104402384e05703e1252b86572242402a190b643c0d80096283501b8d2120142c609bda8652c05bc3895c2783c514fa04d8931783da7881f0012c258853b44866f445a2ae01677ae141a2dc2504906e95c370625d2329750654b103c2c09b450b940700b2ce8950086801904c0f00096022e13c280448101582a7290402b01b04b8102204200a82d14e1501c0340786ac1c831cae3407d9931a89e,
  0xd5d56aba1041f63de1dc3c87a0b1786aa2180b0004b13801d9a35ec22247c862d7058002580270b60b036c5a4be11d0303c38c270d51a8506ed9528812404a1f283a9a6554862f02d6bb9bd1141b4de5bb0c504e00258009006881d4a81c0f1683c8810fb4f0420870740f26993c1da430add425e05acb4b512945198583c00140cce146078000e91c05d25ad6caee2180e8004b1b26e4e9d25f018ed4155e638c270d49a8059aa8af2f15ce438160009612c4e91ce8b40b22288188cf7ce02e921c4616a9552bd11dbc3791a0375bb2aa1d20b0004b0592210e05745d23b8bd0ef21ccf81600096003903dec752a062d0470f22043e82a5107004208acad5d3668ee2f44dc77b3e172cf4c318761c0a8004b0963992093e28b41f62283188c24ce309c04efc5d306d3cb81661e595938f71c884c202747717a1de4f0161c13804208a2de88e430adaf02d7318754f29f628e02827001914b5aee67c44416000,
  0x1f66366c92826aa8cd59a1540aa0f00310000c43e8310012c020e8b7d12743ec9ed5d27ea419c2083ecc6cd9250a794f9a1074001e7dbd46609c004b109c1341009e04e27c2d86648c0acfe01f01681d13de943803209ba576a1b449891502ea44187905dabaa41873183ec17afc5fa52c10000acefd1961e3388fcc178009621f41782ea36011ca2c94c40b0b490e0752cd7390d05c000e39c0075520c38f71f6cf57eafc14c0e8004b01de5e87733d30e6199403a001a10ae90d5e0bc8e902c0012c44f09f4918f00f86dbd2fc013800040f3ede8663e0f40058200012c71e2480da7f31a80b0400027440f03c07c4f09f41289c320214189840582727c0b02d8200daaf43cba947424c0f00096008114a1db2716af743901897e1d23c0d624c48ba95021e441eae7cb522b79041f63de1dc3c87b96b421c0218bc01000017ba301606d0b530d66a3f1080b0004b0b268745ec5a980a221c8848748fc3c887,
  0x7c504b1e85959611c0f8009602130845a13a5e8be93cd6b01ce08590012c33945ac6e3bcbd17d2798e20198812e11c0040b7c60327dc1308ea91561250780010ed9301904c188009621082220749007c150009612c6132478b40ae1420e85271805c2a34e66c1385d442f1f0105c596164dc42b36fad4be93c3833c81380096295d29841330a981380096303de782004eeb04709c572b3c3b85c47ae912300b05683010000c6b30c073a940e238212b97441dc13800040eb01389c11c1751080c01a8e504a360161091bc0c124080004b14a695c2e04d10a830058270012c661e3575203805a09bd2214216054ba94c2e8200012c258b8e4410462d0500a817622a2988c07b4ec470408300700b41289ef48bd04e1084f09f0628182da464bfa2c36d3a018ed5d28931220a9d4a810f220f57548ade3ecc618705e078004b0962dae2d3f222e795440931228764e2555220755a887074f7418eaea90672ba104,
  0x1228f940879106eb8176aea903ecc618705ebf17e94b03c00258a580da97e0982101a824068009612c413e8c8b58f22282d09613a23247490a234e84108927042447710031dbba582603849a2703a8f8320870f2b1c1d01d0001703625a07c106600270012c2588200a215914c0f79e1a8358277582704703101603d048427481dd5cab4054204100007a2ed03605c05a12d250310012c43ac7f8591d9e820f46f09a2d80c0388852285d0c895d2984d0821102e2859dae93090860ef04d5d87f05400258e64c6a03805a090848182402d42e9182e0270012c11041171c17428054b7a8a607bcf04016c3351f59c1d34588e50208000027040270472cf0400025886d0b98d52300e0160b504a0608409c0057cc7802c273ae0400025801e0a21591486b0d40830081f7586bc4980b01ee910620708607c004b1d1930c4f2be7521dc3da3a7442381502748e0ac0fa0e40e02ce303134e6ab0283c4a61071cbf0,
  0x7488ed0488e13810923e0eb569631b05c7e0f90448040012c25889e03adae61abe8b40100f00e016824230429808182682d510fc810a461081dc3d85c47fa496388e13b8431e93b2fa3b49e54aac901eb017600800258e0b0ee1ed1d08e03c09d42c14740210063b778d848230640b8f992985d03c000fe04d01f3010484604e00258a4848c1370785c019849db81e0012c258a478b40b52c05c00894c2eb87018f4c0f00e0167f12d82113823ae189350b8dc7797a2fa4f2db6aa370570863493833c8f89b334ee080200050e8f8420210012c1ebe0b8b4270475c3126f8f1b8ef2f45f49e5b6d546e0ae3493833c8f89b334ee09c095d3c47bd5481e0012c63a804440949109b1056031012000160100009f13c0f81ebf003a002584b1441045c745a0ba2782805488a8a62301d0b61992325ad160b41f00dd3b11c0f25f8267f00600b4380340006d936e593126e01603c1321c44e8240f00c085539d2893,
  0xc001d8a3845a0dc4188241af5c0b01f0012c03386c8ca01804de88b48941180f75e8b51c3b101a0d75fe4a0260700300096284c0553e45a8e1d88831040581b8350e905164c1376a82c338454c00600c00096042294c5a2b0078004b12be4597181c0012c2588831041c80d83f0810780c00f02e0e61a0064f498d2a5ea82916a7c9682b15883e9cf0693813dbc12d51221ae82570f71ef4367620721b974c9d0e0099132ca3b49c17b2f9512810180006e8de2ef0380003c8777d206c006515e4448de64e02600258bb99ca038004b142805008237c4684c50daca54160068000ca188b50040012c258c2c8ec00e2d01303806c1402604768802029362089104e84a7038296330af1227010701a0391490f21200c004b10b016d2c25709c10424b904c2718cb198336a580700096303c8480521e1702da58cd21380700b2a2334068009612c42f80593607c1060101a1442b2290d41ac023ac39024c0580f,
  0xc41b80f2c90e916b25ce01151162444648d11e1a81886c13c104375a00443602141a9141b84ac56a2c0783b44a0883f827a01938b24383824549d13d2f808e9a1d0288d60140c73546a1bc81100100b189ef050002581bb37a1a82a823a52b65758b904e002581648702181b8148b43bc7697c27a4e9db53401e5107cba869e58c853536762969ee2dc6208c003ea7bc1dc1100010352c0b01f82813024037ca1518108009612c44087194000804a1482884e2d54b0220580f84c0900df1607fa8d925d4663a001a03be433770e08911327a5f29a6481f462da98110002080fe2341a9ec2502000152c0b04c76a07c004110302080f80a01f88d06a2506c0dc33e2403000258bb103e0d75f8670d882c09916ac6b8cde01f0012c632a130300180504c3f2060004b08b4090033940a2159278060012c2588530aa84002c0f75e15a5d41101a0103106e0ca0380f09c9c18a62401800c07c056237bc2644122c,
  0x769df1181502c85032e4a0dc848343d702e00258a46022054052143f219727b830dc1881d8450e8b2725bda03e2283b88247a05c004b111e42d0686e0ca0ddc189a076044004b0962024034e88140442885648e018004b0962045c2a478b406402817b1b12273a14bde896700530b6168849582b4419f6a6a42696040d1f0fa1241b80a9e0084101bb104bec1191c02c87a62a304f62283c8290ee904dd027a5e628c917e670c105a0110012c0bc4e304e318138000527ec1d9674c80ac154e318c0a400527a5f3575d1ba314290c2b36056002581781e0cdcc29846780a80004805005b0a00900aea271a3037c318138290014bf5d154050002580f08b44e89eb54314cad90101150cf01380046aed444823000335e6021000f396a0cd1041e44c27b040002584b10a57b62d005868ebe5d08146eec00a2140ca045ca04f031122701082b0569760110012c52364f3f352c07a0d44e12833a50030002584b1,
  0x2703b808a5f398aa00800192e7109c0ee01c3c8827e0224044e6a5e550038009603c0bc808636c84aa0080006087e31c0100000623d3ec8c4fa03b11201df81bb37a0227345f20a3cdfc93425aa60038009605e0784e32f21fc448480920d00c8120191699d2793ec4e89e8a20114f4aa14f20acacdf8202de0a8f61d87f2020003816fd0087382a000c8992182010002584b10a00d002807010b9f021772e73a41005bd74b980bce319001c001502a853dab8200012c0bc0f0664ce8510170012c2588520a815af6c5a00aebe5d011891380ac1085d8b845a8110012c00bc5a016044123948228101db9e4ee1f14503308a080370621a41d16481502c229176299f4ed40880015e4babe84c04000258c0a48c7e440811c9e0410a0650dc189c18740769ddcf28a08a07c413cc78a1dc088009612c40bc5a734ee41209c8228111683b0149df118170012c25888146eec22d017066091ca4114168104100f,
  0x6e80440012d26cab1559f100e002584b1139168122468142060a04f49019431508b70b25e088403e7e01b84a76c03dd422508619df50060012c2588060220220780542001c2985149e014004b00a0155278080012c258a1017116829dfa048fb5100579cf1222e3e10fb3f42f4e09c22050a15a212418ac3ee09e01c0a80a01055c15ce30860ed3bc5d05b1781bc5f4d4181ca82a03408513ce21041e41752f1e4550a4b596b6404bfb5a7ee4d06fa9b00e000d019a52e0b8004b14b0e842c09c0f53901680040a7dc1501a0900dc10a274d497041060340655f82ae5347c8158002444c898a9d054000fb03b4eee6c450894722083cbf05a8180040009612c64b2138b41603025872a1200d20806e7d81da778bb25e2f49800f264058211041e5f80897360200949a032a6d4a9dc00e00099934964064004b01e05e6719788b42d99d13a27a2898e8b31685267ac03018dbc6b0e77f0048000d71d83ad4e00c,
  0x6a9ed4703bc9419f21acdaaf0d947ba786e1e61c17c27b981948fd004002580540ac0dc255eb8fe7e54700200203c21a2574e19eab8010012c50a10b020044004b19742700341113c046050130c485163e640200520a20dc540cc0ea0b01ee841c037494018004b10261950a664b7004c004b158404c0780a4178a8195b47bc1f00980045c042dc014c541f01c3de0260025888182804432863428894085b802803d09a0d2160e03003325c9281b0110012c40883341603c098624280400a2130701809702208a044004e55925a9e0db81080541bebf41a0597d0679b092c0981c026001db41506d36106bd702c054004b148c04431214216040088009612c6dc2c97831690a0849033fe414830221201b84cd7e82d0681f02c11609a540ce1b009916ac6b8cde0110012c258c0a3f31680780a88a89505a0d88d4003384388ef5df55280803bcbe0ed00ef6a6e643a9f214b21156b0cea4314e214d7c92121,
  0x51f02e5d0140012c272d158b426c49bc519705021e4a0ceb36abc812b32083ce4301320e424851de4e89ec866d33ac00a8f002000ec9f13baa5404800004024010009612c48445a2b0b85760b50260025810b8b4093142514940d8050000ce1810f22501e018004b101c0784d8939c11200300282227805013be41f159a7a1089940100096305019a0b01e04c0a214034103250677ae05906815026001d9a7a02c1e5d50150340001c01351c18822a4ea7204c004b14268500206506c0df57b960f61b13cd5702a0001c38851c0ec0980096232d23011828188328130147e42628e7660ec0b388014002584b10c5202f400e41b029c201e8b40de701f989003d12a0b0ce10d66d577d52051f8409041e641bda59121294e4e38a6f1748130012c258c5a04891a0501186a1943150800420041a4259403e1b1f986e0d42627851c0ef25067c870e0be13dcc0ca47e8020012c20a45a09e0050680a02007ea5838,
  0x8705f09c0ed27536a8512d020ed88a12c6f0dd88c9a434d4186a0c96b1014c60e380804000645a52464652eb02a002581c03861dc488940e659021ce08b4042f6290890094130e51c2380d2a9c6e66b49196f7040400029d3b475dba37936a3219d0100000cada0330d8fa16987d0f29e8078009612c40745a1260520a04508682c07804184939ee92e02018c338790f78a01c3b859b55d1d4ff975410bd8ef2f84e07693a9b53729ed4f80aac0d20040012c2588620ca01240212497169c43b816419c0b2cdaae83509c819fe5668003702b2083ce4322920d1d4842c93ace097c2703b49d3589b5370c650a8084b002000963a3041865770050004b1196918088620cae200a00b3f20dc1a84c41a92c0b06782602c0000e8282c8218164167e0078373f2050004b096316812246023028310657060ec0080b3f20dc1a84c41a92c3381478a27cd1413aae1e40b28f8172e800800126245e609f34504c3c816
]

private def stream5_2 : List Nat := [
  0x9612c407e4a41619e803c659a05a1b21141b0dc1b8364f21e40aa3a870228be0edd5e0680b0009636d01980f0d8fa2f321302c03c004b096224c48bb9be403d302cc8b482c33d009030da41437906040f2be80981f53c07903939147c3890a0d87797c2703b49d4869b40681250ad5e638c614e03cca1af8fe246da8080009601d8ac8454d81e40e4e48707007797c2703b49d4da02083547d3e02c22a09bb609804000037a140400d3b611470c1218e31807ca701e1ca6b5b0c063b40400032a64c3f81200031c632aa14e03cd8a9812303e0006c8e4afe07800596c8b4a4de0ca5d4070004382c8700890880ec2101b1144d84e09d4daa144b1bb1a434cde464b5880a6306c0e36cc068004b01221d93641302a70089164
]

private def stream5 : List Nat :=
  List.flatten [stream5_0, stream5_1, stream5_2]

private def exports5 : List (Nat × (Nat × Nat)) := [
  (202, 0x200060000, 0x4800000000000000),
  (612, 0x42000004020000, 0x100000020040000),
  (761, 0x2040600004026000, 0x900000000040000),
  (361, 0x83808080000, 0x1000000),
  (874, 0x100200000000, 0x4800000000000000),
  (55, 0x2008210, 0x21000000),
  (702, 0xc002a00000000, 0x100000000000000),
  (603, 0xa0000000000000000004a40000, 0x404000000000000),
  (474, 0xc400000, 0x4000000000c44000000000000),
  (301, 0x100230420000, 0x20000000000),
  (337, 0x800000000008820, 0x700000000000000),
  (432, 0x2000000, 0x80008000000),
  (469, 0x2001a0000, 0x140000000000),
  (455, 0x800000000008c20, 0x300000000000000),
  (483, 0x80000008820, 0x400200000000),
  (302, 0x808000000000928, 0x2000000000000),
  (510, 0x800000028017c200000000, 0x502000000c61200),
  (613, 0xd201170273000000, 0x40000000000000000000400000000000000000000d024000000e1281),
  (492, 0x85008000000000000000000, 0x200000000000700000),
  (664, 0x430207004108, 0x200000),
  (684, 0x280020242800000, 0x800000000000000),
  (298, 0x200a000a0000, 0x400000),
  (706, 0x1040000001009150, 0x500000000280000),
  (188, 0x80000008820, 0x404000000000),
  (336, 0x200420042040000, 0x800000000000000),
  (258, 0x8108818, 0x400000),
  (435, 0x600000000120200000000, 0x1200),
  (652, 0x200000000424242000000, 0x8000000000140000800000),
  (484, 0x6000000060000000, 0x804000000000),
  (399, 0x200420242000000, 0x800000000000000),
  (420, 0x20206000000, 0x100001200000),
  (191, 0x10020000302004e200000000, 0x8400010c0030100000009b),
  (688, 0x1f031000000000000, 0xa01000000000),
  (240, 0x2002300a00000000, 0x400000000000000),
  (324, 0x8a0002020a008968, 0x100000000000000),
  (477, 0x4001400100000011000000000000, 0x10000000000000000000080000000000000110000001000100000),
  (94, 0x8000908, 0x4000000),
  (125, 0x304c384020000000000, 0xc00000000000),
  (221, 0x96c200000000, 0x8446010000821200),
  (296, 0x2008200000005200000000, 0x440008c06000000540000),
  (332, 0x400000000920200000000, 0x8002000000001200),
  (206, 0x400000000100200000000, 0x22000000000000000220000),
  (168, 0x200000100120211000100, 0x40000000404000000000200),
  (408, 0x40000010036a217000100, 0x404000000a22200),
  (171, 0x200000100360211000100, 0x404000000002200),
  (440, 0x600000000360200000000, 0x1400000000002200),
  (119, 0x200020200008820, 0x4400000000000000),
  (534, 0x4200860041088600, 0x400000000000000),
  (549, 0x204020209008920, 0x2800800000000),
  (596, 0x4100000049800900, 0x2000000000000),
  (430, 0x800000009008d20, 0x200000000000000),
  (637, 0x8030800000008030, 0x10000000000),
  (639, 0x300008008810, 0xa000000008a0000),
  (659, 0x714a000000000000, 0x10000214000085003),
  (411, 0x20017001000000000000, 0x5000),
  (464, 0x41004188000000000000, 0x880000),
  (406, 0x81b00500a000000000, 0x4000000000000000000000000000008000000000000000000000020000000a00180800e80201),
  (320, 0x1b031000000000000, 0x1020a0000000),
  (139, 0x10800020900, 0x201000005),
  (140, 0x11020c008c20, 0x4200000000000000),
  (187, 0x828, 0x1200000000000000),
  (203, 0x5140110004524180, 0x800000000000000),
  (244, 0x400000000000000000006020000, 0x800000000000a02000000000000),
  (243, 0x7100110024024180, 0x810000000000000),
  (115, 0x4000401800000000, 0x1400000000000000),
  (282, 0x9000900000000000, 0x880000),
  (185, 0x43020f000d00, 0x248002),
  (166, 0x209000900004a0, 0x308000000000000),
  (219, 0x90020c000c00, 0x4000000000000000),
  (148, 0x200430242008d60, 0x100000000000001),
  (96, 0x20000200a0000000000000000, 0x40000000002048000000000000),
  (110, 0x430081200a0000000000000000, 0x400000088000000540000),
  (172, 0x10009000d1004100, 0x400000000000000),
  (190, 0x90000000000104200000000, 0x800000000000000020000000208090000081240),
  (189, 0x480000004e0, 0x400000000000),
  (192, 0x200000000364200000000, 0x1400000000443200),
  (149, 0x2038200800000018, 0x10000000000),
  (143, 0x3100000011402028, 0xa00000000000000),
  (111, 0x10000b831c69a90006c08, 0x700290000be0200),
  (150, 0x80000000c200000000000000000, 0x100000000000500012000000000),
  (170, 0x80100000001b871000000000000, 0x508196800008040),
  (47, 0x100040205800580, 0x800080000000000),
  (156, 0x1f0d1000000000000, 0x5000),
  (43, 0x1000000000ca1a00000000, 0xa08000040028002),
  (46, 0x1000100b10000421200000000, 0x2b0000000000000),
  (28, 0x300000000000, 0xa00000000900000),
  (2, 0x1000000000900, 0x100000000010000000000000000000100000000000000000000000000000000000007),
  (12, 0x210110000004304, 0xc00000000000028),
  (13, 0x100490000004904, 0x0),
  (26, 0xa000a00000, 0x902000000000000),
  (33, 0x2000202220220000, 0x100000000000000),
  (23, 0xc0a16060e04, 0x20009000008),
  (32, 0x800090000008d48, 0x0),
  (34, 0x6000000030007008, 0x400000000000000),
  (39, 0x1f0b1000000000000, 0xc0000000),
  (40, 0x2b020000f2b1042034085058, 0x8400000004505a898022a3),
  (38, 0x294200004290000000000000, 0x8000010000404a09002281),
  (22, 0x60600000000000000000000, 0x10000000200000201),
  (31, 0x418000000000000000000000, 0x800000000000c1800000),
  (11, 0x24020000, 0x8100000000000000000000000000),
  (17, 0xb0200004108000026060000, 0x100010806000a49200201),
  (24, 0x2000000000000000010000000, 0x200000000000000000080803200),
  (41, 0x30020000, 0x80000000000000000000003082),
  (44, 0x104b0082148910, 0x406000200000000),
  (7, 0x20006020000, 0x10000000000),
  (4, 0x201000006020d04, 0x10000000000000000000000000000000000000000000000000001000003),
  (6, 0x8a100000, 0x2000000000000a0000000000a010),
  (16, 0x110a06060d04, 0x9),
  (5, 0x890000000910, 0x228000000008),
  (9, 0xb80a06020d80, 0x1800009),
  (18, 0x90800000000, 0x100000000000001000009),
  (1, 0x1490806020f04, 0x4000000000000000000000000000004000000000000000000000000020006000100002b),
  (8, 0x2060000, 0x800000000000a06000000000000),
  (0, 0x100000001490a06020f24, 0x4000000000000000000000000000000000000000000000000000000020006000900000b),
  (10, 0x2000490a0e160f24, 0xa0006000120000b),
  (19, 0x20000200000024, 0x4800020000000000),
  (3, 0x3001490a0e124f24, 0xa0006000124000b),
  (20, 0x800000000693a00000000, 0x802000000002010),
  (27, 0x800000000493a00000000, 0x826000000000000),
  (15, 0x1000100003001493a0e128f04, 0x40000000000000000000000000000080000000000000000000000000a209600012c401b),
  (14, 0x6000411004120524, 0x804800000440010),
  (21, 0x1000100007061493a0e128f24, 0x80000000000000000000000000a049600010c001b)
]

private def stream6_0 : List Nat := [
  0xe28574101105684d05e84d061a40b03e4061940044688fa1a06e88406f941f0a1141a274580b7ed8910a81141684c34dd5ae6af6336844122247322e47a6c44108f58b9a832b4c3123f4a3ba79065fc3280021a4598742a00111f11b6fb2e0ec1e68c4998a25d92126e4e1ae97f2dcb64bf8000c41b834a584be9701d06900111a3357357aac91723d81a8265787f1059a8c48fe3143f4a394990920e7850a9bea99ed11f2426c5759b100111a23897578add62c0d8541a432c66ae7a12eaa40698399b78e600111a15a4a09ad50c498a1fad31a600088c0ec1e4636a8624c50fd6990ac006532babd97a10d6a8002234471fc1e83085601d5660680128e5250ac839766acd4aa63624f8d99336a8668aeb4c1ced448691661cd3000446d1b88c90c0d39047cb8c2b0790b21698931451c7ec839764ddad9b1366d7868b3e7b46687334c1cc002234470cf8ac322246df035fb68ed14e634868fa27744353f6,
  0x2fe0e0081fe0e000223447d0af9606c8914228200c0480500c3480a0228590a8710c98f6f1a030139c10f378031851f386e0d200223a134161a438071c49a12e32160c404005a4c44c100335c4c460f03480088d11c34a1581b8907324c0c577aeac66d095cc44a090205fc0b20336262426b5414e3f8a4ac5854c40ae9f63ba7bf2ca8c3561a4004bb356a989993e6a0d44781f6000f31e504736200223097b121fe06a2e47a710e18829235107f18a1fa51ca4cf0cb2a99ee13327c29da848421a45a6f91f242cec5380088d9c1da3784170344bd890fe11d1723d2de9452708209a5ba5bae11fc51ca49219e1965534bb27a4ddae9890018950024a0785fc0004107c10128a030c405804a1e1cc00223864426f8f1ea4cbc680c2000943d9c1bc0169460e104810c1c8581e06e4941a40044688e1502b058437034023f5853a1600c89805012018656f40ad23e73ba60ecfb20b0141940044688e19606870,
  0x3463d076a8c1e80004b089cf80711b65382538f3e912206f448900094625e48e760a29b0a494c7b0624002c075928cbf80088e17532a130960284c8a01cc9d11107d0c0b1cbf89e02ee95f085c07c89a4d81e1cc000fbb94078060f83e107c5fc00009034071ca3e83ee0602523471622473000ce8eb00d62c1320005089d7581c00044688e011bbb6b81a154158690a61c00501142c8543886c0c98f501809132de10f6140d200223b9a75b66c4c80088e8510586c0da854538704121c4082160e00007324c0e080cc48991401c00044688e6244c8a75650344007dbbc824d88890201390b17f49cd507f18a28e524c5a7b58b0a98815d3ec774f7e595186ac4c80012f6251ea2e38870e783dccb29ec00446020eb5da40d12f6243fa2f47a20a590fe31451ca498b9e147b2ca4e00029dc8a098b20413de29cac2255e1890018d01b83b4a229c0044713227450ab772220c434a25798d047d0c1320000b4f9,
  0xb60b9932a135db2502583c0141a443e750304ae33a204689d04787d5919dc3da4239d9e27199631c67d8f2f7174264003b17582783480088d11f40865d0103434a100aadddf224f8b214e0255f81e1c2449670564608c9647c1238430be0b28880481a03889d0a85d4ca84c2580acea2640c0a04689d04487dd0e9084bc91926524a63d80ca002238e642a0732ba2217c0280b8991e89942d2200c4f31e505117c0022304b1e903631a7407c1f743e7f7c20f03138058e22447c91312fa29f149298f607a0003e07cc1e0f400111d0985a4ac3d1011b107c188bfa5d0a21293a2070fba1c0f18975a2f84b08946c2f8004460c41642a53c4ce524a61879179f2153107b02f8cce791f03b4778f06caa34bd1325c6f7c638be0004489e0f83c8a2da89321f0001461a4550a4cf01120011182583c7949b13a1f00c50401f17f8229774387d094625d69127749029b94929922e153d86219ecaf3dd19ace8c9352,
  0x3ee09c503e084f025714930e51e504f019e71e4d45692c3d000447b419710abcb3f11602703e93a982ba8591cc0022344778af8e06c592322f87341b7f80287a099734279ce85e4cabb55b3fd800ff9ff89900111a2388681a2642d05d8388540c81c04d69910234c5a84ad806211eed1f404e79407a6b0510956d2d02263fd0764cc1e93107c4c80088d11d32aed81aff6003ff7fcb202d859c5a0240e5b009c0f0bf2da17a5884ca6007c7e13e01808f9d44c80088e3d02d05d0d221e2d39a13e3d00044688e99576c0d7fb001ffbfe56c21843ac80d216c7a00088d11d09c0d0b41750adc104c0640e5b04696982708f573630733ca7ce3e07a01e4c3682508593e40e8b1c552c47fa2bc5b1cc0001f8477083e00044609614606a7c0560f8f90f40011184388481af95d8bac4720ac736110f69c01f1f23e00f07300021c4108aaf56404447300088c400c30ff6402f8004470120680e22642a1726985d,
  0x81a0ac14264d000e31c2266f00f80da058b00f06000088d11c0c01981a8542ea657fa15034a161404645f2ed80048dffbfe180959be02b0a80022384e0785f9ca3815c823c305b44247f4048c000111a2385c0b68982a36b2322f80d47280195dffbfe9c6b1c4b89e8f98451b0b816a2257a05400111a23854b5c89a0682b2c4991f2ad706e0e2b9d6e14048dca01ba125f41da5d9c47e83008f1132a8600dc3a2b0c4be3e200618c3947638c864915932268273b262f01500044688e84e0685a0ba856e081904c8d24808f112ae47a1190382f88913ca304c8b1113223161f2ad964058cc685967d279c20d21b60e137e58951196c005900116c1f4574c0eb42c85900111cf92561f00f82749d7c24f00044681a0ae471f21f00fa4ebe12640022365c1cd0342582b0987c24e83e7c24480044688edad0b40d0565887320c0709907a0664c00f87c36e797274270f400111a2385d7cb329d6ad981a1884be22,
  0x2784c91a3c81123701b8384e6e343e8d2000164443e574612c2649d0b2002239124682242c88c4ac91026ca30b2002234476d685a0682b79119c440db0d2349060381b825844a3803f1701f0425021a4002844e21f46e0001a5680690001b69111b88c1b60025187f06d8862e08a03e8e06d800cb9134fc04d07c9d32d2810f6348002341121647320c070a113887d0d2000462449461ff1085900111a23c590b3035fe00a0a8e69f009713c0ad17b9d7ca16c2e05a14089932a320340646005400111a2388681a150694904408588c8be0d299576bfd800ffdff4e31b68541301c4698b447be8ce0fa44be760a8002238604240240e01a46822447a42a30fa44b99fcecfa06d80088e174315960d28541301c46884b1688f1139c1da3e87d225e4b84a91b1f13926f1693d83480088d2402d85c0bc89a06a65180ff48c8be03407976c007feffa464e312e27a3e61146c2e05a8895e83480044688f0e400b6b,
  0x46cbb444c00588ffdff04c00111a23b6b6f1034158384c81300044688e84e0685e0ba8540c826028e69f00970572962887f9460731083609c8004d0db028002230692322fa0681ccae164260e6110f95d602b12f23a5181447e050004461e90347302b91c9ce5187e4883980044688e3d0893c881a5896d13206e0d86e1fe1120791c0f400196a4f8975024c8004473e49581f04e6def243111200111a0682b91c7c9e4a730c48800a65a0fa25dc6c7c332bd97895a1cc0000a3ac2084544bb2046a44444d18028002234471cd034440857cab181584c096959e481493b3f4af0d2226444bf33e098002230e681a0ac7a03ccb8df06d8e60011607a00088e1a52b03c09a7c1e483e0c47e46917e30b9e80a65a94625d7bc7c226444ccb3e1cc002234470296baccd987caeb206c3905728c4b8036d6bdd79ba6226444c632002800223ae45b47046900088c16434c0d1a4221f2c5d7460ac0f06291cf9c2c800,
  0x5c24848fdd896e3f4c598a28e3f93d8a6906f725d9ab09c0008e96f6ec130002cd5a8484258004949441d82e00111a23c0d0500b81686500b667402100aa93c29c0481f226451642344604c8700a8051fe00a0981642da1642a1388c8be03805c1327379395f16a124419c20806212f28e08c724cb9711fab98245f8954a11101f56d02b0971f0348893848d975e7d2219f8caa8968077c0a0005891ee7e90f0d20022305a81a995fe84c098002234470bb03532bfd09816d0b04d0784645f2735db000bf3ff0b2ff910060424b040e01a0f62604b2420b20022381803248dc0ae411a1802ca120121640044688edf12b40d05616c0017e09a0f1723943fa180258474c0164004460b61711304c1800688c8be03cbb6003ff7fcb104489646c1300044688e0600c84c03795c2cb6b2322f976c007feff96208912c8d82600088d03415a647900dc1c2737281f44003b5889e84485900111b3804c12e0688c8be,
  0x9c84ed5e150220242a2030621380062b4b40daf34a32381942a00088ee6e56d9b722ebd640870121f501831c569cc1b04e00111a23c207c7036d589709d0042a40242a0450a20b0da0ceea8590ff626115c306e0d8b71628460590457709700e122030201f6ef4252d0130de9be45e8f47e98b31451d70d0a66a4848fc68bb0cf058992906e9e5d9380980002c88d7941001da5a0700c504a03ade0582c800772af41dd7d794164004470c81b2bda140258540885423a472bc854000152e1836c289742a00088e165c92810300c500a6607e1530707f556ab0355e5c745b0e62d70a800223c5913c8342c8544badbb0a05900111c2701142a02b0a8640d978d264a30ca4748e57909c002238540b224d39b91100af4355e52d873164ad7240194005e15748cacd85900111ef216cbb8b242a00088d11d09a0b81a1b03682e14e856ea84d06d78d0407fb1370ebb96e02c282ef07d0968b91e8890986fa2c9c3,
  0x3c2a5d489a714e00017be8b56219d8099000138390686e2f9404887c40e43390690000bed5be776ef300c07c110f01c385f0128782700088eeba2a4ad01217db482f000941268480560022344781a0a41582f6d523c1480088d11c388550af035b53e28020ac154026e814c2c04c0589681c2090201390a8114261b42a09d12f7543fd892c45be0186906951418b891002800b50d03a806e187043c5b336d8a6aa47c94ae10980009993d272a64380004945b81b04b5c2926c41bd24247edf8800fa6f8505de0c8baedc8890b26ad1ec593921965be164021a40044631462c7ed017b81940011b02d4363420127a3c026aa20b200223447736f8e06d9b802ebe0101b4060c42324a4c60d825a499484608e8548066f43f87b5c08fc9091f0c81f42ca4519d1651d9376b6d78d985400162c99a96514774320000b36fec5b5c27c164001a96b4d709f059000ed95ee3f1169142a00009780cb704b00111c36064,
  0x708afc0b089754300004471062744fbae57e2642f91e2376b16b0be0016f9280a700111c3785c0bc0ad0a0430a0028088b109d2912585f14f87ab5018760ecb02df509c001c838ec402c4004a4ce429c0004809c29c4408772c9e80c384104eba6788909c0022338e7cb0345388610aeb9d4ac455f6ac4bdec0fcec339278a900602fc3b82a8f058dcc8790588c43d82f0621f41987ef4cee1e851429c000a7402e1041083120ac5d83ae4f57c9e007fbe02242fdef5882c6e65188f93f2a41bc220431878ac1777f853800c1070567ace2f62c400446030f9c41884b5627d3b3ae11c266fcab02306f48d91cbd21eefd90520d7f0c58fe31183d969a118acf453800c10714e1ad3132002234470ba8520680a0230050b1f58041bc2e04605610c280690912910424b0beda70f00909b5aace818760266e4086c0a1ca7fb90c3f1ea90166304758c0c036ba2c4538e7354d80348002663a1470b1000a2d4e0e5,
  0x55ce39d107b0fe05ab8b6c0d20022382f4a49502e86fb7694c05505080804280186f4f92cd872b90ed04382f00111c3006805e87ad58163ea141bd59bb700280c2167681bc1780088d11d23c0d8281a52404609c80db48430a017c6da16016028080b1428820670e5090fa13d3960cc89c36bb70fe1edc3c66b8a8f446889b9f732db893b245287e98829662e80e107b87242700013a2504fabf1ca0003785c0bc92d1484801436dc708810e9e5f38187c2209d74cf11236c000beb8eeddf387b030e1d3c3e1104eba678891b60004189f13a21d1faae0f62f8004470121390b00a020850fa20819c100240a70a0e41f40be0c41b6e73e59fc89db78870cc9e9cb0db75c234448974821f44660c8f93f304917202bcc2700088d6dc4989e11ced606abf0f61f62f5cfb7b3797314a29646e80bd2640770bd9c88a436c000be4f59c9db85f0fe3005f00010c2144424319c001f4066180ea5d708918000047082,
  0x224988b091c2d448e019322780022308911e3d2d496a0220052140d84c5848e1881fd00613c028064c89a14068a4408630d2780031335c3604c800134368a614d1ae24600223097b9827ad49881fc62c52610772122e5a0832847d8333a21829000608c3e70c8900088c3f4448f4b6f7300511c004e8597d7481a8148f9c9bd25288db3a224429ec3359062905200088d6cedd9f412f7304f040ae2ee2e78f4b6e5a5fa1881fc62d97d74392449ec1b43deda0900003726b8f6aa16d06d089000c11792f38c71e8000dc9ae6b23c00044795a199570b102c3990b2bf0142783f2441cc0022306f84103473422802e3a11c028cd716125bc030f9dd95f909023afabb82310948e11b2d4106018fe31698afc1b035c4e5ae2a43683980009e0f7516fdc66b8a414830185e2f9dd90fe11cee1831571cc00223b6c4af4140b06fb767d05885eb677544b87fbe4a09e566dad436c003ae7442085880088f6ac43883,
  0x8052dc8c16a23c5a4a518829651a019595c6494bab3e2b4660cd24461c1f57f8b7154ca87d9b536ef78550002bcd70f00fb1f8a547d800a3cda0f795e0016dca63da2b4000e41d8292564001ef952530002e15b8498a4800bc979c9306900111c0482f0d25250b2574a8028080500be7d2df0ce7c8100413bd13c911c746605e0022305c0bc1be06dbb80204a82811804141f259b6f4208735c80be21c9e5c0140061593e143cfcb36bf34c4120a491c230fd0b540326462c7f1882685014c9ae51ed3cf09490018223d1c32f6b40a480088c8e9573af81a061f937b764fcc2408ebea9888dbf437d53cc594a1fc6209e3073426519bb2d19b7c49e00037a1ec3fdf4bf4cbc3e90520c332f8b1166e6849e000c0a984890e600111d2905f0d236c2837ab36f90410e6278858051f4b7c102d9bbd13c1a4004460df75606c227e500611bf38050909000a0237203e8a0b9f702de0187c287b368661484f1dc848,
  0xfb8327ebfb33064ea6acf598760912e505e00223089cd69044607dc19461fd9087f4fe5772f05de2d47d800562ee43e8894821dc004461049b15d4011139ac47c0224a5d4ba0fb0949103e8772f6590b2b88806498ad1ad364a65ae9350940022344710c9b627401230478b54028073056d077a30421782ee5de2d43b80088c5ece7c0d802596014032b46b4d935753278cb20006b6d68da95a0011184b84a4d4e22621262b43f4c40fe296720ea97bae8578b53301765719d84a000c858f1952bc00223447020ed1368698024608f16a80500e609595b45692007d0ef460842f05dcbbc5a8fb0011187e88c0ee208c40fe4da528a5b3e9f06617e2ff3242dc7db3536a7acf18c17b2f71a68ef0ee0022309781b310a514b2b45680006f0bc2a9d75ab772ac444a434821f455000104218550fc8c76adc738797c1ec5500055d715c73870f63f000446b7134c345ab44ef9625a6c7ceae92c21e80222447869,
  0x3e59384701817cec89280088ce420687f0f6afc7e5b5024060828878ccec9f3dca11c3f8a5276bf455ee5b06328414004460d601400df97ca8fd3bc0dbf623a0090520ceca0109999046c8c11cbf85ae018f03103f9eb134246f4ef49050015c6e488702406102b967657ec8908e20b0953b0fe2aec187e00002c05cf90fc06602d028e700111a238757e094a06bf108811a00bf24107d6013f30200580ba1644288d111f40d61b019dc8b8a21c9f08e24a23de1bca08248a3d11823a5a4b41be7e909a0184a1fa528a5c2725249afd0aa2123ecda1df3c0d85a40e71540013cabb0f64f80044611cf0de540dc4e48820c018f43ee0111823a5a4b440315412894925000604bc84a244000db9b453ea54770fb000d71ad13e15400173adf3921280044688e0d018c0d05eda4f9a030be02c0800aa00140672084287d4240aa4af6e2820680ba89df2a1e75e28050bf70941ddfc0fb4f0ae84b896a58fe5223fa,
  0x7c21a0f90180237005200088ce41f409e12e1a0335f2564fc9f98a4b6a04808d76764061f0a3c0861f6e7b7a407728c59881fc3d13d112b9646cb5994342cdc52000ae82247a5b729973308046754470e4de96d048c7a00088f5c633134b9ee250b1200879b5bd1f4022ec80c0a41480004f3854b0058903b20304800001001489cfa120cdaef49a0003ea044fa03324a02c049f324a001c83e813c25c342828c636c242054100409280088f44d2904408c820fa810022859149f40677205028512eaec7d8094441b1e1e6d0d69647d8007d01ad5693478773cb45b85ccb78e48fb00111a23bae16303656886104aba114238482aa6986624a110232083ea0400be4c4287d019dc810f7247da7a4ec1045500088c2383c08f2685a136bc37944748c4252d26fa008413103fa0125880662cb20fb36878313cb92963c1ee0c41a2cbc7d8006b8d5cd81640017fefe93400111c73b6c20a02c04a0340a10c19bb8,
  0x1d896d2c8410ee000340667879b44b56f47a0587600071ce4c3f8db00111a238db81b7ac218680cc960900800fb73c3b8333e8a1c090110317303ddf042cf8492bf42d64708c42631652cc40fe2943f70842723ece88630b328c2044d7429933da39231d8f5ded99a0ee0007c9bb1d8d4076000bcb80ce09250001dc090184021dc0044688e1dc2840d03e0a90b1f3036e403f87b26849701de53821dc0044637afd20698b2966207f32f23ece88510c6164d000446b98141345ca31052cc5e1023ece88510c6164940044688f6baf5d684a4e387dc0d850010330730f60cd0727747c7d21008903108921be18477b212425bcb820e09200007d4089f40663ec400770207cc04be81b61a06d8000ee82024077000e383f87b5043ec00447a269496104408c1ec4c2851e8000410861f6290220464107d4080113e80cee40a01e896dde04114800034066cdaf0ddc0891e8000928a401602501a05c9e10ef5833,
  0xfa7d114b900ba1783f87b42c952dd23d0203013d0c0000060052011ce002234470ab0a0029f50227d1148330ba1792b8aa000118738aa1f2048198401d89d9f088911eef43585eb76ee80c0487ce0480044688f938fa07f0f773009011be48583585e4a61a1d90187c28f021c66b9ede9315ca316120c40fe65f6c93d5e90240007c8330809d84488f55aef4358f900111cfa1f10248583585e55a94c4b068be4ac87c800778fa02180940639c004461632b55740d1cf088554238483e419e4e3e81fc0c2bf7ce1ac2f048ce298a698437649d8470aa0001f476390b8a1fc3d81857ee587e06b0bc1203407277c970208f900002c04a051d8002100fb7cae38520330e41ecfa277030239d90aa00111843dab81af95c70b195aab83f8e50f61ac394220bd08d14c240240440c5c847e7d6fc83303611882e1e148002230aab57034523e4760ac6113f21e908df9c240ee110232083ea07c089f406636c3e8a0,
  0x661792a077000141f288e0e4ac83d8fb780136dae1eaec1782680088f6b92927a4ec12020208c3c0402f2160a000223887b596b9f2b8e0e427c4c84f7269500800ab5e13c004472d60cd29d1c0bc13c004473ea2a808a523e88a4220330c2820085c810e0f71f84300111a1084427d004474027941049156a8f4058b41182d28891184a8076fc94b576b43cc99a975363b41e80075d6ad58ac21e81f03d8aa721938230ec0660b4000771541181688210c29009012001119d73e4b5610dd82b17e4301f98333e8060050117c287db785c0bc3e47e64e0e41eef802d47c9dc44dec7e9820e0acf59c6006c2d405a002235cc0f573c3e84f07a10c2801f03c01560ccf81b661149051120b4010011cefd13d1881fc62ca584dc203f08fb3a218c2d8419405a003041c2382b3882800c9cfa1e207f0f60243ea3f1f80004288819c1f02185047d7bc04bf46e01cb041c159eb38c01295a83e4004471f639c76080,
  0x82f28420875603ec2780088d11d08a6581aff1fe84e00111c2fb6941e0c5f4384720135f2a3c0e4028fa211cb81782680010e10de552908207932a080bd5882680088d11c308720620c000a1144503532c3501409a0083308353f1b37c721009f392d232992d6c5f80741ceb1c9a503f4c3d2a649812a5c7f63a2a42180088d11c43085110f15433c871d6ac4b83aaa0ac5e4ac24ac1143fbf21b617df980a3e81041da5da187d43586805afd0c5900614c3cac02f0014cce0ace59e5f0962d405a0022344782601002c3a6d70341604e7e20bc090630de85805810014820675be4296d4223e80da952e7068024002234470250342fc0105b00841086086119293690ee02405011720fa10b09e09e1342f05cb5a14302a5311d1e81984030059473c037ceec82461f3033fd041d639270c52099bf457ca53cf024000ea8971122907f57464829452000c378470d0a400064594bcf1523f59109900111cfa214,
  0x3727b4f404153c240001680740c452041402478780aa614c3cac0a400173e67bd8369404f09428902a8004474aa7d00523f8c173e313d82e06b99d3d42b0290005b3720028189f30a00022344773cf8444841784954fa03aac4028f98db06343eae07db9f1804bdcc0ff728c418b8c4f60b81ae674f50ac04f00111c415a646823c26be1748291b4a0f0622a82806b09e134004470e417508be54ca02843841c6ce590e81e154002238680cc14027a180ee954fa00a47821e3363f1320d0189f3148002236330bee404bdcf8c1732e546231062c801c992a264004460820ce06bca10821c3bdab742f0d56b8e37a5a43d8fba1f538c41002903fcc5dfaaa6550aa9a1668cf4e48c565e1dc005e7c067143b80088d11c2f04f4aae4020833a9ef289608410f686d58be9f6ac1e19280f73207dd0f5a3538b49881fe62efd5532aa4399c04f000e972e00a3e81400044688e1541a0313eadad2b0130bc17320a65,
  0x3213c0044742483c2f0c00000240d01c4115881d05e1b62803e8a4a26b092107b1540002f8900d0199d93aa1ce2581fa7f1480010e2190302400044688e7d41301c032135e2dab562f25f93f309eda5610310f6e40268000be0b43421914813c0004f0a02904b87f0cc0b51aa3f7ca224050903e8f842082d00111ae7dcc0fa3b40e40d1128d91a0c003c2a90421d05afd0c4148317188b833a2b65718402d000f0a67d620bc3b4004460ae07320dae78a8d91a5cc03c8210e82d7e8400c418b8c45c19d15b2b0c2c6000088c071dfcec7d17313fc0d0bc105623846de2251b01e4100b5fa100310520c5c622e0ce8adb0b610650550000a0e401a05000111df42b10680c52b1f31f61780507d756290004464308660686609e494483f41122588018829062f1723646f73c0f1bd65e820b833a2b6c2d8419409e002233c281b5881d02d802140b0bf437b0084807f806620c59461fe400521f370e028551f4,
  0x4c88dae00990339400780004c3b45563f9de1403406c11223c0c0f47caab5f38ec0681252ea080100200000850f688074f69324345a2f8010002230fd2006207fc0d1f25209b1433c00380793168855854aff01c00153e2635c03c0034b68238c98a9001c002230970c019c3404206d5ec0700f0160980423281b9547686c1fa400c40ff2908607c9ee26d3c0a19e03caa4852b4f6a039055b445fa558040009347bd543471c83e40004707eef07a00088e1742f2171da0002801873eec9f388f0d01b1f2dcf1480c41fbbc1540022307d0c081606834074a1d3207bb9985c7e9003103fca404f14acbeba1c98f52548e1ef3bb4059f13620cd18520009073c24d04f00111a23bc5b56f2558bf2154fcc606570be13c2f05d42e0980c82d05a000278260a0061cfbb21121a0363e50faa101d0ec0620fd2e84f000860363b203c8231c03a07e3b02800009e240343b20a00784b87f4108fc1d07d14813c0004f,
  0x1c000412ba11e2240402d05e4007fa831f225cf2b8801c292e78080001f6d102d01c0bc004fd9ec55886aef05a000a75989330e47e80800111c1784d0767d13280a05a20804009034071040ed075721b68870ce2a80309055ceec3e83fc676f024cd30e49800300088c17c3081a00c00e075b081aecb1fc660290040c0e7b558cd044024683e2f455e4c2109301772f91e8d49b7368d84b096a5423ce01b5600c002230a50070380505f0c205289dc001eac9210181cf73c3fda84698d6d6d0b084980c590036918a4a9c91540004806b01e1a03951343098156818a0f73dcfdd29547245280011d1411c0180ce000211b70d6069d91310308d10e88f3696a5509001fe4e94a3473c012400626274aa1499e0084000500a1754ec84481846803c000c00be03ed5808010001ddaae07e8141a64e5101ec3eb8701e0032b80801e8141f8f41f039c3401776402000034074fa1c82080d01984be2913c07a332b2,
  0x14a500db9b45424e8d71b07b0d7cde8e01bd805ed8aa00180ec31c314a0002105f0758a8d49b7368986f455e5425de3d13a6c6fd062594148000248a508403c2f9a936e1aef455e4c2a85f41772f91e89d16a6c2d887984900080c600310be141572880fd9383dc6647e140005abcaeddf27d5c56519acc0490fe25ee78a41db700fa8180a03e0280000da05f2805ecca22426e6ab94fa05200088c62cc405f81b730a44627b15d0e49ae94c7b9b296809a000f79b43c2a4c2480088e1b437a564ca0cc1780088d11c0306f0c695a0683a0660d1042653e80780d06d884029122647ca8803363710e221fb8197d09772bbf81da7d50b83f0100bdfd3f95742254202d0fa400a300e0100022302f81a8d84b896c9ca1e21c4488a124071142013f57c153336c1c1780088c40881c4181a3f67ebfbbee558a9963bac124004461123714240d8861f62244505e400a300e05e001fdcfdbc86608c5f705e00304afe,
  0x37a4748c3f42d25a201462316622018ab7b06b8781ee1a2d9452000bcb80c639c35a631c001c437d80c5500088c2901201381a4748c1be7e85a4b45ae80262ca4188805806018dc156f746232f7b0344d73653c0a514a94114800323e035a6b40640a40011184f08f81ae7e008a58044748c1c037cfd0b4c0315662cc40dc7bb80428000720fa03f849092002eaaae09a0022307b0d617ee50171ff6620698b290621f840e840127373ca0829f2e7dcc0a0cbce404d112724b89ba368688f09ef775419b429453a3a4f70f18941240023803d6a10432f2e0ce8ac15b60c1400008ecaf7e93e2382a84258304900111a239f44cb0340506c0a10040d01c013009042173ea3b41d5c810f19833ab2764fcad50a51ce061f99182380fed3bf4806108478493163f4c40ff262500db9b4c66a845216a2742414a06b1557e9d0a61bd0558ef9572f85ddaab491dc108001b7376d706e0003746d1ae0ab00017836132,
  0xae04a009fbc836560124f6d6fc40459b7c8de84102f0840ec1e1f54ac0710183100d53c249192582903587280638c2fa238be4b4e1ad4c8d52c030001e238c20b7b79407896a08cc6b528791c0ce4763416428038c004461d2eedf0a688cc7605046302eac912bf203c4a1f9ad17e862ca41881e225eba2361e2001c811d1e2c1d1b42a12c3c4000893910ab313101bc575988f10009f9c709e1d200110a2303c4b62f8e7410b50e1d0fa9638c0044610f6adbd38eb909f02c59f01410435a256f6078520007d0f1805dab7983202085f4028840b84900111a2386c0bd905078060be135f93f314838024e2e71c23c475777941040300073cf8447041794380003cc4ba1046400088d6ac4380481af193e38eb907ee0086b0ff3203dc0218e4788c3f42d25a20198b2906207fd701e154cd099a622f58f19b469e2900004d55d6ac2680088c21e3363f7e4124553f31498f12ee6d0920022306b81a29063c01,
  0xc305b0648f11e200223516a30540c43031f20008899133eccc7880043a8602e0e300111c133e9cb8ae005089a3e846b08370d0181bfa5d4331e0ec12d3901596991e5ca5b0520c13951b6620ac0001628c18f22664d9b32366a2b05200088c622069472917742c00039a4bd728560011182b0586e81200044688e04a0682cb5d00402005804e6dbd5ab0a6260215be14e8501584806c1b1045878cd7b8080a04608595939c13c25ee805e0c88bd5e84b4926a8d481623046c2fb85ad500ef42a23086cc9cb590840001781113ce39188a013000223447850f8a0689e12f00417c02b7c29d0982b0900d836208b1116af72158cc040505d00b88b95925a096926c486437a462df96f2dcb820185924210800447014045bba16464260470a2be4282712750895141b24d4a01a81780088c93f400536e80480044688e24c4ac59462e382905649f6b8020050236f9bd2304291983600800111a23b6a7c103429056,
  0x322292934aa23876227056001118e69d939246989c0d6585205200088e38e78d0f14863e884ac0b0b545794d8fe160004463b676206d608025b45ed8419500a018c35ce4ba3413d280d68520009552b1919cd3b253d9605800111a2381c4da2f2008ac73b00aab863014861cca1131e64c344782324b0e41d88061587a9742d8291760b6956162368c10ac000810b616c0006a8d81482900015032b1bd919cf2040018bb3c16c2d8002e51b2479710f51fb1aa55b1e1ba656360fccc34e1ad0e41ea000d29ad69c3f0000d91aa5b4520d90003d4e7bce35e6b5ad8f50012f637904168c787a8001781bc5e00088eaa55b07d1e200223889a3e0cc1c037720f9c4001e1f238c88913322181b8a1173083c7398f0b83c4541d839117ce69d9656cb05d8bc00111a20c72ac18620692a2e91fc958bc2da326008fd29acce010a8806c51e68df354798d636667ed747a8a80003c4cf9d83912a8e69d96583c400560,
  0x3222b0560009542ece88c3000be68c0fd17a0022319133ebbe068fd2911fc5d9c93accc2368c9178002930bb00111a23a2d81a23c4740146300813019040dbd0c0360b03c5328891436801e2859600e1c8080c48ab47c85c22663c2d80a4288c0521930d11e0e40bb232760960b62d900c7aae56fe47ac3020000c8ce78d6b1e2ec0012f5ca34c6358f64673c5b00088e17c318194c00c5c85db101890508890c22913280ab400f1cea0150b6b41b4b01f2f9c8990f322c041037833e1ac564aaa4c7441000088c764e491a86b0361b40186f00a1c403a42521963301a62b00044688e0800e11181a869cc4010b863e010ac3b27248d403acc3f67a47fa225b1960bb33ecae391d80400030c4aa3b02b0004474288440e0a400024c4aa3145a0980c88f0ac1610c0610bf7b9303900621580005e0bb1682c00088e3c5328a11120ced051f06e0e1c86241003e4898564287fdbc00a0d067d0b2600de1adf3858
]

private def stream6_1 : List Nat := [
  0xbc4de0810ff33064d8019721a724ec9245ba4340033467cce46a90d00111d3039856a0c40486f20c162f42180328c80520a1909930e4ac955748e48c80001adbc25d4383200fcc525a49834880a328207e9005c6308b49c92053d19a19819000223a655681f55686b0b8de12ea1c8f15788300088f1687a86f0bc172332b64ca990500a10760dde50f500111dcba1811c065ce0f500111c2f8634c00c4565d78cc3d4500a17380980cb841f00d9e50ac00111df1ab60b0e5d0788e038e707a80088d11c30a651e30341d8a014225dcc2b5568026d687d1588c8052140348201bb94178224811911ea40c828c328e3f4a41d63927657e3302b02d5800ac0018470d8b42b0bc882800a2b2d97e0fd2060001c0377998ec619d63923d47a800a2c2f4a8102001118c899f81abbe36948192cc07a80088f3a9cbe112086408bafb178002230a40393e606b7806d00435be78049906191a8075987e9479d4be45e19f,
  0x9884b40f46d1fa400a39484105b4b62f9ab4b94c98b623c5796980c001425f381925886454a0896040ac799322663cb696c6002d97290423c5798f0dd32b1b07e5a36b6d68770a90004a061611a311bc8210e22a64cc78b85dcc5c5496916cc785480088d1b47e90081a5b0a3ae55f24789799363cc00870c20001bc2e3e7ab4860b60198da8ca6205100111c1c0311d8821320280de1704821c4280781400088f971e0bbd73a1a02080b01407d153880340a0000584300651900b01443487db54be0301b20803ee506166b2d80a0e44499864780600088d11c2883887200800ac981a478144c34107568446d0500012ea0aa12308004460700e8060294bf2c206be86f082a84880223310811002903fccc19360045c61114ab4498b617465d1a5940d60180027917167c45000124393568888000d247a619c82b24b46132e184001322ad070201f410f00111837a1c81b3100f86928e4010444f2d35cc1c080,
  0x40002238204c0145cba2d0ba25d32ab4730b081e06f4bc16e5980a4282b261aed25e080001d824eba17312f158002238a95b14c0b68a900111ce853024eb545480088e2244605112e1fd60ac2730abc2b4fd3312d57a2f1410560288000d00804488c0a225c3fab155e15837c7b9fb1bc5b8ad33266eba265af71e12f0200004007e80e0ac00118a3003202a78a200bc1716205100111a23a2d72f0344b87f0bb005164ea562996bdc0280afaaab86f06d1e02da81014fad0a1198077b41000088e1581009e1583d4062b8af4aa478bbb0deaf83d85d06c1a035ab341e985325e8a1e0a0df0ca1c5124060005ccb78e482800111a238a014225e0680c8028b1cbc020121613283c0509815a2b50fa1bc2e4ea4c80dc61be72342f201a32acc290060000d00a01db787d09740e08006c8c9ca4ea9880a00044688e226068c88021a006402af69941425d8f00d8e41d83ab488402ad0a2e740580a454466018a9,
  0x4f81ac1b2647cf29c12d14434303245608be464ed5250a2002234d30be0e324825b8f43d5740d380e383ee4e7e4fcdfa18828f950ca1a164c094002651803b42fcef575938330384c814400447018f14508a00417b95539c0fa0980c8515721bde483706c991b786b0befa1300310400003fb9045a0e0452855060ec2880088e08028a600622d83786373aad405097462064522180b00800052e584ac43e0b600111a2385f0d103428c0145ae5e010970b08b132d7b80afa8048c20df55dce8368f0029408b6454fae75119bdb00c28800562f244007d06c8e1d5b6f0303080044688e22428c0d0df005cec0201409c5b5b50acabc0725ea312f4c98974620650ca1e0ba9941dc7850a760961c823273e01bce62c6bcd692f1b2d6c288002084540700e0002003e86f0c6fa12203406225d2f28106c2d800439562f240287d06e0d8fda084c8a11b783c0329791905c03f3b42880004017c31a605620c44052e,
  0x21e0002ed2d4cb5eeb0d097d28200f90d00111a238d481afa29152d0160241d2ab42c8213208903c3d5ca0f405ae20a3948a3530e3d16b1f4000c9193a2c3d40044688e0c41c0347e103a1005b6f5035042641d99b80fc01186e5284a388049944485d1bb2ff358fd28e522019762d838cb511e5b4722368d61a91d2341b6370a886a00088ec6d651c81c60027b4991682d57c0dd000976ab8341b20022344700b5cc6140d4109901a0318023b2013b47480780fa1672a8142e03b7412fc3488980646cb51595c6490932e12e51a09c13d1900d861d0b0fa3f4c410028e522b4cf79e030c0029c1f43dd4f2a23723200050b1fa40289156326bf19b10c186001e625d06c308004469a6ab9ddabeb30f8d5fc0d0fa0d835c200def9d3242203c0e2414231c6a221203b79423b254252d2620a41471ff7e884955610ca1939a1328358623261140004f08f46e02c130090a20f01d8ec6f96c5c78310def8c4dbc6,
  0xde829d90180b00005083607ef29f306f033971100e401a0002f88a1403502c3e1032f981da6501897eec8341c8030004460de179d963f81b19a5f818b9f005c6402b9825e0180c4ba19ae5264310520a3ca76485c1712ec2480300007ab562801883806910006a064b8de9c60660320140609e57430c3496a2925657197224d58c9e938190030000361f41bf2e2650b0391d9ba50321600000a0168287200088c0d818838069035042641d8df24406603f3291c08921e3747e98731051c720580b0000f29e06973c0d755b6941f4c95165f8558720000b1268f09ef550390d33410b000223447cdaf9de546681a9941f8fa4109900f81e0cc859e605c0696f15d2181d82240c5b31ba620801472913c27b8fa0000e01d0ec71a0280c37c4301787d00088e1a2658c30de364868365743e86a0890fafa29100b0120e81e2164115a40f097728e207a0d400111c1a834a1d0e6d705b1a99ade59762d95756d91e,
  0x4e02861b900ba25d0c20f57634034dd22d0478e461d02a00223c390040a47221274a049f48090316d46a0004c929e8783a07c9947205dc1c8600c83e00111c1f0364d8e55c78979623f4a4147980b542ea0fa26aec1461c07c00019026032981f0a64b308ad1a21807c0c4008890bae428854b12f2ac8283e00111c378151c88490b3e90340e90401500111a238334dd489f482701430dcb3900ba07c4ba0f4112c47e900310520a38151a038ee916823c7230e815000710b6028bc846c680000f42804b89ecb8054110278340080521b5568e001dcfb992c4618c89e74be36cc02e0c9ccc3291a0b998f11b02a00223caca1f2a96b12f19000223d4f422850560c3000035f1cee06c30c3786357e034004473f6f9e3308ac660784703c410f1f1dca7c945a4b46040bc83d562bb0121edc80c30002802c00d0c6229c200b0139446026501a0001f8367942280000d7c2034000a1032f981da651c8301d9809,
  0x3c10c2e86141f74a87aae012e403dabb3920a2c31be05000223447a9f0362f92d2330060140308602c0539042216ceb1272e31b56fd17a4f2c42180088e30c6839504c0640e23441e10c2180088e23a8a09b1a0e4033d2742216ee91711a00022380941f49293e04a4634000447a1e87573d4b0324900c395bca844475270128dc61800140054318614cb53c1d83c1a07601b3e77983e9f48c3014054004460d699136caaa0f0048d4028063e9cadb101425cea85b9625c6368fa0000980c8a47208d21a9d53914a2368fa00038c050d01863400038572a0647180088e02c05384422850523e80341ad044a71a15b86800002a975b783e0321bc35a6494e0dc1d3e71ce341328e44143000481500111a2383bc838393040db6225e6f0fd29051e6005b0ba18507d1357774834e1c3925a1730d000111d08a14a9f8109385b00111d2f033074994722081808580d03e00111c1b03f02af9c6103e0d63501985b,
  0x321445221d3885b0b699932a18572a3423c4bc985da8d4144004468e014422830047034e09c42c45b4722e567047897930966b3d7346a1af2018c2f115e1840044715830f231d8596b989705100111dbe21242c0e80d20802a00223028cb89b819815802fa60100a016145c83960ba25c0fa184352fd044030c22b2e90c3198760b88cf01a340ad12f2606ca353d08d6034005d45ca3400044723c5a16b0c300111d6d44923c2b0001c13885b6412e525e478984b48d418400447422850218ac3823496791e0a2002238e4424fa50b03a0348201400002a994720d4180e580481500111819a6e7d202813b9672007c4ba089623f48018829051c140430ba0550d01500111eb02114282b0218003894be5615832ac2c1400088f74a600155b4b288f01500033ceab2964e6600a80088f43d6b12f23cb4006800104144062600620340abe39dd8f01b03f050997198610faab80600088e0f1e386fc76f9d324a7,
  0x3e1ff0700c000055e48360449781a01500111c0a8310440d81f82d6f88810b03a032821ca01e02a00005be872c1983401f43af980c82d00111d2ea5e6de1a0198191c885c1100004402805815b6a97c0a80088e0d80128112c25dc824446f5083e88c07615807518932994a99602ac0557c52b0ba6645602d390b2cc19766580540011e2305a98a3193960b40044697e86206c2e7ef005fc40202b00c0a80088d11dbe22042d0341e03a06806600a654109910bc020ba078334bf7d097601836502e504b896ab79382b4fd1ea0b4cc156cd80880044685f0c1fcc317f50c9fdc3379b0d00a80088e980188b60de18c0a83e01402c7203f06c035c83960fe25c0fd4041066c3085108630c560220ba664ec1d5430869648c81a05c466995670034004463885b24116d0ec1141802381ab94ca8e42c4478979d72611a99d53016e5518baf1966184004470640c01143900410c61b740bb12555ac9390088003e6,
  0x10118c3edca076620a41473163923038d0123b117dcd18f73cb81687b0ce8d71587a8080004478b2841f109e040035ddbe14ba25c3307242a0700be574261792f65c07481ddd01e1128d80680006c0340680088f6ac7289f872f8c2f004426994fd80a078e4c788870400022380d0400b4610721148550181c01a002234470da0100aa1081a84d32d4f0140f01db937d2e542e01c0447544bcf51fa520a382d410078942365d2224e44c0238ab66e82d00121a6011cb080b4002ae1e32b43e8724c7343178220002180a86c0bd9781000088e84d3280a0668c9c981c1e28bc4b81500111c5100d0da84d3280a0660edf4b930b82804daae1e334d31a159a18bc0680088e1e61cbf081d081bd9fb1859b80f0660e4855b901ccc80eb2baae78e6f42f5af90c4700680088d659f2b7a0a4016d71fb04021c4400c78a2800685f02a1bde4ab106e0d83ea084c8dbc3305c0323095e831068224762844382412203b,
  0x69e6944800088d2c206d8f2da32c30a39b1d9a47a9883165218633021c2eb3435369e6943080088d642069883165219855316ac259d9080c2002234c4aa95c206988316520449c8b22cbcb60cb5ba17400446872f31bdc0d0095f44301e0863901dc850d93123c188316520ea85125b636a3570aa81a4e42e18c431429000ae8202750510008bd1901c08600021b7b03c8201d0511842884300f0d88940523245e0700780088c1ca1cc0d01e238505a4caf722a33eaaf8faefb3ec22efb5793ee0a20015908a7943b07da030762000e44f01e03c004460da1be06a658020f01dc027d202805a2503e0691b59e408e51cb089cbaab439080b991e08c9c825100f33d8e0860012e8660e4081c7624ab8e401e03b016026aba018cc10ddde578c60dd0466603c0800044712a209ce23002e10c0009313cf85dd89707c0dc1d5574bc08010000410ee80d01e1128d81f00088cf9e0681e0316bd04a25c7e0ead4577,
  0xa3e22481193338086b207431ecb7091cf336bc81e00088eb256616c0e800223188c25034a402100024c4f00f57eab83787b6f76a00f2080741483a021794f183400f001118470a206f5ce1026ec761a03a42250436e11d7001509212dafc076103a0001377281ba6e5103fca4074bf4178aa8e0622424ca3060e8002230748403c512c0d84553c0c06780308c8c92d7423b2014248074ca87e4a23a470df4252c9188a00cf8d01d0005710761f71985200111a238861000dc1d40d0875c541401042391e5402b5e1b0344c497ee5d12c78316620a4403a2a4b6f396823c5a4df8f05c25c2730cf7aa7a8f14686ced3c7b8210011184bc0d01f004334020a41a836d7b4cafa41dc780167548cbe880621ab60a212027c4059397b1be622192082d239b945f94588400f001118c598881a144a409f0011181b26c504175ca667259528449c88f238b098614104a334d8e31062ca44691eb54c6590e6602eb34353,
  0x61c3044b4750780002003360cbece7d659065b1ea53835a2e8001582a8bea6164516e000ca0669cb84975170164002239c33b4b6c57800a9f94ccd99d158c1c8b0af16a6545931ac24336f88ac000544a90afa8e2b88b2ef2a92f2b26471580022306c0d15cc1aa6e5749963c06f80359c8c92c3b100a01853316620a39871fe519838ac0a60010466603c2d8000ac12c73d8753916a2c8b851dbe394a9dc831bcf51ec1ae1580011b01e25b84c56306c245c0b88b661c6545a50fbe2cdc56000a754c912d0f64a4405b0002a85623fb0e9034ea38b325d434c5600088c1802a853acf6bb20e5379e93ccd9af15e2b0caa3603c8228795879c14c0031861d2045780012c73d42bce9d22b00003c120dec3606803c9963c0c24100ecec0861016c51681c390225018f933864c10d640e863d96e1239f8657983c000f25e55d7077570480000da1bdf22650780ef2e3e9b621a00581c8f0fa1019d810c201169c8,
  0xc795ea00a884608b478c0206702df7d3111e17a064bf807808c41471ff9081280088d11c360689a7035335854bb5ee3c3c65538195c2b6802e386d8fb06c4661107c0de24a014c801402e01c236ff0900f12db5e82112b97bcf4548f1bc37f094b40f05c262cc41709cc33deac683d2080004460400d807b8e0795eb1e5db0cc1a005809ab880c1983b0a62283686f1e2f2e9888255cfc812bf301e0022309511caba06a2d7e500443bf38040955f86f7ce07b24b732305a4df3f423a5a20198b31051ca416460e650d0e0766e5c2f88c436e6d1ec35235c14c0044704a1f43686fa9e85e9a6432d870c29ba874205c12800a6a4a1751690a6002234470ea21c410317cf4f631a6e03d9261cbf06e6fd0b43f1316620a430732991012d3442e094004461400f2068a311f005c822d8040244120307e2dad8853ab82403686fa9e7608c92c8062b05798b31051c7f94828cc1c5b9160425c4b82ea1746558fb3b,
  0xa6000f29e0682094003d89e1391530e80480022344723046606aca2c408c004470f22782f5984269961c8020220cc1dcdc02e002238170261782e2134cb35c0780a41190325e5f06f342430f1be675a9b0cc1aa360b691925960e6a020ae5199bdcd522004c002f862a65010000b82f1e773c60740fc3326302e0022381c02684e6b80a02f902d08f101e0022344701a03e06dab0400944a09e1caab9dd86f844fc83dcc806d08df9b7b8480790403a04627043e3caf4a215b06b0bc0f2128ff28f7e98115501a002234471f77220680a01639200daf8052fe01853b04afad2b9c72e07011a2e048fd03a58639208c004463166207ec0daa651ca411733531d9396d6702d4cbb3d0786fc1200088d11c120238f0896e112c25b4555b2d4378478df9687e83c170c68316620b84e63d2f541180088c1ac1e50f44a478b4bf41e062cc4553334685eb33d368315ec0530016130183c0011182be4171d0344e087,
  0x4ea9de7108a1441c00008e1135adf3bca08d5c5c3833012828720184781c0004461418903a85f0deaca333f20aefcc27ce21121c10184408c229e1bbc0cc13c0005f0122b1f45cf0d62bc38044114ee8380009c7844d08af00111a70188316f60d71ee5401c00045e3ac15c000380620d2de2084063b05604f452045d90e70319b5d22620cc13c004460fa1782b8164d4f99d904f0e0ee444cb83103f8a3ce09e0a982780088d6e41b112771035fa0893103f8a3bba09e13c00447130e710a06215800223a150236f90a0620bc80c1884408c969318660ea0000e816b6a15ee1db68c6188000380620d2e1a08adef9c3866d0a66d1532a43dc15c002a25467b82980088d11e0682c6ef3680202301a17c302108b2855f101c13c80c0989713a05f2bdc1b3597072265c9efa43103a114ac9045cf84407a11be746d0930b94828e5187fc830a75b664ad925804c001c32dcb4e1316884e095b2aa61e46a079a9d,
  0x700d00c3957681bc355eabbf53c205e077413c00046063839de03306d2e9e606f09e0022384f42d7040500b0216f914a080700dc223e84061985789713b7c8382780c4225d501000111d1d2bf02c17d0a8af0001d45789713a13ea287009e00223447737034430b110f1985d20308c11018a0803b3880805f11c8ee56aae7cc229e506b0f6eeadc8afc4e3f4c40fe28f670641e226a771528af001118c405f95a1aefd3c321189ece3426863ac640008cc0252366f8a88e8088180be1adf3bb22780d84705e7702e8000391740767105f11c2c5570c40f62c4000c470ea080b0097656d40c0c4000118223e64100580823f188002234471095ac0eb7b81a17c58cad55c0603587b7e4851f985e18efd0c58fe2957e85d203504026da8ba0001182249c786550473051740022384842a0450a05e4b41ac5ba0303a0591d01d0001182226316e0001c0390690a002a09b900401c80088e1bedf2150221d400070,
  0x16024130db7268d72bd090acabe37c7d2201180044772f5281500011b95eb84057d583409800b620732bb8e7c40980c8b6a868641c037100221b83c945b1e0449c83b015957cfd1ea6708998fc24cb4cd9cf6160440044688ef90099fb008ddc0838e7c417c395ee054e6c4e88210e199573f27e60450b00a0176fae48100001d45d0444060442303171f38847011001118410870fae3114be2b92e8a068330bc02e008ec18f00823044062460b4bf423b38a018dc156620a508f11d806fd395114a148429fc4f1309b84400111ed58a01622081521601402edf5b30540003ac66054045c7dc008c061f084006d5a4448964f00a800446b668a5c640d01217b3682a406ee023044a3e0a800447462aa80887d4602c4004470d81c90a09d014046d58a042ce3d1886f08c219018097688780c07200111e56b9b13a0022389e126040360680c08a40501142c13e69b9b0200004e89705e21827df2406025f421e,
  0x3aa4b4e81d8c1c1fea019d15c2b509c357f8441fee0a5e2560aa48015a0023999ba1f1c4ac0b42a2cb59bdf115c0008058115b1cccdc62a1f1c6f8958168cdc5680088eb5d09d795d2324881956722b40001a012821f403808c002a4a80ae61141ba5d7d11e00580904c7546db9346b95dca540118224e412d33ab103904632b1f47acfd336c3c569551702745cd1b62c385984748ee36822800104280400885622b84489a9d48b0218150393106cd0910400223ccf0ac3d67e86a8de6712f1950831e1409d53b02771921301209a6ca2c7291f4880ae00066d9d0cc8f35903a09d00111aa8031a929741bc78792754410893a02691ab9380afa80480ac1a8a08018b31156275b3a3263859d8820001c823082caf015f560d104000410400831bd5799d3363d4cac6e9fb561ca0ae1604b582d1b3911d1e732d35c385a9e131040006d8818df2f68c19d22a64d850820011188018b614c3cac07200111f19213,
  0x1015243e00088c996bdc0d0770044ec0212e2b4118b080617c5a06faae0d940831172fa0058266fc2b400447c495245d65717207005217172002cd3cb7cc2143f8725611b85d00088f95c09891733015f5085c1a1c85c800792ac41b836a9297450080a7e2d0004474268540501c04c817190b000111d0a00a6f22b42f86f104ac70707f15a00223a154200982e3764c60e05680071cf8ad8e2414017c13082a86274004470d81803457b4ca0ec08a1410402ad8e0e6f225c3fab10d41bd5788913427418e324ba0263c22c3a182c8e17459c044002811d80d91c0e713a0001301943c208004cf08a002230110470344bc0180500c4104608b95c5689d184044004470634fd02a130142b4000ad16133c6c86fa871e0058ec3aa761f487fa803d42b19533a2744e80088d11c22a1342133e06c357f93342e3fd04d3652f5090ff5007a856220bc7050b000111a2388946d0340f20806e0e140a5d7d11e005826,
  0x111a23be66eb03446e5714017eab86f803015f5009aa0dfa0140601501d0a408047526018b902783687d6e122400c594629051dccd589d70260503023c4be7d31e0600006935925a515ac030000e3ad8845c4809844a3700400036ab17920dc1b3c24102244b09d0fe0040d01e46c0040044700285508026032178ffcec0620040044688e1cc2fdcc840dba06c22033006118ad764f9a0142473807c0c03b42c3b65f8b4807094c5948310006a2a354140240080037c2203b07d0e29fdf232fb305a01803187200800c60ab8014fdbd83723c0d71ed2e63454f3651de0040055dbca5b8632d31680032b8a015b51404833b6a3900c0ed73e2b40025e1b61780fb9f15a001c707d1402011b8267cc0ef2727f062274000ad0daac5e483706c8203e09d12e1fc5a05f10497418d45141199f327f0761f00044742a8401305ec653b05a00071cf884ec660be0ec4136e7197000c09d0000780d657764099da07c,
  0x55c1ac20bf26fafcc0f2080402783dda80445b6c21695d470c7882a50408000446c95034b4bf431051c7fb27bf45541100088c0e1c739045b036330ecc9353dfa1be2d062cc41471fa5232a1a1164653093371a208000447b6002c13217022002238b042a841f14594261980e01904c27a05bef01498f25a05b616980aa7d4780e01bcd072d53c4563004521af992d1acac0661c29a95c81000200111de2dab0221f0330014ca0cc1d80212e0c158bc90fe0dc1b3c241098c4485f0c6f9b076570140690a001000065b701a03c8d83180088d11c1802603303431c0142098d09c0298c0e01bcd0014abd40c8611275576d601a62fc6f8c925c5b601ad11825909893f6bcd6e320ea1ece4dab624140e591a2aa3ce77a68ce1060002230630df55e0687306d0041181c50300b2b831807972cd0b90fee5a672afa8007a38089902674cda0846a23469560be27127432f2a218c001d815c23400447428de405073,
  0xc7e17df90507e62784987b4fa3801b3e779407ad40a211d96d040220d7611fa1481ff7e884b0860c6500100088c08c4de3f71d035c7bf2af519a0088e12b96df9c0245ae7d1bbbb0a100f248aa1d85a5fa11d2d0520c58ff310400558dcbf5804aa3dd65acd468850000070130301360003e09e1261481a03a1c88200d01ec96f9d3e0360a400008a7d0bc0db1fbe70f6079040380a4391e55c81378cc2900071d5ea3355c7180e0188340148210281a0f800223a650660ec010600d134c468631e381954b931f602f1906f0f8008004ad71c3c44680088d11e5689e12601011c0d5523c53eabe8021ed413938f0104514027cf00c0f92db51310152081fa520c598828e4003e5530b865c8bde7aaa6fcb42e19cc718679c9676cd8c987c00154aa89c93b2b843e0008ed6c0188ec0c6000088020de17c1001c03209a29830794278498364fa0080038ebb719b1203148881405030001119f309514423abf3bb,
  0x7e8ba8c414839270d9203000111a23e4d06afc2100f156d035f8810a8d53104030a1e5a5fa42628e62cc41001fe5207ec27608684161bf18b7e997954392cd416000c736101800088d11c19a194da198078951e2ad8b4bf484d518c59882003fca40fd84e5a2a99a10586fc62dfa65e550e4b3501e000b233d3c67b05c3450580004307701e00223a1542003c0680088d11c2f03342017c2687b7e5321f98047ccdf45108ecb6079cb86b41021c1e0fb0080022301c03209a06c5373c864358952d2fd0a39881fe01043077008002234470b41b82f06b0e20d41b4397e1080243986088bd54c0d4a0011f88683426680500b0596d4182107e57f99eb27604f14498790befcc8716f37e2700620889e3ec0683c0080031cde52d8254001d32d379c2900088c0f0b440d2d2fd0c58ff31051c80553bf4668d095464ecf59a0c90780022386d0de855083e213c03c2800088d11c0140d0da1b0290330760442f210,
  0x13c0100044688ef8e0682380300a018020081b0300689a6ad932d7bc0c3c44686355224ae427e1f61ee113f257c09c1b4780558c818c237e628837c246ff3209681f410082f38527e86fc8f16884c62cc40fd01a521708f084f54ccb9709cc45deae600040002e00dc22fd08b9905a7800e4820001118c59881fb036a994729045ea89c93b2cc6ab4628da2d4598e12dacec0680088e0113286d0f824c4f00d0bc8402faae0f6082a280f1c80e91fa08034010004478cd8cc4383872e8204701a0868b805020001722a28e401e00223d9f1caae01a05f10e3910aa3c032034000330760442800471c26c43be645a2380200088d11c4f0944fb0341b00401a17c102ae0380980c87b991089f9453b4f08df9c2401e1701822f1e2ad816546a8aafa3c37f25807896a08472b52879697e9098df9471fe5207ed5184f1a1821c93d245e36e610080022308e0f153c43da11062101903b70703496128786b4658169,
  0x768f9e11bf3b792e03303684862ca39480420a813c83ae829813800af11f8a21a853e0a80044688f1ea06bf484c478c594729040213ada04b478f79b455009c0011a230b49682d31b0084004460d81803440daf69960083b8040101182c8060805188f13c8ded88260400001009712608413886a8732805e0e0400001384307802c1b478a860a8183e713f310138004ba9781c05c07c0f00027ea8d5141b5546fe0c0004460de3641503b4db5fc0e0192587541822c70f174449c8251639568f58f238b09861cd262cc41482019a1a7aa434a0a80009fb260c0006571441181600088ee5c4704304f50d0c8190548703481f9885a5040fd1fe40239038a0627d2e85da8c09c004460de364205094db5fe621d5316620a40510bb5181500088d11f20a10426156664d802a0840038e7c56c45001c04c0645b5434320e0400886e08b63c0893907608119c32663f0902165a73e5ee1904000223a1410402ad8e0e,
  0x9a0840044688e1e83d87f0fa0f002882ae687a068f473885504018b9f7300fb861dae8044cb8316620a3948200142781ef368aa00f80088d11c3326909a065b7234112375d098b2904000fb896f217908051b99188c41c92e4720282d23687bc8daa866a508f710b7b2134001be8c232af3851000cbe4a9c90a000223b9c42b73ee604d1c88310b8181328d02680088d11c1c26941007dc4a171db7286398b290400c44622365a8b905067442826b353921340012919a3c1ec4681ee4f5510500004288630609a001c76248cd572ad8311123b11b83e00111c1d80b0da0110a0730cc02837e0e7c536c1500088c0aa068971270041e402504e4d3f545016229bc490cae238334057d55f010e0d80602c004631400d9f33e10320f0002824fc04c45030000e3ad8c630320d9b702a00111a2385f7c50350ac5942005c4f09704c065bc873ad969e4800a0da226cd3cbcb882a27ab2ae23e01c01f844fc83eb86,
  0xb800980ccd20300022381b1c8061f485f0bc8400c0000700c50401a70c8140501b00111c723e90bc8402b827030001c709e12e03ea283a1c88211f81a01e0001983b026283123e604c0700b09313cf2c0b85f0de0f00980088e05d080170002d9c803802c00223b8eb9024c4f0970143a5410300261b5e5a130de04c004470160cc1a03a4ca3910406d42c1790863f0be07c3f89312f73013e2947806c0b5b5030ec9cf88e01600223447bae1f46168097e0f135c60b95004c598828e5208040204300dcbe65b9b6a8b93d892a6e4f69ee1a2491af2a86c83b8138000a214010800c9ce3aeb81f00009c058a311e279c72371403b0130317cd5701d80b00111a2382a4cb03436c0107c02e0109312f5c4506248ccac810be14bc0642f5c07388565f81803f73ee64030cc0dae50c71d862e3118820011cb44607b1254780d10160010504d0620d80001f1e83b00f80088c0fc1b40d1d8f9e0081f80419810c03,
  0x634fd040eca820680180088e25ddfac20dab053287d0660ed555407cc67413019148029008014241cc0e00100111a239a010e1d8500970d41bc208350640c45bc41a0401c019fc72d036cc3744c600600cd090cb06934023aa34c6f8bf25cb6201d663885b4a3e315a34746080100111a23b8e81b5404bc0158500836ac14ca0cc1d8090e68503786a01485531cd0177219c98db17e4b8ea9d7118abe01ad846a5b568c641824fc9db5701200011d49012f980e0a446a0284639301200223e571162440481c4675f1ba86faae85c05a3808c04243ab522b560ac1549d22a4ba1693a4c49659c20120003f01020e4557799e9d6c24549743a8c5008000b31560809582a93d17f0a922e5d0ea31402000223805becad48a885ab13a40580013420674d585e4abc8399d32ac240280088c042068058036b8fdc0200200ad582001608e0181301e994506240daaca3301803e0f81a00200024c4f0970300e90401e,
  0x500a17ccf281303746f47c038000da1bd32e5c07623df323704c00c0000914189000be200e1b437a650661cc01801000f26332c206e2594228507601c000030db55d328407cc0980e01600600297038
]

private def stream6 : List Nat :=
  List.flatten [stream6_0, stream6_1]

private def exports6 : List (Nat × (Nat × Nat)) := [
  (209, 0x820000000000821000000000, 0x14000000000000),
  (19, 0x1000000000904, 0x10000000000000000000000000000000000000000000000000001000003),
  (45, 0x300a20020000, 0x800000),
  (74, 0x200000000320a00000000, 0x20041008),
  (99, 0x100000000000000000085a0000, 0x802000000000048),
  (83, 0x200730a0d488f84, 0x10088804004104b),
  (88, 0x81700100007000700009508800, 0x10000200000000000020001062),
  (100, 0x4000c0002000000000000000000, 0x10a020c0000000003),
  (75, 0x1000001000f04, 0x84000000000b),
  (40, 0x1000104, 0x8000000),
  (42, 0x244204020000, 0x2000000),
  (166, 0x6022c020e80, 0x0),
  (205, 0xc40, 0x4004000000000000),
  (189, 0x21200008820, 0x2104000000000000),
  (228, 0x821000000000, 0x2100000000000000),
  (273, 0x200000000360200000000, 0x404000032000000),
  (229, 0x36a204200000, 0x4040000120000a2),
  (331, 0x9080000, 0x200000000000b08000000000000),
  (345, 0x4110c100000000000000000000, 0x108000000000),
  (73, 0x202000000000242800000000, 0x408000000000000),
  (289, 0x242800000000, 0x20000000408000022200000),
  (250, 0x800000089200900, 0x2000000000000),
  (235, 0x88200800, 0x4002),
  (230, 0x88100800, 0x2082),
  (60, 0x6000362a59080c00, 0x100000000000000000000000000000000000000000000000000000406009002a2104b),
  (77, 0x800000000000000000000000000000000006a006000024, 0x1),
  (191, 0x200000802c, 0x8000000000),
  (236, 0x9004, 0x8800000000),
  (102, 0x6000000000004008, 0x1400000000000080),
  (164, 0x200000000360a00000000, 0x404000000002200),
  (169, 0x120a00000000, 0x80000000806000000000000),
  (72, 0x40006680cb000d20, 0x10000801002),
  (232, 0x810000089100900, 0x400000000000000),
  (5, 0x1000009040904, 0x100000000000000000000000000000100000000000000000000000000000000000003),
  (7, 0x404000d020904, 0x410000000000001),
  (17, 0x6000f020900, 0x0),
  (46, 0xa01406020c080604, 0x60000000004008a),
  (151, 0x201406020d080f04, 0x60000000004008a),
  (65, 0x1406000d020904, 0x400000000040003),
  (71, 0x9000900, 0x20000000000),
  (167, 0x20006180000468200000000, 0x10000030111000fe3082),
  (240, 0x204028200000000, 0x800000000000000),
  (251, 0x2000000020280000000000000000, 0x40000000000000006800000000),
  (163, 0x2a000000084, 0x1000),
  (188, 0x1004b047000000000000, 0x3),
  (187, 0xb03f00000000000c, 0x8000000ea002),
  (257, 0x1000b047000000000000, 0x460003),
  (258, 0x108077000000000000, 0x804000640003),
  (260, 0x1b071004200000000, 0x800100000600000),
  (261, 0x7426b246004008, 0xc08800000020020),
  (85, 0x2442040200000000, 0x10000200000000403),
  (13, 0x2442040200000000, 0x80000000200000008402),
  (216, 0x421002100000, 0x210000020000),
  (227, 0x41800100, 0x8002),
  (87, 0x900016204700010c, 0xa00010000080412),
  (137, 0x3000300000000000, 0x340000),
  (90, 0x800000000006a200000084, 0x404000000820000),
  (226, 0x9010000090108000, 0x400),
  (39, 0x8000822049800904, 0x80002),
  (194, 0x400000000802000000000, 0x200000000000000228002),
  (11, 0x10e000d000904, 0x200000000000000000000000000000000060003),
  (20, 0x900407820e000904, 0x100000000020202),
  (44, 0xb01107120f000904, 0x5002800001e0203),
  (66, 0x9024000000008004, 0x200),
  (158, 0x4000000000000, 0x20000014b000900000e0000),
  (115, 0xa00000000001a00000000, 0x140000),
  (143, 0x3100360267000000, 0x800080000080000),
  (181, 0x3100000019400928, 0xa00000000000200),
  (34, 0x20200000000, 0x100000000000000040203),
  (35, 0x80009000b0e000000000c400000, 0x200000000000070e000000000000),
  (36, 0x20000000e0000000000000000, 0x40000000000040c000000000000),
  (82, 0xc0000000000000000005c00000, 0x500000000000000),
  (97, 0x601030000d080980, 0xf00088000061028),
  (171, 0x701436020d080f04, 0xf0008000006002a),
  (86, 0x0, 0x10000000702010000000000),
  (111, 0xa830300049080900, 0x600000002060002),
  (116, 0x16000c000f04, 0xa00000000008),
  (56, 0x800000009000900, 0x400000040060008),
  (28, 0x421011004d080f04, 0x800002000008),
  (195, 0xb820300009000900, 0x202001a),
  (174, 0xc210920000004304, 0x2000000020),
  (78, 0x801046920d089e04, 0x70080000206008a),
  (176, 0x1104100200000104, 0x800000000000008),
  (67, 0x430036520d080f80, 0x800000000000000000000000c06c80002060003),
  (113, 0xc60000000000000, 0x10000080000600401),
  (69, 0x4000400009000900, 0x40222),
  (68, 0x44004c200000000, 0x800000000000000),
  (129, 0x421000000200, 0x1400),
  (16, 0x20096008600010c, 0x400000000000402),
  (33, 0x1040000c210360200000000, 0x800000000000000000000001400c10000962201),
  (98, 0x200c6008e000908, 0x400000000020002),
  (81, 0x240a00000000, 0x8000002488000000820000),
  (12, 0x21000000883024c200000000, 0x2000001450a090000fea003),
  (3, 0x429099000b04, 0x600000000000402),
  (43, 0x400009000908, 0x1600000000040202),
  (61, 0x10036028f800908, 0x200080000060002),
  (80, 0x260a00000000, 0x80000000e0a000000000000),
  (30, 0x100100249800900, 0x402000000000000),
  (32, 0x80001000d080000260a00000000, 0xf0a000000000000),
  (22, 0x17020700010c, 0x7008000000e1000),
  (14, 0x800000009800900, 0x6000000000a0202),
  (1, 0x106020d000904, 0x100000000000000000000000000000200000000000000000000000000082000060003),
  (4, 0x12c31040200000000, 0xc000280000700410),
  (10, 0x12c31842200000000, 0x4000280000708430),
  (0, 0x240116220f00090c, 0x2000800000e0403),
  (2, 0x5100160006000108, 0x400290000080400),
  (6, 0x4100300011000108, 0xa00000000040400)
]

private def stream7_0 : List Nat := [
  0x2226390c076142064f5133188001752eb0600e80c019004aa965ad0002760dc2c67e01a8142f583e92c883bc60c0640000c042f245e0005d716c5425711a21840b56178170d803006e96c0580c2e05b4b7c1e86e0542ea922c0bececb6e0f6dc1ad37c1acf09ac0c6150001758bc7ce2418887b014df0c8c0f528f09d2163388ec00d8c61882dcb01fb3f03bc8d11c172814ec8ec63ad9e170d71b27ac5e0001780c01b9c15060ec5e0008af0a0d824a3290340a00a4dc58c090bc00023de945211a218408a80b86c01bbe85241762b0a8000564ea9b015013d7fc2d0622a0002ea5d619c3516c692c84ee96b58d0f62980a77aadd2a2b8358ae4190331f6581da3c463e4dc6510b1c82d4842288aa2f09322a8742a0688dd2eeeb51b2fd0283801895b1500001742a4a90a52a0004f10b4172ff000fbc180377d10b1492ff0440501998e4a85643b02e0369e546b470b45640028e8b87562e8378a914818c52,
  0x66c7a05a8005d62f14a3d90ea174ec8d7000ba9758194aeb19d808d10c2040580c6ac704e21702da5be0f2948a2055a28735f6580ec85d184dc8858b11c63905a8b40ecf29a10c66c4c05b30d026c35826a2389ecf40c8006c2f35a48c666e7e0610005d4bac47ac6032e854702183c0516d2b2016accad83b1841754a972122d540c8005d6a4cd602e52892c3a8910da0680c18986498cb033c0ed084870c117e3088c0d91aef4181b68602c689b9107383e51020327a308001407ca4d9b50d9000c0e0d9101ae0017588d10c204d90bc0323106b8730da925259d83b297c0a818864580199ac4b90803b424842e708c11084508c588e416a2d219b42602c140c8005d60b9921ac2e00c805c2c1ae001ba26f5285800d02e2f89de05032188001758c43641cc369d94be174b7c30017141e4c2c65c2c4718e46760643b0190006c94a02e648a353c17c8a01642ebbb016f79de3c98582c4718e41fcc1991010,
  0x3200175819350a422401802a1cc3698c2c47640583373e5e8d634984508488019000bad3216d814064002eb00c2a02d85e360dec1b819112e854741e02802cad83b5021502ec4a2dc0600a0005d6218f11e34ec0b86b88917896deca9449602c2eb630a90ddabc1e2dada4ecb0302a1c86844712a1fd2e34c1ac4605a9361fc3f59c9ef426c7877089000ba85aaae55b098fc8ed1dec79da35116a00157ab0868ac48721818c7e4768ef63cd445a8008b4bec4a8005d61e43618f16aa51eca4b112d8c2a3573a7095818e01a01fda09186728304c09540c2d9831ef1f4d48448008b2634700005d61a8478d70f22d54a3d94961d444b630a90dd2f9d66711241db03030055a08d027e5012e16021c4606b0e06fc7f0f78ea1d63e9a90d7000ca4740fe444380002ea5d60dc1680c0142f15500158c5ad2f96d7ce63e061902dcab0268755690282ec2f64ed515abc823246c7c0fe2004f89eab66308985a932,
  0x86a9601b8330150d8168005d6170d80370700ec4688110c06447be7120c443dc5176104ce2372014f099a39518c765ad3581ac06400038508a4a2b05d032001752eb0b6178d837b58d1441b8190762184088d0da5e14696b4be02dca35a7a85b9e493f280174268114ab0c59290b1c62c47202d3200686b1626fcc24088005d64d9ba8630e61782882e05a0c804807554b2d683cc0166bdd7c487e03e49996e440f6c4b9106a08047c32b05a00175c48014055ffa493b2174368005d6e854741e0301740596e076001758194aee854741e030cf008ada01704a1b40c2f2918ad8910e61b52f98910b0848c10e1822fc6cb036024407c0fe2008810c9421628844989b3ef06c0c8005d4bac4688110cb180cbb08267100600b7d20ed288c42da0683996270a5e8ec84d184d24ee90b16238c723356cc2ed81b01220d8a10c3d03200175819076935429ac0341cc369624bf0c8ec80a017080bd07684908a10910,
  0x5a09dd632463aa0cc192d22c0e096980d7a4c021e2d42e4eaa0104f5aab5878a7416638d982d7872ddc168005d495d633d211e0a2228190de0681f1ac48c1001900a2c0e8dd400e0249b80d0000cea4941b9001c101d19c7018d29a484f034000bd80e5240fa0195c032001752eb0b6178b82c601c02cb90140ba165472f8032234434448300c1ad394792ec08213f07cde0af4097bcf2de324916638c5881a778f3067014000f75de01a0006acd683d0320000a25774223c1f18b3586acae0750640c00540a4de0500008d10221a0bb946e80501803135a6ad42b3109b01d80b04196050003c91880fa04814000ba9630280289294800586eca80881905a234408860760dc1c06d2f2f9c0d2832c40cc088005d60280c015792a48b100b11e2418887b8a2e56099c46e4f08ee8c616ee7cfc1fb3b22645c89c2348147631d85cf883680036115e16c2809f03447bb76920600ac484cc1681d8004ae23ddbb65,
  0x8825e43abf62601a07baaf884e9e030b31c642c843b12623ec68a1c45433c5f21f4102e8080007c895e05a750b51183a80001c9b94901207c648ae00a0da0017507b58ccc55b8348800c4172b82c06b12340901a0c9e0bae020ea5d8c0e4e6eb0658f1194ed15c8cd4688dc6e838000064bd87b6620b8d6246782f18168005d4bac3a071728b192bc406daadc471ac49aae18e03d2c06f80da5b7c6650182bb52c048b1a992f602827c0034ef114d2bc1ee33078a9c57a7b55cabe19ae74733c357ea75f02c053c37d1901a000badd5c3f0165c80a0005d6e6c0895700a01925290028069d5c3f0165c8088005d60684688110c0ec1697003305c0d0000700b416800120efc3d82e6620ec002ea5d6a49419d558c038198325a4581c12d301af498043b5a85c9d398a4c8a3427bfb7640b9a4bf63ba9e4980f75aab5878c060b42cc718b1216cc16b8d134d0e4841d04550e06d0bd45c0e0002ea5d62341f378,
  0x1062355d83337e9f92785a05f0adad0f81acbf0f614105e001752eb05e0741000583874529ac631ae64343d755adf1573c0898abd5f37f57aaf017800016ec20e3790e81bc471bf0650a949be27024cc470001ee32de288e000bac2d85e360dec1bc4d05a1741c02e7b89f92bbb01221cc48081016030e01da3a25b41906802a944b03990ea2252f3726bc1d40008989cd9980889000ba9af073118135630e31c82d1020c66bb13c6b0890002243abbd6ccda1808a21f22847f2fe79a318fc1fa7b04603a8005d600d2f35b09ad7c448006b81d4002eb3580ccb00152bc5b405838000bacb780b760de5ee44805c578168005d4badc3ac600a01814262520e50378100b6178b83193ccbd40700b0145c8ae02e07a0f80d160326048bc8547060c12db2d1140400007c11a6f00d0005d40500d02d07075436aad55c040ae00a762e9204010000ba96882e8540f41f2aa596fc141b312c0a483e00d3269ac0804f,
  0x16000180363610a0b040d02a054002ea5d60bd6303809e5acb600a030055dc96211a204199c049a6b01ca921201edcc3977a6aed4b012820a65768f71f020def9dd0d0060000383601d4470372f10780aa9273e5e9cb85a0700001700a5bc5e00288e73c1d4003a0018d28178005d616c2f1b06f60b626bdc4fc0e12bbb01221cc480816ec02c061da3a20c8bc2517321a00a96073e5e8eb34b112ef5b33036d0c05ce0a21423f97f22a79a460631fa01600175875038170d80308961754716c2e22359301c000bac178933580ccb001581a5ac0e00b09ee91d001c0000b84983006d0a0b040d02a24c002ea5d712d6304f2d65b00501802aee4b008d1020cce003952493c4807b730e5d2f2bb52c04a082995da3dc7c0837be77434093000ba838b1c58cc68419d2534af14e2bd57ce74588b43facf47721d106001752ad73313157083000bacd803006f12c1c02e11c5bcb6c1e014055493b95dc5804807b,
  0x8320480007302277c82c0777a91808800602c1065811000bac0a3ab5b2178079720ba1657c19b8320f41a0732b8a500500a000bac082627fa6743986f0660c8b000d2e4168269e05ea0600507b0f8570c983e02216d9417b2f2048080000221400d179038054210110006e4ef8740300017504a77cfc5d9b144e2a482686d02a77c0c07c02a00175074094009ff39a58c23434193738f3c718b12162cc0a815000ba9d700d024ec18a3df3beb18bdbf70f701d5bbac1b84814930457036c660c739eae46d0df24acc8e6a394785144f903476fb46793047c070001ba0341ecc9a71524061fb8db24073c6d0df39c068001974ae1a00c0007ee36c9032039e514a20da458054002eb51c698b880e7f05c0088005d6051d5a620bc03dca26a2e40282c95c3360f4080005d4bad55aac56f0bd5c0458b00440827d51e0161b957572071950150161700c05e05e1754716c2e22359300b0011341685d03000005818,
  0x5d411c1d9bd7d6e4db7b73074e9608933658fc8858b17f4429a722b288269178100000d41ec3e2b90ec070005d4badd8a8f4c4b192d02807a1bc469a42b910c058005d4bac05c1658ce781400500ca41260120de1cc22810014ff5cd99d0640cdc116011e034b904d0b477ccd07c0ec6d4353f701c16c289700220280000e032eb00a1a6528e70900162b80f9a7a920d0d4dd381801c0000a9df02c5e4ae01407ee709034f5241a1a9ba70300500026f02a0503439c240e9c0c31b79edc40a8005d442c588b3640b19840e3030000199c533010a05015000ba97597151cb19fb3840d0adc791301f83edd3ab83e6ae467814028001752eb23e140d31b12e2a395b80e7ece10344045705bc980c71f83edd3ab97587cc6793619afe40a15c7a2fb8598e316242d840154707405780e0003686fa8a4623c00a80002806d2a8dc1b68e80a0005d43f07dbcf084b18718b18743c9840de1b48f0e68ac66605000415,
  0x5d4a6841800530a64408005d6a303e0005d69c83d8005d69843d0005d69783b0005d69743a8005d69103a0005d6908398005d6904378005d6900368005d68fc360005d67b8350005d6770340005d676c2e8005d67682d0005d675c278005d6744210005d66841f8005d66801d8005d667c1c0005d66781a8005d6664178005d65cc168005d65bc0e0005d65b40d8005d65b00d0005d65980c8005d65940c0005d65900b0000144b80a8000144b00a0005d442c090005d4428088005d4420080005d43d96300f000ba87a2c601c001750f358c034002ea1cab18060005d43896300b000ba975b9058cb78012aa596b4000bf07e8ff20a41a04c028238494905b14704500a019fd97201a03c0616274c5bd768330685c5f505c7eaa500583010c23149bb57081b07d00e3869681eb007de6559f00a000ba97c00e5a06cc082d26f4b4c3d08f5a8775bb1c40ae3e5b93b8616b54678c616e2e0f3a173f043c07000,
  0x2a1183d8610c49b00a80001418c338654d86dc30815000e3dfe00701e001752eb014ba173ae15c0b7d1fb8f7f8b18a4a8c574074148610c4c340680f01c11823b864fa078318655f6f58c787071a1a4c8a7c04210ca580e000badc916b2e825cf904b0a26d80a9a108210c1c1ca4f813035bff4da078070005d4bac0509558c0ac062de002039460610c49a02f86536c030002ea5d60280180e72c119c889700a964330610c875c0700001418c338653bc25c002ea014ae9f330c61a118238c7190a99253a2192038002ea5d6028072f9018a30a506c0c218802a68724e44328474fa030002ea01400d882c6598ebd66be6574b3823b0d59ea408380c164198308644040300009301c0240238f12a0017580a5c0b7d1fb0c5185255d30d01a0515300e01e1a98700e000b7801093000ba97209100002962890000ba96208f000b096188e000ba8052a7548a9446800014a8c460005d4a8844800540a8443000,
  0x5d60280603552211425038338b78238012d80140328f4b41943087a06a00179af65b20141c0005d4028300620ce6d8330640f413c230475eeb816f17d06a0017500a1260396330c5c0b7d7b0270581983086409e1182399c574c35531071ca38d01027000ba80500c0586d84b86708ea00160005d4bac0500c0c017d632915000a8070475ce778b216b57412d8692d1e8cbc160000140940a9b60c2190be827000028060670ca9ec128000140303005f4f6054002ea090fc4078005d402806004012c557c94e5e60198b04608ea3c318670caa00c486101c001752c604a09c1630f7aa030070930280100780c000ba97580a5d2ba173ae15c0b7d6330c4841f0a486c29418414aba03ec34a581454c0341b9060705402603929a0d9221a203c11884a525201a89590a13a2790d014000bac0500e5bc0052128e00617c3306502a6d8070005d40280700f0060557cb1251c11c3329001c0017500a58c0a41ab6b,
  0xea1743d8000660e9b825c0421e80005b81a064280212cea502b8750000280606a0ca19d2b80100ebcc350005d4bac3500601013d3e8470925b0350005d4bac0500c5b000c350650ce18d2d2570c2bdc238493ae1b00000a018a3c0384f4b4188300420d40000500c0c21992b8420c013c002ea5d602849804030b181001f01206574ae85ceb85702c153e16c2f16d02cb0dbd85108e59cd804d352c0c1d0380829f4318670ca4bc1aaa908641c8401240e0e00008d55010c002ea5d6028330610c80c96318904e6215ba630d0ae00f12f2baae44308f11224151b2320e42071a020820000501c0701983086460409cc427f0d221c4227c38e0d01c000014a413e81e0c61954a8350d61b8f2038000c1dc6835000bac3aa600d609c002d8008010002ea5d60280600f04e0d56c003070931488470ce188301b60cc190eb80f000ba97580a01811425038338968238660c2190eb838000028338604e00e0002ea,
  0x2cbbc0aab80961043406210c9ec0f055098d1828c012ea61c3c1ca0609fcd50775e00c8e407d686a4ce113801a4e47e8fe572fce028d41a47d4fb0ff2424911a23623c49c570821c83888522e3fc4540680050ea188a082000dec2a9810e41c4f31870f01540000c10461c3c1ca3cc0dc392653900cd498595049402aa452ead0c9cbf31a8348fab441f21540018330c1c44300071a600340002fa5fc3c05a3141303f0685e0104002ea0140240c01504a5f94786108c61404006034068002ea0881200c018000ba97580a08a1281c06c0d4ba5742e75c2b816f2c153e058b28470829f4320610cc13c211880f6074300690326343f1db10c5a9c705c04e0e00000c042078c88800b41d41882e2bc218002eb09cf1cb69dc0a2134b387b000ba80500c0c619433be75f6b18c7a573762100ea5671a0d0198360d21ed4824d700171239787d8b0d3e05084ec0c20841000bac0601e2b696c359c90f41c13005b,
  0x536b958bae61040017500a018131a333a0464ecbaae4534b954dae662e1d8002ea5d60281001f0d0b19862db0c81556e17f0f0980c53461101f80f1bf716a4047aa102224044aa65bac8d51855000ba80500c0c42193dac6618b6d4001e5b8045a302d5baa98d7b4006e3494924f0f0994390710eedc03b07e276208468ec1d27fc8b8c31282a51289876c8542a9380aa0004a0a044aa244b12a510250002191302584a3b64368599f9f41562500020e41a30c4680018044d0520b22e2080000c37e1d89e1c2104234860e94128386187600030089b6041445c410001041d88610d1d2a190935942048c8e8a447a1548f8760002348b11310480054917424208001ff3fa30c7720e11a0007c90014e2083b10c1d28403b00022c44d088820007f4ff8ee1288783b0005d4044059093fe044001f13e03602a8005d4bac0528f03e080068640c21a03b0150881ecb300d000ba97580a0189f563047092adcb59a5,
  0x9808c0000a01818c1081e2ee14c2d37b0f2a54af05905c6b82a823000ba97580a0181182441a046b19861a503a05c03ac75d2ba170ae05beb7960a9f5905d92f164592160470560966b81b03406609c2a9864985744581111ea84caaa6594b1444b23118044002eb018078ada4e0986bd852601141e43d43210a1f4c08550009f02e89204e0012c8085beb78bf023000ba97580a0c81980b04609075c0c0005d4bad479d1088e200e8075c2b816fade0d0058002ea5d60280609300806974ae85ceb85702c15c4a5d4f80d0c619433825088120248182c8a000f8612cc620c484e10e6c01398c060a080f38001a001752eb01403006ac6618118242c72d60597781534ab202c08e0ac12d649ae06c0d0198553045f9718610c41c0c2a804f60780887d2b4a99651c31020e43b1af6804ec4117568608c7e8fe5247d03f8d8106220618c53fe8288980d00083d0a0ee110000860e94128506188300002841891,
  0x5bc0080084f2ae96803038000ba806047038b780100100a13dc3a6900c070002eb070bcc2080903e08174ae85ceb857016671816c2f01c03609c288332ce1340e0005d6028060055d0b9d70ae02ae554aa25303a0f4190642985892b1d405c0783b85f2b065c108852cc9f02f041000030038052ae0140000c5b001001b6c52001c27838000028060630ca6ec1a0000141ec309e55207500f06b52a0cc000300626bc138005d40280601634a05412847046188088274909300981e010ba5742e75c0b7d6f3892aa5502081d064085c615805c058002eb02224c0226201207d74ae85ceb857004104e0000500c4f6a0033023000ba80500c08812408a800c8198dd816000028338620c0108088005d403023048094694078005d40280600f58c0901c00d52219c31060030045478160849f4220474900740b8075d2ba170ae05beb78bb17408212c2882304e0d01882e2c45780f00d000bac1198330c1dd851dc,
  0x2c9083e0610c40214881f03a05c038135d2ba17008671853c0f03e81c54c378300100013481e010e2574808000b840980930a04c0000a018b6002248010015489856c81980b0005d4bac0500c58c0980682805403c0b0450220d01c01c044bcc02ae75c2b81cf1644a6550aa81d08e1901903e07ae292d1c805c0783baf432e6512d8210fc0c12e40e4f4200068005d4028062d80d8b18018284b4190331bb044001752eb0140300216558c0800481f56eba5742e75c2b80b32b8080e30b204e0bc11c3d81c036184281e5390a40ea1670e21c82f86b552135be9e03761087a8d457210c838e302042c189612be4101f0300745594ab4d20a089e726f03800006041066890188a51464d42b22a2ac4481910569a4a51d23815a484a3230062000061020ae1541f29428e521a403239872c708560008d11b9210aa00119a3216107429800602fcc9d09f3d2108000d21a6fcd760a00820002003d2ac1000000c,
  0x5c00642f964080138dd9c60361bc3b85106059d4104d00e0017500a0180340100e52219c310110c01f02428b5b000dc401800e614038005d4bac0500c01a008022c647ea30120610c406974ae85ceb857016408c11d21a8003e0a4b303409c7500d83b3ca1ac288302cea082680e000ba97580a018034220450040580400e5221883028c368b6001b8803061403802000ba97580a018034022c65181843100e4f61cc0a81a026ba5742e75c00500b82904611cb584b03890c0f81d0d02180f02204eee8a980e000034263460e81481840139461c3c0220000342c03f06eee8a904c03e0741688603c070002eb01a1b4a780f6d65252182e03e0744306803d0380d9e50961e13f1840e405c002ea58c0901580e058b80070005d40280600d04a19c4bac6056a44238045001f0308160000280600d5bc24c00a9171019c31060368020002ea018c4d6304608e0a01501504a0216f002002920010005d60280600d,
  0x2c8be82381d03c9f4318355f663c380840d2958c88367b4084a88392a6040002ea01a008362c6052dac01803000ba97580a018034012c656e0a0152b86d60d0058045185951f86103e080049d4032ba5742e75c2b802faa90bc16c201645f453cdd81b0de794e302e07c144180780e41c5a427c2ce780a9b4509a1080f0f520a348810d42d4ae421907020049121352682942abce290bc8058005d4bac0500c01a00801af358ca311f80556e18574ae85ceb85702b83a8e78b21554a65502faa903a0b81f03d4ac1dc3907101c03cb41965205a9cf8540b87840d86f4cefb03f3456060c06a8f51a4408d1ab908641c058101ce04809a24154f39789222508d40580026a4d02a94729050d168ee1da8a51391514c404298130000300680203c1d52d86f06003c0000d07e9f02f00e0000096c00300a5a4018005d4bac0500c01a00803ac60540a1b580f0220d1488045185951f86101207c101d45d2ba173ae1,
  0x17500c00600423048094c4c04001000ba80600d00400c0880458cb784982a050005b59570680140304f4d2004002ea5d60280600d00400c17ac65bc24c120014ae17c330653a8125b5a420521b0020005d4bac0680200eb1825011016664120030085940481f5d2ba173ae15c0064b205e0b6dec0d9a20a2134b3803000bac0500c01a00801a8c2ca1840836b068014ea27d5d2ba173ae15c017df09544a65540901d0780b93f00e026078078750f279401800004fb0b505c0260003486e32c65c0f012000ba97580a018034012c60521a92d2e95d0b9d70ae0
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro a hF hU
  have h0 : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl := by simp
  have hb0 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 72) (baseMask := 0xb8930000000000010000000000000000d892c8920000d89218930000000000001892000000010000189200000000000100000000f892a89a0000000000001dd2d89a189200000000189200000000001218920001f892b892000000000000ff36acb04a0263503fffff0a7fa0180000edf0a33c07e4d00fbf9aaf6980de00fff0119c21f1100fe62abb76d7ffff3013bfeb577cbdf77e7f67ffbcd90ffdf8dffdfffffffefff7ff000f6df9feddbc000fffffe7ffbb00093ffdc00da0f22fcef20f2202000a7dfdfbffff00076ef67ff6a7000ffffee3ffff0000c9fd910c71e700829fd970c63f7007a04ffcef9819a4eb64ffee79019fde060ec0879e79ffe06c64da79661ffdee01c0bf180040ffecbdca790007eeee8eece780007e3ff2ffd37f7a00179fbdffdbb7df4d9ffaa25600d8ff7dbd7dffeb0ce0df7bc70095f3e5fffbdf0f9ffffeff7bf72ec5ff) (importMask := 0x0)
    (exports := exports0) (chunks := stream0) hF hU h0 (by decide +kernel)
  have h1 := append_valid h0 hb0
  have hb1 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 70) (baseMask := 0x1893000000000001000000000000000008925892d89200001893000000000000189200000001000018920000000000010000a8921892d89200000000000000521892189218920000d8920000000000000000000108921892000000000000ff540790008440031effbf9a7382000000eb8ca6738f78d00ff88af7e8800000fdf4319c07a0000d42400a0210bff56f269766ff441fffffffffffc7d99ffdffddfdfffffffffff5b5000bbffdfffdbd000f7ed8d7f000000bbffdc00000e36fcae215800000002579dadfff204f3ff9fffeb7000feefbfa52010000497d858073e600979f3df097dff006340e52f69819a4e3e0eeaf60018f503e0052a79e799762e06e4e61e79b79028fad8918004c9cacf1ba998005cdc0ceecec80007c1862ef703f0a0097728d7ffd6e00f0bf7f705f818cff71e57dfd7b7ce4ff73870095f320cf73c78f9e3feffffbc764b7fb) (importMask := 0x1f05ffff77fffb8e7bf9abeb7fbdc7ffa518037d4900184180ff7f7dbc37aa0836491860f48d13d845100)
    (exports := exports1) (chunks := stream1) hF hU h1 (by decide +kernel)
  have h2 := append_valid h1 hb1
  have hb2 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 72) (baseMask := 0xd893d892000000010000000000000000d8920000d892d892b893f89b00000000b892c892c89300000000000000000001b892a8921892f89a000000000000105218920000c892d8921892189a00000000089200010892d892000000000000ff9e0d7051046067bbfebf9b6742381000e3eb9e77a76ff00fff9333e5804000ff8061984727200100b0404040fff146b69fffd7587fff7fefff9fffffefffbfadffffffffffffffff000eb56d5fffef000fff77fae090000fffffdf0800f36fdfe79feb5a000cfcfdeebdfe200d3fbffadfff000feefabf9e9400004927a68779e78017b7ddf3ff3ff807b44eeff29801a4efeceefef98187d6060a27c79e79b72000ee8e69c69bff00cfbded166048a76cc9fad96607ef788eecff84007ea8cbfefb994e008fa3e47dfbfe60acffef8f1ed114fffdfffdffff2ce4ff7bc70095f36cbf73dfffdef7eeffffcf4eb3fd) (importMask := 0x3fffffffdffebbeafbee4995ffc62e56f7acb1b7bba53be82bd1cbf12c465760ce460d21ef149901d72c126aa0bd8fc310062290d45904002c83c5d38040fe1ffdfbf793688157c1d365)
    (exports := exports2) (chunks := stream2) hF hU h2 (by decide +kernel)
  have h3 := append_valid h2 hb2
  have hb3 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 71) (baseMask := 0x295da9f0295029da893000100010000029402940294029cb893b89b029400000294e892000100001a96000002940001029402940294b89202940000029c105200000000029400001a96189a1a9c0000029402950294e892000000000000ffbe05b43809000282df7f28e3097bd700fbf38e7fa1cdf00fffd66798008000fff5008c60d620014882092000fff4470e0633578415f7feefe7ff84f805b9f8defef7fff63fffffff000eaceffebd7f000d3f59af4be6000d6dfff8cdf6e30eddefbfbfff000ffdfde02ffdfffffffeffffff000ffffeaa16ff000011756000738600113fd01087bae0059e83795e000040de08aecfe80107d202ca055f9e69dfe040660e60048ffc040686828e7182606c217a99e709fe000c84a784009fa092e2c5080a0032e19dcfda7e5086ff1bc00231d1fffdffffff7ee8e4ff7bc70095f3e7ff7bff8e9fffff976bcf0e807d) (importMask := 0x3ffffffbefe8104fe7fbdf80d8e5dd880aa7f0786e2880017eabbc40311c504049edf984013e6b8036ca7fc15acad7c5c8e6ce0bbc7f1fcbdc044006040122e214c100682a4a0000fc810c60c238849f172cd024cabfe3b045e103ea319afbdef5968d7824)
    (exports := exports3) (chunks := stream3) hF hU h3 (by decide +kernel)
  have h4 := append_valid h3 hb3
  have hb4 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 65) (baseMask := 0x891d89ada921893189a000000010000d89a58920000d892b893b89a189a00001890d89ad8930000d892000000000001da980000b89a189a0000000000001052d8920000000000001892189218920000c8980001b89a0000000000000000ff10143510817002a7f03800a629f79f00fff0a0202000000fff0a030c000000fff1101920080000000d012008bfd4868380523b02cfffffff7fffbff79ff7fffffdffffffffffffff0000af99ffffff0006ff82eb66b0000c3d5debfdff080cb59dfff7ff00018cec5000000009c4e6540200000bcaee700000000171e57a8241c00083bffd219f9ff00fe4cded08880000ff8ceecf380007dbeece17dd8e79f8eea0ee4f70610ff0000400861a61800040204861a6197000000486186197012612b00810001bb7fd3cfffec0edbb7bbf829180ff78b7fffdff39e4ff7bc70095f3f7ff7bff1e97ff000163c70e143f) (importMask := 0x3fff77465a14151e7bdfbf866dbcf91f5fca011031bd110066faaf5a840021262a0a100110a0c01806802330002492000000000a16e140780100000804028488004000000053082000a0082000000ca80900611004020200c000900240c8420bc0108000008e0588040100443c964942080070a00c08017a2109242808000202325)
    (exports := exports4) (chunks := stream4) hF hU h4 (by decide +kernel)
  have h5 := append_valid h4 hb4
  have hb5 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 90) (baseMask := 0x893d89a001200011892000018930000d89a589200000000b893f89ba89200000002a89a0003000018920000189200010012a8920012a89a0000000000001052d8920000000018921892d89a189a0000000a18930002a89a000000000000ffb42eb1118430c9313e38282578b3df00fff1b7feb8a0000fffda7fe8900000fff5031c21a0000d0320050000fef00b6a1c7c570387eff7f7ffffa68bf9fd6ffffff5f7f6ffbff7ff000a90edffffff000b61cd7f7feb000ea5fd7f7dfff80ebdbdff7fff000ffffffa2000000ffff7cde200000ffffaea92010001097d2e727bd580079f7962dfbd7805becfb7ff180180e504eece790087d8248a9f7d9e79efe088eece61850ff6060690e29679822060610679e799760606c0e78639170658dfad87220015a5a37bf7e7686cba1d040c81047ffdfeffff7fbce4ff7bc70095f3e4ff7fff4fdfff993563cf0e957f) (importMask := 0x7fefe15bfffdbebadfd1bfdefa68ff57fff9effffffdffe4f2cbffedeff2e3ac640a7fbf677319affe0797ff9ce7aedf5db1fffc00a42e61036efb01368e0ffce5209080a888043f8782400ee64340a140000600503c400008100800c018048088686030a28c21e960610047c75608ca40100c618833008ef0000001c850800c0310c592d32b7e48087068460ec72a23c968340ed00002610)
    (exports := exports5) (chunks := stream5) hF hU h5 (by decide +kernel)
  have h6 := append_valid h5 hb5
  have hb6 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 77) (baseMask := 0x893000000000001c892000000010000089200000000c89a18930000b89a00001892000000010000d89200001892000100120000a89200000000000000001052189200000000189200120000189200000002000018920000000000000000ff14d6b311002003033ef88a6f6880c400f9d8ab3f8ff0000fc798f7a8800000fff0311c07a0000682f0040000ffb4480f283e5f0607ff3fefff955f7b9e1d8f8d3cdff5befdffcfff000bb5ed5eddfe0007faf7fbf46a000bbffde00de0f2bda6fc7adffd000fbbfdf5f000002f6ffafff202000f7ffefdf00000000135600e79e600131bf129e7bff00900cfbdbf1801c0fc04eeca18009fde0e4a3af59e79ff2020c6ce69870ff43a0676f098090042e0632759819b163e06e4f60019b57358fd6d074a001ffdad3df76face0fa70922e814c7f75bf7fffffbfe4ff7bc70095f3acff7bcf1f9fdf7eaf73bf8b95f7) (importMask := 0x1fffdfffffeff7dfd7ffffbbfffffdf80105eb4d44143cdff3fd0c1dfd5eda8004699200c02c400204aee00084942222542fb8f35f4f83f1a033bcdedca110a80a6ea04002526230264440030841820140695e1fbf8fe799feffdfc70056c090c040404083c0080601b0848d00a24007808e03c1285128930010061fedfe8c480008e6128818280609400436074e44f9c1373140a4b36480c51381e0e957baf88ec3c5fa22122aee)
    (exports := exports6) (chunks := stream6) hF hU h6 (by decide +kernel)
  have h7 := append_valid h6 hb6
  have hb7 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 330) (fuel := 77) (baseMask := 0x10001000114950001000100010052000200000000000000010001b89a02920000000000000000000000000002029300000000049ca8920000000000001052189200000000000000000000d89a195200000000049cac9e000000000000ff260100000000000b2ffd486901905000b7948a0005f010034d040304002000fdd400a005d010000000002040ffd00000801419000153c3e66a58d7ad0b22a92ec1a3404096607ce8000e056b0efac2000180066000000007defe702222c01665ef1f268a00020be9f47fef000c2508fff6a70003dedbb2d23700000000000419050010919010df8c61f44043a38a000180de40026e28010fd0060402161e61df0000008861061bf10000e0e008000052730220098099353b0260e30010b7000810042800009408082ca430c060045a10018000ef73ffffffffff84797bc70015f380a733878e9ffffb1ff7870095ff) (importMask := 0xffffffffffffffffffffffffffe0002800033028b0a81500dd906662a0000003010464240780100e040034008008081202400400020400e00000100222680d92f665500135dfb40085e80400880ea8a00002532300200100020c01020008086dea51090400050080c01004501000001000844800100020000402220000a0000411280a4a11001816041420010608000210000029008008041005800a8020000020058130c081808800a082000082835841b5852a00)
    (exports := exports7) (chunks := stream7) hF hU h7 (by decide +kernel)
  obtain ⟨_, ⟨v, hv⟩⟩ := hb7 (0, 0) (by decide +kernel)
  simpa using hv
