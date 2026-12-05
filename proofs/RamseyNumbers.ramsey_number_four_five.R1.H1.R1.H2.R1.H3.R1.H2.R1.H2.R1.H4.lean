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
private def decodeClause : Nat → Nat → Nat → Nat × Nat
  | 0, _, _ => (0, 0)
  | fuel + 1, bits, signs =>
      if bits == 0 then (0, 0)
      else if bits % 2 == 0 then
        let (p, n) := decodeClause fuel (bits / 2) signs
        (2 * p, 2 * n)
      else
        let (p, n) := decodeClause fuel (bits / 2) (signs / 2)
        if signs % 2 == 0 then (2 * p + 1, 2 * n) else (2 * p, 2 * n + 1)
private def tokenTable : Nat := 0xa25e18004000180093a0180090411800a09e1800906e1800a3cf180090801800900618004000180090171800907918008516180083611800a106180090701800a0a018004000180090081800844a1800a09a1800904f180092671800906418009371180040001800a07a18008362180090371800906b180083a6180094191800a05d180040001800a094180090401800902c1800906818009052180083251800a086180040001800905e1800847b180090391800905818009043180094181800a08a180040001800904418009081180090141800906a18009038180083321800936d1800400018009016180090501800a20d180084b21800a2591800905f1800936e180040001800a2681800800b1800a0351800a33018009001180090571800a09b180040001800a07818009047180090071800902a180090311800908218008386180040001800940d1800900e1800a00a1800902e1800a1321800905a18009027180040001800802918009042180084b4180083d31800901c1800932618009004180040001800802218009054180090121800a0d2180090611800902318008024180040001800a075180090671800932b180080091800a0c718009091180093a7180040001800a1c7180091dc1800932a18009084180083ba180083d41800940c18004000180090211800901d1800903f18008020180090691800905b1800a046180040001800903318009056180093701800a12f1800905c1800903c1800a0a7180040001800939f1800906218008516180083611800904c1800908d180094b3180040001800a0bc1800844a1800900c180090251800a340180090191800901e1800400018009030180083621800901518009281180083a6180094641800902d180040001800a077180090591800a0a61800a09c1800a1d518008325180093bb180040001800906f1800847b1800a09f1800905118009005180090101800a087180040001800a0a41800904a1800a076180090661800900d180083321800a07e180040001800a1c1180093811800947c180084b21800903b1800906c1800902818004000180090181800800b1800a0361800a0d518009003180090451800a090180040001800903e18009055180090111800903a1800a20c1800906318008386180040001800a098180090ac180090131800901a1800901b180090721800944b18004000180080291800903d180084b4180083d318009074180090341800a09918004000180080221800906d180093871800a1c218009065180090a218008024180040001800900f180090881800a1dd180080091800a1c31800905318009002180040001800a0a3180090321800a09d1800902b180083ba180083d41800901f180040001800904b180093821800a07b1800802018009026180094661800a07118004000180093a0180090411800a08b1800906e1800a0f8180090801800900618004000180090171800907918008516180083611800a0e5180090701800a04d18004000180090081800844a1800a3981800904f180092671800906418009371180040001800a14c18008362180090371800906b180083a6180094191800a049180040001800a118180090401800902c1800906818009052180083251800a350180040001800905e1800847b180090391800905818009043180094181800a089180040001800904418009081180090141800906a18009038180083321800936d1800400018009016180090501800a1d8180084b21800a13a1800905f1800936e180040001800a0851800800b1800a07c1800a1e018009001180090571800a02f180040001800a10a18009047180090071800902a180090311800908218008386180040001800940d1800900e1800a08f1800902e1800a1241800905a18009027180040001800802918009042180084b4180083d31800901c1800932618009004180040001800802218009054180090121800a1c8180090611800902318008024180040001800a17a180090671800932b180080091800a04818009091180093a7180040001800a0af180091dc1800932a18009084180083ba180083d41800940c18004000180090211800901d1800903f18008020180090691800905b1800a060180040001800903318009056180093701800a46f1800905c1800903c1800a0bb180040001800939f1800906218008516180083611800904c1800908d180094b3180040001800a34f1800844a1800900c180090251800a0d4180090191800901e1800400018009030180083621800901518009281180083a6180094641800902d180040001800a08c180090591800a1ec1800a0ba1800a11b18008325180093bb180040001800906f1800847b1800a0961800905118009005180090101800a097180040001800a1541800904a1800a07f180090661800900d180083321800a083180040001800a1a8180093811800947c180084b21800903b1800906c1800902818004000180090181800800b1800a0731800a25818009003180090451800a07d180040001800903e18009055180090111800903a1800a1f51800906318008386180040001800a04e180090ac180090131800901a1800901b180090721800944b18004000180080291800903d180084b4180083d318009074180090341800a09318004000180080221800906d180093871800a15e18009065180090a218008024180040001800900f180090881800a2d0180080091800a1251800905318009002180040001800a168180090321800a1f41800902b180083ba180083d41800901f180040001800904b180093821800a0951800802018009026180094661800
private def decodeToken (packed : Nat) : Nat × Nat :=
  let entry := (tokenTable >>> ((packed &&& 1023) * 16)) &&& 65535
  let token := entry &&& 4095
  let rest := packed >>> (entry >>> 12)
  if token == 2048 then (rest &&& 2047, rest >>> 11) else (token, rest)

private def decodeChunk (width : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, raw =>
      let (token, rest) := decodeToken raw
      token ||| (decodeChunk width n rest <<< width)


private def stream0_0 : List Nat := [
0xe4c0944f85563972c1dd1b91b0bb1cb346e75959cffde8171063e2d149099aa44087cd91651e05da72cd5f72abfb0838f41cb103546c610d5f1b9b21b55ff363c0c20511dd1e0bb1ff7123b451b086af8ddad2fe4408dc5d8816106087d82864fe984357c6f59dfd028d0e55abf7f46c4762ca728d5f1b82d337f478476fabfe815ecf88f8146e4dabe74c740e457f19a4802d1d91b0b29c9357c6e74c7417f199d40f01b541d1d91b077722d5f1b9531555fd1b9c8357d24124b72e3dabe9406d0939b971cd66c7180d5c635039078881f37fa133511bd7a72ac39e819d03b4a90a696916934ad88b1ae1c6b59a8e98e2e2ce31abe372a6bfa372351fee2dac08c3537714d5f1bdfd1a11b83570ad2a072d691c1b5c19bb9bbb5c29b31b337ea813e0712d32e32632aa7b8869d01db1533846b843653656afdfdb79efcf6e46e4,
0x18817fbd079f37f9bd3af57c6fe9f2c12893a247af7e8f72e20bc46f4c798dfed7af169101112ea39e6b9c20870e84cbf73adcbe2cc11ce35808e8b2fef42671063b9b6b5c1de1201110cfa2d4997c598239a6af8defe8d48ddf575f57c6e928e557f70a0d7ea8d4e59a31191b8e3926af8dd840128930831405a65c99293c2594397283dc46e5ed46e24c21abe3749417c70a4a47fd03f53e251b894cdca9cb8a2d6844059b0418a6af8ddc60128970805a65291ca20695199e3567ef2a66b446e22023ab0af6613e03c85199cc20c532ebf316308d5f1ba4a0be2521c5c61c635c80621d717c61072438a64d91c7984357dcb1ca9241cb984184357c6eebb840251274c333a81e036a7320d47771e05a651d9d7d5f66cbf9c51b127a0ee65abee58e54e5cc2093cebe884e26c86f4e3def70a0d502d68440ddb041882fdcbb57c6e0b,
0x2f645c5b01a019cd1e41e645a1982965ae5a65aa19e72d1706634ef180b2b0575b016af8dc1289738acd03c53ac426f7f85c40de91e2637fb5ec21ac0874074cc7e8944774266a2f4e55873d015b036af8dc128975d1a9ad11b8ed8e9ac2441d146c73860435d260e850c7380f798318803d77357c6ec20e2c09449b43922ee3841d30cfa281c8d8d686ba4c1c881250e01811bbf7b1cc4103b57c6ee001a8ee5104a25250926b6fe7343884766fc73c51b9c3023ad8e48081c81dabe3775c128972c249adcd0e21cf146e70bb8948e505948f0e24bdaee68dd772b360640fa5d08eb104bdf4f710344989db5f7fbe4de977349001e1531e742d1dca2e24bb8bb9abe374a071cdce8cb19ad8b35d441441029b9c39a6b9a39e656e70eb2405d4fdaee2f174577358217e0a83c60d7fbe7de6f5fbd5ff2fd284d7f47a0cee577177350490a9967f30a,
0x7fccdff40b891f128d1bd19e72c8f9c60c5067b57d320b4a27282ca7263a03a619b97abe3704a24790772886a92447c6c87147872e72f147647c1991f68dca58880891051cbd7382967fd02e2475ca3296d1b9d03020cfa2c7428426f4a1102bec798fd8a5b46fb9d1b8f16335b11f16682847dabe3704a25ad11b8880681ce1ab91b1060b19e1e436466638f450a18307994661d4fb29a00cf68dc15f67f88187f1e6d72a3a61e4db0d1f13d66331a0d5f04a24679ca9ff40fd508a272cc66e5ce3c8d82f90749e19ed5f04a24e80e9981067d163a3621441ce03de60c6200f19ed5f1bb8b1b42ee0ce0cc0b239624a1d306a331abee68941f919cd5f1b9ac9209449c425339a28f73a316273c7386ae606e1d040b35fa6b30806a3b945c491e180867d175b9d3ec178a59060860cc3fecbdc68660748670a90a68a5915866342759c5a819c2a0,
0x132bf247da3745c83b9c22b28cf13024d9f00c7fffa5422e0d249a46926f46ed4c8f9e959c5099cf11a4ba2696a26bad2fad300c408ba9e804789a6f1f9e1d0417f5564659cd3e66b633cc4827fc6608054f47cd1bcdc891051b21a99030ab8126cfe8a1ffd96db4cad2b6319d901aec9d4fc0cef91735ce0c48c597ec75c4456d7383163180c98c6af8dd320b04a251e1261771dc6208f892e336436a1e04561cf85168ef0f81ae92bebc90a92321f11f6cfd467d88b5a373c85095220cfda6e448d74d2c8293f26caa9a486d9b63b5e22b68ddce0c48c6015f6193fc41443e3f9fb69ab19cf1b02540e70624b6cb640a549b376ba9f9df40f24a6b2f8b3f831a436b195069a419e02d54fe10d9140bca6b48f8780660e3072a13c823ed1bb6416e44848def7383f2c6d0647da3c0718a3508c6331abe3716046c128940e19819e2a672046e308,
0xb6dabe9f17f34d3989609f13d16cb4aebea811ea559f76552296baaabf5aa3366bc60aa79a766bdccbc13a7c14512e2ba7eead8558584968b61ac1089cd12ae2ccc16bb57c6ff1d557ec1466cd78d12243fecccc0ff0808801580ab08a12416ab4dc0d2d78cbf5afcd1948b57c12890fa3930f9b354a2ca707aaaabf1e63363fa1504e8c5f1b06a44a003683d5aa98fc0f629d04fa9f09f43688c5b3a8de29e230690012b7c6ac0545a376089b9120f52061fc7ab4a88a716a0a7351811887a87ab57d170128951a85c49c50f4316c7caca4f39a88f991c913bdfb33c4aa9a72e617d3da609b52a5281ba45cd1b9da33f1ee1d735fea4b836e287a18b60c9b91235d2061367fe5339c01a21e22c112c13e28727a2897768b9ac192b7c6a1c789a5004fca449fc1f937abe372aa04a251bb57df91f2340ee8f071109b21bd7bc9b49837c1881da71effcb12db47a,
0xe01c40f1316690e69a3aca1791ea710b4d738e0316c7ca9fe9fb35ea344aa8f31a53293632142d80f034e1017c6788c1ab815d0f56b4e72a312041b6fe70069cd21f5ed384db9737f2d9380036d39a574814f828a25c57472ed1fa1f81ec53a5b0df7ad81d40f03840f50a138012c13e37f2a6a1c3f0d5c3d5a2e00d8f50f56b8d37f3967c6284e54b18a85372ac84d28cc13f8bca018398c50b54e95f8d372cd71a72a9b8f61547e0d294e87e9c6b5ce0c398110a18e0f30672adaaafc798f10cd8d68fe13a1538d6af825128e5b325660cf10d713d182027718d21b7e2452303840a17c6b5c4bb8c0fc07ed5cb18a9b846af82512dfc9d4b18698f91369fc82cc1b8c6adb12e0db8012c13e37f28a776e11aa7cb0869b80692c13e27a37f6a3028629012e2306e57af3ee6fcd5f5b204a256daaabf1e633634ea799862d0a07b07e93996db57c12896086301ec1fa4e6,
0x2c229f2c148564b57d477f5ac59247206c9771e73274a1806fe700592d21ac92c968dc56a13968d4d2b59abedf8915f94922c249e18806d1816c8f83bb0fd532dc58c592d7ffa27405f1acd8ff95d7d503ffc4e7b8d6ca35fd56e7f194e30e6737833634efcd3eca9146605659520256065296c7695c2e7aab60a6386bc9b9a5719300bc80bf2914df85642b56032220029cd1ea39dcd8733a3119b1a704f65738428b9eafaac128963860a6bc5b034a7c2601a7f94e648a27ccab7e2780db0f568dd998d90daba2711ea3de3dc3ae67e6bfd4860d92ee34e94dfca7cb044dc847c8dc13f96117a8cf53db6934d4d9d166a8538b585f0524b2493d4d44d21d84d4d74825827c51450eeedd2b54f9609f7748d7105cec5d3d8317a8aa4d9a52c137f0fd3a36afb9a7bdd08cee34e88dfc92093c5583b09a44dab32c647ee35ac192b27a3a269b8729a5967f5cc742d,
0x53e8acd4c44890dabe37498bf8c41620851e1d40b134b10bb1d40e26f86f46c83b5ffdb6574994741f94863789499d872c4d5f1bdfd1e0e26f86f46c83c03b4e3cd91ff9621231121172151ff2011fcb1357c6e990582512930ea11f478418debb8eed5d599d31d64dc89073e19ffbccb9b2316c71e045243e362662b2a55769968aba324b632fc0ae3fabe5d97f4761deb33a640ba86af8dc62012894785dc773a63ac1cf867fef5d837ac6dc41b0078316c74524266a9790b345af43e5eacdd95c693cbf8bf05cc3a49ad1fd5f1b82512d688dc3408d939058f217c24e0e6b4701efc3b99c564bea8189cf711c9ad946ab5fd556b1829af1bf1a26948a5eefca4f57dcc8e80f3086b247b8a35ac6fc48afca4916124f0c40368c0d6df1ac96aff2dfcce8e40db8f39926a0c00ec1a535a8bfcb9968dd967f31040c224c3d5923ae06c9771e73274a1806fe,
0xca0e291a9e831f57caae62de22703e173142834e4145b0744462b3eb897d502a33e2748d38cffde3c8e25193803ce7105d85ce1dc6707d9b916558e7fa794b1e8729a22f51545675c715e906cdb93b560fc0f63a429e13e14b6b7f2c113f14027f356690113b306a2927d5f1b825128f07135836437a83fbd219e6741d160e3b23aef4bcf46eea4744749c533b5b1bc695e6a365047c4106c86a6c31d64304ca052de42a5a809d4013c93ea5b79e94813d2c62a12c84deb51abe3779f6d15a4e8c93722448640c6a64143f84ebf42ccbaf81a50116a1348b78a114013c93ea5b79e94814213d2c814269151143aa7fe9f45bc3b0520508b48d58b505ecb51a400405f1ab03aa6f45838ec8ebb8aea5a3751b283a819d83942c3e1b647a50088918298ec1da6f1f96a2e1d0432b555fb2119b53dd4372f8b3d98e328699d42ca0c1c448c1da37cac6677877ca3,
0xe88e80e938a676b6378d2f6d15a6e4488188287f5f84e861975f034b5d0b128027927d4b7dbd29027a58c542cd458b46ea33a465047c15f6d041b21a990317f55c31d634e4cab296f2152d42d828027927d4b7dbd752e8b5830731f1675cc89e9160d2f87483a01994b3581b21bd31f1707f7bab7a4eb987518add411bd5f1b825129342c081cf346c678c20a99c991bbc33374879eaf8dc12897163685dc35924671298e20589cf373a351b9c35726ac0c821c394a14f2fcb36104d61dca2e248f0c05d119a132147a417f6c39835947491606686887a16791bd5f1bbcd251c58da07917703579e98a1843cf57c6e8da4d0b50b30b224b11f24e3e3c83b96214672f32f87483a01994b3581b21bd31f1707f7bab7a4eb987518add4127ad787646951b373ab694b1c6cfe9f2cec946e287a0c75ac6bcd994b6af8dc1609449d41d730e8e4a3b38ae0fb3,
0x1bf0688ea1c89c21e75568144e6bc5f8d16b883602e731f2bd79fe9e8a484cbd5652aad836332934e3a20f03064ec4ac574aec8decdec39d70ad463acca08dfd4ae8583de6b9458cd2311262a61fac607fac193b12b2ba07e9fca00368335abe1fbeea9dfd3803fd7106c05ce63e54ff4f3445eaaa8f33631a53292150f02d834e101307f1ab80b069b21bd1ac41ee7efb9eaf82512cd87147283ecc54bdeb9c7fa79a2554f10798d291890a96c11bd35cc371846209d0910a879854b5020d92e798cd87407146dae8b8ca02c06005f507d9cdfef5cea79a22f51e23a537f35633f0eb3804dfa2846a8c18d7ce347641397f37f2c129f4df214fe152a9d66a6fd508eb0a13a538037f0a16afa481ad1c024f7bc6030d649d08ce9a83b09ac2c0284d58e942c1ae34c18d58138b068df1b36af7c1f0dcc91bd5f1b9447704a24b12728da3c1c4d90de8d620fef486160,
0x6afbcc128919e567788e8a3fcee4e49e7abe3704a251a0d64938851b280b22379979a0836011e0cf19d753e64abcf58a190a9e33da7787c095164d5f7cae6fe8f48e99979cde1ffbd1bd1b9ce28456d247cde90ff58998f82b4f4129bf472bb9e71e47bd425bbcf57c6e8217f23823c6421d4508af1bf78ee26b6e51e91d32b2dd77f49f324f57c6e7fdfd1d347f9dc9c423828d027a03a8a14d6c6c771e757c6f7f46e46a3ffb7a93798b50b30b25cd039c80678da1770672e7abe3704a252588fae60b8fa4c2362371765cf57c6e09448f276dad11b8be06811b2737338bc9ad1c04dfef21e1c4e7b8a36505ac0fdbf156812ba1a26a269434d557e72cc148a49a9375b05eefcadd2d511439727c25a487f728a2c2536b9e8dd648ea0da8780759c203fd5f04a251ca6f9bf46f07d99b533307e433dc1d67950b28237ef,
0x5bfa5773e629ed2c62cd8898ca9e529abe374a4bf96523c11f68dc773994b6e747c3a0811e55702d80d44d4dd198aea67330328a791e68dc631643bc50f45b21a91f6479abe374941e82240d4ff6b26b8232182d5f1bbafdb6b4bf9d32372355851b0d7074946ecaf9729270b379eaf8dc60861812894a479a4dd767c3a6cad1b0d70749449c2be49e9661121ac92710a3650499d3567e9409d67bdc418e2d8f9bfcde927a3741e6bdaa2d9abe370d4a58a23be8f7247c3a893410e1d271353d018c8f17e56cc84d1a7b571853014c7a2d4ce745a49ac2d858853c5288b0b445ec93d5a470645e2f63025a62c4d5fbfa3d23a65652dabee247417f3d019a3d68f723a847dabe374941e40d489357fb7ab04a27bf79798f41ac928f4711a3dc8ea28d94063410e1f02478bf6c0642f7d3ccd9e7a37508ea26b6363b83a9abe3749470a1e8,
0x83940104b607289d61d3567ef40b8831c5b2ff7c9bd1d06af8dd2908f9ca17bb08b21946af8dfe582512c3d662b2886a7c195a3b12056eeb4122cda2c64481abe8484813bd9529b47b9e1d0417f5505336328f797b60654e810c3ea481aba9fb2ab44d290935d6d48824d1e8955ae98c8d28cc0c088b10387b14e14d14dab7adf49a35324e506302ddbd4d8a729f54e15a95e36fdbf57c6fabefc12899bcff7124741646b868a18cf80ef347b9508acb1b87410c6d7f55f797d21c3524c4c50bc8b0c90ce17fa9eddb202071651346a6414604ab0a5c56040437ca2137eaa72a910120769346a649cb287e5abe6100944b761f936f0f63ddba9b98c5349302352e512204308d300302d2fe552558268300d2022005482fed2b02b24d62b0d7dd94ce0beb46e47c4788da0817b7be6fc6f02a118e6fd29e19e3d6b1d57d2bba2631153cbdb5422b,
0xcbe2cf6608638634559fdea94847c48103ccca2758481abe3738a65709251bbbd757c6e4742f8594858928e4d37a1b65490357c6e0944b5a2373cd320b4a446c23aa3d7bb08d044e2c861818ce7ea31823d43e25fbff379e456e62c675fe9bb5cd88e3106e369619cd44a43aa78c16afeab313164369bd6fb8b3da1a4dfabe3749417c6ed290427140c3fe66c98e2daaffa07ea890f3d5f04a24da126f319c18235924e2146ca1379941d01205ea8f55be8f73c3a0816693d5f1642d6cce5694d59e8fd2d80759efbd757c6e0944a3d68f73c3a0826abfaad6e74d598cf2054253d8dfbeb7d0d477adfd256cd497a82d6fbd12f85e22b6d41073a6898e18f321178acc8af5d710f79d13057466ed486380a471abe0944b2f2381f30ad90ab73d068d3c8e014ad9808c18c2ba3ef41237a08c9315d0809f3bd53a2b7d40e462268,
0x3b4849abe37d2e2f260944ae423d19cd31ab5c788739939248918ab0af8273b44121f6cd55715989f327abf0ddfd3b13b96b412d27a54256486e1bd25225455c3b4d3b23aef49d16f8472bba2d1946af8df5637f96e4d7f3ae7ff6a8f085871dbae118f6af8dc128946e23e3b62405ee671546c3cc3ae3dc67e6b8365b06d449838ce24e1856cde86d95240d7ffea7b847dabe375ee6715bfa361da1ee1d745e72d7fa92f11c6a8701f34ecd0597efb0532419cd5f1ba4d24c6709008f8e2994941e82240d7bf66a7487fd27abe3723e04a25290b285f1251c98168ec65147af7619fa8d1c8f899f30a5d633a249b21b566dae6a867c839dd0508fb46e47456dcabfbd6b73162bcdda61c6be07199b6b9b21926e59c0cebf48365c6ec3047cc7bb35628ce0678c615abedd57f6e66de7b98269892264dcadb57f553164369bdebabe37,
0x665d83047947b87900a63c5c8671e23565fc4182d221a5919b66898610be0a8cab85148b1abec193e5fd3991334a009f95711235f3cd67551031ed5f2001ee1fe04a253707fb57c6e7f86497f6b9221e651e33466464dc98569ac92718489abe372dc8accd7b3cc67ebf9d735ed28d80d9b52fa2ff41e926b349c026a40fb973de2dce1940c68ab3f5198564ca303f7e75993d5f1b8251246993328368388fc9278e8e88ccd34d8c52c698d4789249280afb27abe37d5f977f3ae67f6a8f0859a5b4f1f6e801c7d612240234d32831e726c9ba43ff93d5f1b825128f08d07110ae12dc1ac2021bb1fd0b3a2333a243a2442c634a1246ba56bae419c78993924aca4688a193c0b5364f5a19a43d2849abe1aa4816658c89858dabe3704a251e8df3f2d7256866c8f49221f621237658c920489abf07dcdfd1e90eb57f26994d206938c498,
0x6107f4890de4934de0ab8aad4db9a306ab55933a4f1703a1170694512e28924d6afb3e1b416c7e528121b57c6ebdcce2a5b80944b061d31ee1ef1d735f2364dcaa5b04306ed26140b9ca2f564d30bca7ca818676c6fc9fe47fb335c4707446fe53e5827ce423dc9e8aad53db6aa4a9044c8e1abee943d8498c1825129e08e1abe0944a6a1ad24813644cdd84ed58dfcacc3dd1fcb69e11feb9a2f53a535622f6af9b424e21d1856cfd4647c8b08b8cd876cc731634c9b9794cc2a0781f5172f53129b9550d917357c6ebdcce2a09449ef33f30223635e6e5536a43843afc926923391a9a50590717e5f48b9acf92e613ae458d5f30a04a24da0e211aad36145c30ad1b9c4c291611728f818cc680608f28f2014c78ce608bfcdd8d741afe12241d220c2b57c6e7997f6ba362ff1ae931aafd1a4ced2cd30790436fc45cd5f1b825126d4d73cca3e0761,
0x3d75ee671546c3a66046be3ae3dc21cdcab6906cb60c70cc10e0c28ce0f0505ba12e541dc3b7ab0d189347d7d5f1bb1c12894702923d046c3cc70a351ee1f01c6720b2e4e88363c88ccd654f6ba636f5cd2d5f7afd1c51e739a0f00aa7e4c21bb0d58c11f72ed269628ac92a12a8741c3a890aac9342a9a62debfafabe372d83fc12893a6e890daf8eb9832d20dcdcc29aea720bf5c9bf7b9a22f2e74463247f1e2e5708f60fc29f27113e38757dbf95594f9268970699c2924a245582a8a94ab03a0e1d34c2f6afafebed84590a4b57c6e09449e62361a5df40a5f46bc35c5f01e01e2486b4a0cb80b60ff3a6e890c9b3ae64006cce8bd699c039a0c941d3b8fe8971269449248553d722617a09d561521bf8b553e5645682081242f06aa6a8292f5f4bc12b2f25982f0d5966aa2fc2fcd58455654d3bb57c6ede8da0696ab1db3812893cc3dc3e06cc2e4e88368cdf9,
0x9ad1feecd731af16f0d528b3f83c9d90a0aa69cb08aecae80d8c51a32d775e8c43f44983d8a84aeda4ec4acc1a8a13b6aba2a32c269e22ba2a30363145984ee108c5caaedabe5b04640944adb0366383f44983d89d4ae9aa8c0d9668c413aa96b803a537f2a368de23b4dc4075b2a95b1d2bd3582cda13bb4e0173a0fb3a79fd6f28b6bc3440585f5e85469495a57a37509b56366b83fbe355acbfd1c36734936845ed5f04a24cb97a8e024e69839ae1b41c52b2322d85b606cc715324c1ec4ea4af57d549559bfafe41069a7018e6a56e00e94dfc95e8b80c51662c095eba535617968df1b36aa480fabe3704a24a491b0b819f25cc3952eeaccf81c50f29138865b0c7f7d55873399b53dae9df34d166b91abc475922ad290c4da3959cf10b352870046201ecfa373d0509b51ad0ea92701ef8d56b2ff2e0d5f04a251608f99b0ed9c2e21ef,
0x944a700b06af8dc12893b666cb3af7338a96e1e62361d322f277238257ef88ed33805ce1d6cac1f674f36834438d54798f10d290a12181b1605b21f81ec1fa4e0b3e8b80c51665b043160160d31c546486d5f2d823204a24c707e07b07e9380c734bc91ab56512b9b954cc18e8d44be54bb96b9a8965ad290cb19f95f25ee34a57abeb180944adb23910d633480be350e50c1bc596dd99e25557f37336354a2d6d8d28fe5b043e54621fa24c1ec54258cd1b99b2c63233631fd0ebf2915c3f5e8d43ac32d1a9a6ff4d5cc91ab57d648128938a3516c18524b1668d5a3736a1d61e058c58cd42872a0c829832ca6afcdcae5504a24d29b18cc0bff2c7c5b5132375e8e5ca0da6b24f0ec2c969b41c56326e5533063abb2c22c66b952140f32c66af8de6e5504a24d28cd8cc0bca67f91f8362e0d6c8e445059baa10d6d961357d279240b085fb947623f,
0x6afa9f5fc9609f14513b070207d5f1b82512d688dd03b86ceffbae575f540ba444ebd96e4cd1b2b39c82d2b2eecab602273517beaabffdff2334a14708d5300d367d3365f2a79a57b866b57c6e09449b51b2284e266c69c3cd4f3fa141980b014c668ff11c868956695225ee4d42cc8a1d512d13e1cb8b08d328afdd4dbf7dd98d15166b8e843348c4335abe0944a56874700d6def5fd555186d8fb8d38cd9576547261d0a058118be359827a27c5004af57d47afe69a702cc6af8dc128915a84e6a361e35559a50991492fa6e531601dc5c63244c0fca4515917f27c1a636c9cc9e04f836dabe8e0713eebfaad1c951b57c6e09449b51b2284e295fbcfb9568e4c3aa32143040f3257a379b954d28a62c08188c56525660d94954078151b4e6700b9d4f32e344aa8f31a53292140b00f0256404c1aa8257abe9f17f34d1313995409612bd5f1fa1f81ec,
0x24c3942d168dd3b9179c28286753bb54a66348706250b70eaf6524b3daffa07ea7c4b35aaa0778e136470eafc1c1289380f7a9145633ebf458e8ccd65f9a7af835d1a55434e88ff3e23ecf4a9168dcda8da1c27170e9e41e8144ef357edb04a25b017d9c40e01738d21c3b3a79724557aa33d13a64663fe4e324c6c7c1e906d9d1558c21bb0d58c10550bb2b258a70e93f24d0c96fbccea44e84bbdb7ae20b9c700690d80c7a79ff663cd555eaa08f0387bf3fcef0f818dbd20d9b67d927ad4c21bb0d58c10551f72ecac9269619628649c3a9509543a02a9abe2a97fb6d6694006c86995414fab52324ec5445342ca20853cad749f096154166b57c6c86c069afe9d8361aa64a60514a01abf6904a24e98e89830eb87728fa41be536e4ee12d850063a1ec3081fa2324ea4ac1c01d054070eb7f7ee364360a00a01a9f8a64515fbec0e3d82a8d58324e1,
0x7459e0ad48cfd5f1bafefe8ec3baee74ccf4d65df9ff4f3fa2a21b2ff354d4b46e9dc8bc8e18db357bca31ab371a5c3abe3745859a3bc04a25c28f5595cbc7468ec6ac6d46a43baee673a633c710348efcff5a263d556990f1150b929f656bac9718f025756757c6e415a4ac9bd1b23581be7bcce4963a2b1c41a614d325ebfc3c0944930e5159d5f1badc12772488d7c710730bc1598a9c4cebfadef58c9a6744bce997f8ff1984a2498728aceaf8dc128936a36838a3b0eebb9d32d577e7f99cdc1c6330944930e50b71a714690e3aaafd7a90f29eb55aa44d7def719a435d5557f4f43c5a6d5a45a65a4d1b99d20a14e776a98921c10483acd46c851fcc65afba2b4dabe375a2dcfe4e01af8e48e31783de678a9c57f5bdeb1934c40c2fe8aff3390f10f0036e3c930ddad26af8dcda8da2fe714761dc791acbbf3fe9ec6d65c91e04a2,
0x35c78b36875695fdeb5bd3cfe7506b8d786d07f86987faefe9300698938c918433d5589f06215708bd5f04a2524919835226232e893413e12c28a0e027666a3dcc5300d67fc6400ac84d1abea4d7fcd53999fabfa99a90251252519acb3cbb89730b3f951bcf80f39872d8f799d6526ed744d08ec600628d44f95c884e72b3ba516cde0c5357ce3694a06a25c9806afbbe6904a25179a88d728bfce94da0d911c89a07b15324c542268d744462268d40b8977e51acf53d5f1b9a902513193d0508adc26d48f5a3dcfe71be1d043debfaa916cf6b066e9899219c02d3cfed48bfcc805c9b5a65773a63fd8e0f80c501b49c4d617223218c30040e2b0d4c8289a14b95606f88094419fbdf944e98d4b46e458eebb9d335e3121ff7fd3cfec70c34bfcd522f57cf9affe94766bcbfc8bd5f1b9a92fe3522e23bfdfe1f47a66a6b0d2946631932440c,
0x6e736b7c6d4d78d763b0f30b03d3a357c12894763d25ce95158d90df0826f471137dca659a92b8b192613287688bd1b93e0eebb9e419ccf0d217e698c4965c96b9b5637a327cd5f04a251d8f4973a545636437c37a209c44df72674c9e425716324c2650ed13e6af8dd1793b88295c45aa63baeecd4d64ce97fe6e9e695e4672696bd6620daff24f0e71732692a7abe3704a26e7ca7a48ac6c86b0d60cd46f5372ac1d8fd142c2c64503be29fa5030ad9a0acac9cd75f434b4d7e53287693999e4f84f4a9aae29527448553d202f8c8018b9a8d629e2736da4e27107a5a7a43b9e433511645eafa73025126b06f4cd48ac6c867e8cde0e7a47dcce085858de9fc95b3412392650ec0ed28a33fe3200504cd46b14f0f4b49f09e95355e514d5f1b91609449e91f735fd26d51ac1eff4724e6d1b9fd96620818698534aed2f83a6398d1b99c0738038a3485ce,
0x264e21e757c6e6971e37c2c64941867943a2ec27e272250202628d6046a88ab4aa9efbceb3d5009e89fb49f8948a2141894b6074f9df2936af8dc12894a24721864a6dc9b52411b235f367186a8e31922b633a4145da9dcadb52b8ad97f7a966698610ab4aacab94d95b6a2f27713e2933353591e972a572599d13e6af8dc66459df1e953e8ac6c8908d6137839a58e894d051aae61a62f84c52cc534a8288583c492458c46444cb604d08907684f4a0ca4dabecd17f83a39117a4f833819e433b19c9f34efa9f6c03393e1e918a2423581a58ebe04f9abe3704a251cb670735c372a2d208da0d91ae4f867482867d3b93e6a5715b2fef534c5f031e30819244c55c27cd5f54c128947a22c9f0775dd41172f1d19ab2a7a3720d8d410d90df19ab73f96b9c42f0266b75fe504d3d24e8504d659fec687963d1ba742f22feab5b9a621e2ff595af929d1a37,
0xbe143d1bbcf45752bd0c57e9f7cde8d90c510e90438747caaa0632153de75c3efe9e91bd22b19e6e573146424102a95f46ef343f49f30adc26f46c862907410e1d1f2aa818c854f79d38dff6936ea2d04373c3d557ec8466d4f70e8ddc26f46c90759c50b643491a5aea86485eb310a7a082e26948b93012f877287a71bfed26dcd78821075ff0ee1d3bc70a86b3a7a46ecd7c8ac6293733b5d1f33201a7d295cd78804c779d5faca8d1627eb34a446a47305c87faa74797629307c775dde5260b29288f499a9322d9c407f57d3b99d2fe8c9b379d5f27c04a252603ef2215ca3a07f57d28afe30c8e494da3789b21aa66de75b01e4f20ce1f3d248466a71a64e203fabe37e54a2bf91d39423c32c2ec19d587de1f2f4b5264320fe8dc35199df16415b1e922b48b581be2424dd8e63cd744a34c3049897b7620a2fa166f2e3,
0xdcf0f555f9a719b35e25d950ab24a6d4cd903c03ac93059059a6c26b16911c6da4c508bb57c6e7a48ac7446f86f46c937e899d8c9850c52168207106606949998979bc3646e4780b192606b357c6e0944a3d69572820311ac2f6468efce813231d5f1b9446b012894ca3d1b411e6e7875fd5477056a13e66c8f4cc48e06b34cd990a9e3b9a37709bb1b221d70e35955f49f323e0ad03190a9e359a820b38bf50b241e13efa2d48359a37bfdc31aa85c3abe3704a24f49159af8e226e994ae468a5d900ae31d5f1ba2f277025128d05179d5f96c39f050c57ef9bc18a1b21bd6e50411f38768440c6a66c8aaafcd27fa7e54759af34e4302c64cab296916f1752152d82640c327d13d1483962c80c7dfdf8c801cb13c89e861b46f69bfce28207391a9b46e475b87aaafd7a0cd92e9e58c660990994d52d26a6f7f4f48de8d90cf07314e1da110417e69,
0xe71be12222f41d1a0d60dd9051031a98a2554aeb291e1633a72be59d221635b19d7e45c6f0664be072432c6908f231722324be4902d21d822851475467ba745882720008f4ba862865935865b53e93c88008034d08d30ce97ea9e8dd1793ba0e6f448495c5523ccad499141a98a6479a3723c5e06be5ff44d310b0a60ad90d764e6523391e68dc8bb4ad34673491e46be96bb5b3272fcd31022ca479a3733a4144026a92168dcaad3495c6936e355fb1dae684800c9d6523cd5f1b82513ef8d62342653b85b38823846fcbd5d67efef7e740471a8d97b208237b5de562c8359abfef8c7cbd5b0f59944f806b1722123a724c8cb3125bdfd5f1bb7d0d60ac8b9041be08e1bd8df0d908f373c3d557e69c66c9765a7a1514da99b20780759260b30b32c672dc71358b486b357c8e8de0623234cb8e24b16611e6afa5324c16611d6af8dc6fd5dfe7139c368,
0xadb23dca1d11d16f6b97c395b6afa4c24b646549a59ef69ac5a4e5eaf8defe8d0358520b91094b11d646e4892c598521a375ce376c6ce02d37f9c5078da2cbb943ac923a1e0290d45e4ee37a38038c1cda0a2357c6e7a46906c86f531d1a2f085b20df0e207808b92987889fb57c6e0944a3c0debb8ee8d09dc2e44a03104f5df9a9567e11ca292133566ed7a1f3641a2595423c03acbb5926f9554ae6db189f1e3a365a250d5ea6c07197426b13e6af8dc9cafea13da36ac6fe3a316447a27ad3d018c724e5a3733c348b1d556aa62878d914f1e0250244719fe1b435d02a0fbfc9acd9692a4a1abe3704a25d23baee37a341d61eb16e9dddfa8423250248b6e33681726ba1e03282a4419fb34b604a81498ce8f4a08e9d38c3881e04c8b91286fae6e62c11eafa5124c1650b96b8c926e1efeaf8dc1289478f7d467a4a9a2b1b214e6ed90d7
]

private def stream0_1 : List Nat := [
0x22c2271a6a58a41f187f6cebf5bd96c734633998154c4aa77123d0b3ea4e0f6774ad654ee247a167d2dc8acce4281fa95d3ae95d4fac08c405590e90d3e721712b3b3659f4b722b335721e47de429fc4a953aa42a71564874eda27fae4f57c6e09449b51b41b224f26e92dc8accd423c82b869d99b826a036d6c8e55521b102a324f56f17329e0f3304282a8ae68dcc58d31668aa5343840cb2ba75c48b83d7c9ebe6435672dc8accd5c9f71f290a7f1402dd10c0f72a424f5c48f40b80ce62c95c119910f60f710c2a459f46e03b883601bb2e71c031c869f3a7e6e0e688ccd5598e54fe87b8861521f75622dc15c7126424a85121e224ceed309581bb0feaf8dc1289b9a4f27670fba7df3f7106392813f1441482645b3682a42382de7cae50785b1abe92c86c83e03e41d6cca6c23d64647573d1be366f4d80bb03ad7f8b67a4b229f3e04d8,
0x1c432bb363d66a7a9f57c6f7f4684781dfbbdd4cd4967a326c9952e03bca9c788721f72162aa39860c7df52a1521f7512562eec9315813085e9f7d5226bc398f49fe7c153eaf8dc12896b446ec987ea7518e34fc8f91605711b066bdd8549a6f3c645c31e0fe8dd1793b926399d34c617c6edacba2558333de4b86bc1e35406349669a42b9abe3759e04a251b11793b997ef1cce9a630be0bd376d64558971075ca5f966b989a469a9f46ee20b9c700c7a7c1f66689313fa2184b64b81d461197abe094487d473f45859acd47199b1968d8bdd8549867379e322e18f07f51793b9263993ab2dae798955eec2a4c3352851048825665eaf8dcdaa35bfc1cd29a40da32239744867b8cbd1bda78dc0dae79893d5f59e04a259411b11793b83e42c5543c9d1428b3fbd65102844bf053060fe9c02e741e9e3cc68967d0fcea399efb3ca76b95,
0x17cf18d48e9aff196ec81bc51e856b4b2bb02b839f0ad51391eb2291a7df8d329821327e0fd1674570d48f40b3abe37d4d67812894763521bc775dc9c91e8e98ff6ec3e078d4e2b9ef1cc33fbe821631d6e994a1535b7b9e1d358e597e5978c568d3023f5cc20c89f31ee548a9f41b2aab6f73c3a6b2fcb91e36441d6d1badf1b81b510c0f728553f5cc20869f3548b6f46ebb18dad528457346ecd4d6553fbc6987231b3807105d850a1d66d8f4f3486ba636989841fd10c0f725b2a515554fa37674cd9c00e619ce5857131ba6dd95320854ff9a9f41b2aa0fd4ff94d62e478d48857346e6e8a154c8211fae95c644434f998410c0f72a454fa374ee45eeef5359e3528cd4fef6c0c6ce01739c417620fb3a790d31df3659a24c4fe88607b9f77df57ea704a245727534eb329da8dfabcaa392962ca38a2273064043d89e953ea2c104ef1542db15cd6c0380,
0x5fe3279d03ca9de23d695738d9c5285f7d5f1bacf6a77f3528c9e7654ef11eb4ab9c6ce2942e3d5f1bdfd1b11b9679e3abe3704a243efbcfc71b3551bc7bb4784ee1bc775dcca0e98f20b73526ec6b8ad1221be1c6046a99b438d067ecd2c53c0a9320a15023d58cce9d01fd5f59a52204a25160d48e60569bb0ff08d532c8e64eb6da1a21b2930eb105179e28f4f1daa954c4875b4869f3572b6f46e5934833cbd57f5bbe64345feb9921fe35c910b3a7bcbb9c62cc690d8aa2b5abe3704a24d215333c08ef55fd6ef990d17fae6487f8d7a9ce33f28cc3bf450b0b3a8bd07380a9f48607b958bd7d5f1b82512ca0fbd4fdda3c0de3baee59f796e7ac7586750f7fef846bacd7d63f09a31917aebf2181ee7cc868c588587b1521f7d7106396456873e14526aa1f5b7dfa131d60f60d327b27e1331a6d7c59d27a33c6bea7b8daeadbd,
0x44e520f8ed3a2ad694cacacd920fc3a6b16769d1b9175a5709434f8d5010d369d6390d38532b2b4ba17a6ed2f9730d22adb99b4dfe71cade336e67c8aa1d24515b657a3722eb4a87ff4ba8d45e8d297ce1d3d223e66ccceb893361e93872bd28871078b1df321a71887bf288f22645b23810ee675637f96c3d667c87c195e54789e3159170ab3e5722141e0fce68da1aa5e3908609b03dc57d919691812b51765189e421d1ba6226164659899991e9bd2ec5fe7141e3686a97a180f70ab6e4ad9321328b4855b57c3f39abf8e436f26c3dcaf8b4b9e994598984604ad8ad45d8ab2790ab69e919e1a41bd55662f95c885080bd0c08607b8150a88587b152078b57cb37f78e9f5c885f28e88f452c6d1994663ce3e424f145b333a375d837a6c0c6ed37f9c5422d86d031d3e87456c9909945a54feaf9e95fcde9722138829616d198b3abe37352,
0x858d719f450908b8cec9d653201f421c55a79d1bbc8e366aa3b6cf495308c908ff9158a63ad6523c6c8d5f96d761ccc8cef3a358577978f57e5b0ed6c6722e4d64ca4102cde7478b4aca03c5a38d9aa8edb3d259a6b01e2d5f1b825128dd9951da5942d3a6c86d07138eb5b26b16791eed72ad442f5a374c6e9b850c757c6e2ac09448467a48d0574561dca2358311ec216d5f96744c3b19744cec284303dd0b3307cc869520afa9916ce2055b4771ac18d0f57c6e8bc9dc09449212342570ee516402bd0fcb2beaf8df5304a25678d4a322f42acf19a7919de23d2874ab936a4104ca43ae1d358b3d2eed72a4b9846f59452c44e3e61ec33a7f117107352647a7a48b1959b20b69943a39217ad45e4ee352caeb3b5ca92e37b511f311719c55b5488f499aba395eaf8dc128978a7735a23722f66567b26f19a769dae549752c,
0x1a56292795e0600d3abe3b43b0944f9d5f1b915036ad494858469d08c8f9aea2b333dc3a6218876720b2bd0cd985745e6c4329caed5ad91097f5519aa1eb3c363347746ff99fae6e6208501510eadd2ef42effd5f45804a24235ea46633f45b198b075a87a65c49ad15f74ea535479d5f1b82513736de6e47bf3dba03e7179b49a4af3f519e922b1be0f610b35db20a6a98fb65c878c807d08715683faca021f78e64ea5778e87abf2c6f61eb3159448bb722da643f39a7cdfe2f49948206041ae95720ab556082be90d3e6ad5a5da2cde2ff16f573b94104cac8f73abe3704a26868d09916c8e11ba1e9a67ea34582c8e64ea3c469dd4df7650f78e64eba534eaf8dde37f51a37666d3abe3745e28835c1c1289f78e64eb691e24681894477796501f63de5dce31643ca331a1ec2163d24043fe349fe35,
0x2f8dced1b34cb5e7c528847795c0e52922717094a4f22766f12bfaaaf91de9db1e54a67544e52052cf8cefd5f46c1289a6c9cbcbdac868f47dd89ebd56884794799a59d5f2c40a40c7336a7aef1157c693cb143a45ae87e11d37cf8a5108f72c4733a9db4a51397f553363307cd4314208211bd3d63c855d37bb590cf703fdaec8f3d6f2f57c12891599cd982354dc40d10cf17a88b1f33b22a4198b1aa0f666cd68d79278ae0b51de3bced8f2b2b03ebcb991e9913a2b92893c1471412c81deac57c6a1cb014d9102ad1474a2899942973abe3705825128d057dac867b873d139cc56df86fd45a2166f4a334bdcb7adfb7f956ab4f30ed2eaf82512b3d93a1a3b084d3159a6539530ed51091397f55336a7af719712cbc69d5f04a249c91ea2b3332e25989ab997a6e815debfd6e8f20cc01486f99da2237e19b1e54eaf9596520208,
0x82d3a99d881b19f32f2ba7a34c02c9a87807887612912781b1f4d56a5722c01e2d5f22a22c49c1e0d3b5bd1bd48f4ea535c34eafc1cd77f2b9ad23369c861fad636337e221156aa61cbbd4fcdeaf8dc1289478c9acf23b41e926b4723802b9ad12e81d3a331cb744ce7a0d8d335942ac266ec30888818bbcc705b29902dfabe3704a25e4dc0d98db0d28f0b79de6f9f14a2123639559ee44e698ae5289d555f8ed19b4ea2494f5ea5302783bd52c520f8c76b4ef3ca34cce8da37abe37cd825134da340accea984665cbd4678688f9b558e836c83163541ecea9af3c7e11c9ee66f57ce98ed8f1aff8181f5e8f47b87982e0b91802d49e0a38a094c9e3d5f1ba522510f00c069711732c00c2166512d749c09814285c357f6b2187e3580944a3d44e698af12576fc2723ee44255e94f28f31882757cbe6a404c0ad45845805589699bd,
0x3cc6bc6bdc57e89434ec7cb9f14a211de698848e08b340645937f58463e46203e94f6187cce74d9e852ff91f2d1ba845673396eaa1d34940c8f3ce5109d4e7a3e85244e48742b3961f4d22c24c6ba1f423cdae9b339cb2f67550e88f6bcb180d86007abe794bd57f81e8d1e893348e3f34d8ad4272c5ba1d11e479abe4319a1d5fce591e857f9d1b7e3517e757c6e1fb5f5fc928d0471abe6bcddfcae8cdb59166af8862b335ed0e81289396cd9d30ad1e886df9f9d1b510fa6af8dc1289478c9a367b738c5e5d940c69465523e45862024099af67508ec870d7dbd250e9058325f46408de8dcfe0dd36e67326dbeaf8dd1b04a25479aaa611a2c2cd1070fa35f1ee3167e493613fc759b191e8f7983292d729afd2572ff19d1bd8af45a60bd2d85883b57c6e09449ee316584ff1d63de47660c3a63ae6b8f614cdc8dd2e3d55fa,
0xe4ef9168fb0ecd33bf9f94a272212fc769af275124eab4429834113c1dee6cfbbf2a11596e72cb3c87477eaf8dc12893b622c51e6a11aa61f9d35479f14a2c1e322135f2344ea77aae4cca1151da6ea35b924d6519033c629233af64796ed75f82809dea3a63c868525abe8746bd7f32a3d1466af95efe8cd5beaf8dea35b825124a88d078c673746b9e62548f27a28029ceed530ca8ea2022358ecabf8501a88489cc88bf27ed1b82cdbb67716a66942998c13d6c0faf2dcf31ae4a9abe4a95104a24ce6ac6569a47a1d681b0c18f5474f2aa3f13dca8e92812a7c4c790d095357cff99825127b84a951339ab1952391e90703696adf57c6f513ca34833c81fc7afbd6b7aaafcf311e9151f33166be24ca571701605125fa35e5c94716a94894493c31151d5f25004a25e4ce6ac6548e4660592a68dcf28d20cf207d7d6ebf,
0x8895de8dd2352e9d940af5b9ad41cd58567787a0d8d5dc5666d5d092a9fd20522203e13a3723e45834833c3caaacc6ef46d7a8e529e8748186d80bbbf6734936c46f57c6fa748d4a8146b06b457adcff4f43a3c46c6e8f29fd35f1ee0f703f0285075c4d8f60b327a0e02892362fc9480d96c16e2502c10b55de954b0c2dd77e8e80ef26126d0bf0bf6af8ddbfa72bd48db9a1369480d96c16e2c1237abe2cc3ec3bc9249402fc2cdabe374a406cb615612805a87db57c6edfc4da369480dac42ac0b30b368ef0e82610bf1562b4237a6946cecf6e718bcbb280fb18d28caa1f916784727b877abe3723404a24e98ed9ac185a667f2544683f861c249ae75a888e1160a652a40a58d0c4d8459abe37ade9b28c33a548f2ddae6c4bf865b2a0e19012c20d7ed4cc60bc9d52566905162601844a44a224622cd2d42e258e57e184184d50c508208a8ed47c2ab,
0x23d2da1fa68c14ff203a2f9318be6c0d2a333d41d2d1b8e45f14c1109482aabf1da5ee45294997464e0c8c7f8a300b927e83003f43a05845703a4ab4af4ad42d02d1abe37cac051eb467f97f82b290c017315c2b51610be28c2b71380be6ccdc49e3d4264fc1ec16ed5f1b8251276c79595ebe07f116e3cc22c34de36c86bd42a5ea8fb0c679072c7289aa3d0c052fa34195c740b98b087494c11489889e0bd5a8ff0a27e07e80a51d1ec9b9a202915222144a3ad598b151a019a53c8b354bd5b89ca0fb6af825127955dfc51eb1265360158c71599a9822935727e0fd3c7abe3704a24d20cf03f3b6b19ee4c6ab5ba1e22a2474fb2af535d2371524c47a6c86bcdb312653f435e1ec78c5bb57c6e0944a3c2cf64d1daef34ebb7fd02e908e533d9c1d871661ec60842898829fd5dfa8c49fcc18b369e5656128daf51ca41cdb0175bae77469e15,
0x17715c9fc2460f00f7259711651730b42b009215728d24e2691351112b82ad0c80c86af8dd291278738ab92d12f46e86886c74cc2d811d64bb299e19618d19c95af0b5263745e443a25d5f1b9ff653c633c5263be2adead34f99945c1448d78d80a28700927f83dc2f85c45945cc2d024851cbf4d7c905a460f02b015711324e2691112072ad1350c82b80e06af8dd291278aa88a15305f34b88b28b996005a35169913e2c7434bbf57c6e0944a3c2912cd22c454e60568ff54c2320e6983be4822ff4a1a23929321d1475942023b8debb9d6537dfb5d7ac236bc15f54e5b57abe3704a251e167b5335268c8cb5d7ac239b8acc40f402babdaa1440757c6e760944cfd943de34ce20c77ceef288e557e189c8b0f71148748d32f53016e78db21af50a97aa3ec72c7289aa0c9e0d6898a022d0885375b43f41da05949fe23d68cef663168168d5f1b8be6560337,
0x14e07e16014e86508894d95509fb0e9380fc2bd2aa0ca1112c70fc6af8de0dd5fd3b06eb57c6e93c9480d9146af9351045fd38889b4ab0b00afb831ced5f1b8ec15925225a16e0e0693714312d2870c868dd74a352b9fee2d8dcb1199f03abeb3c0944b282de8ec6d86e1435bf46e77819ffbc699941c418f095dc771beb748fd3779a7e11cea68a42dcd5efdb209c94277a373523bc3c68ca84570339637443abbf4cf07590f29ed746a5dff85af90985b87b09993dbd3abe3704a251e167b534763521f63ce8ce56127788db462f51ca0ae0e6786906d94f9882d03213a91c24d20cf0af5bd57a26dfa4eb8f88ff84eaf8dcd20944eaf3551945771dc6f3283d63acadcd485682354eef2563be6d52f6bc624316512ead947b263190339492ff1b0605ae65526c947405e0757c6e78c678381812ab642931df34d35c710ca2e1926bc6b,
0xf46ea9846329034a8e900f6ac584fc4703ac47b5d34b21a20daa6dc880d9171b2b5c809800ced5d1bd36671d80190135db20b76a91e4a03d9dd101118ff655fc202d9ddaa5330c9df4066e003d1b9acdc0dd09e9ae3b1a373cc27f2bb594a2111c2272fcc58a6d90d4cd7419b60ca6af8dcf22fe8f46b05a3a1b67c5ae7946e86727f4eb0e995715d5f04a2516166a2a6a4bb8ee2b47595b846dd87f9951d1060b69647a5263ff57c12890feb73a66ec999fe6515a47408d060b69647a5268aeaf8dc1289478b094756a3b0eaf82513935bd468b047d613db9c62f2e2b4c30bdc5666554763de90a1c35f6e6b43aa4e05059f761d5f1b82512a984641cc58d7c7b83ad613fd1d8f79830eb8ec8e99ae53c082cd66dcb806e971d9a0b2fd11402afc6e8ce3b0870670d8c3c05e44c6569865c1ce19056a25c2042025782cc1b2ce,
0x16585808496b1bc4e050c2044ceaf9301385fc7113a85416bd4fe4f425c212d53853406c71357c128939a4c82d1e91d86f45878e3c711b61b49b5133a3715a84e5bdf37483b520fa1872b2917a48059444244e41b457e5f4bcc3e9a35c576fc4421c455bc6815ae5fd550997b9a23f9b4330ca56b9652aad15ee1c4d1b8ad4272d1af546bb57c12891f436c37047aa1d0f4ff0c8debb8efaba6ceb0b73286ecefdae6515a54c2369a251d66399f31259433abe3704a243f4688ab7619433e1558e4fb033a76cd5650cbe2dce0f64a8634864c38554343f9fc124d629447a54b76b8676ad0cd21d50ceaf8dfcbbf99d7f0809070c8106196a66305e401f55391a416b2121c41ae1fc4de26224e1942201d82b42da2d65660ceafaae2511710ec6a9d29e16b0ca6af8dcf30a32fed7daca5b21a18069c89c4294424378a58295abe4c04d97f4dc,
0x3aabdc656ec65e7ceaf8dc12893b67c9d32343761946f074a0695f5d37b544244ea1afeaa620bdd4ff5eaf8dc128915a84e59b20b70191e9c8d74421eb9b98853d86110881852a20a2437debd3cc27f9fdaca51093289cbfaa99b2f753c6f37a23321e6cf3132df8884794f994a272feaa66d4f5eec4995bb1979f3a37a5f12653964d5bb1971ab816901212acddf2c78bbc2c0535962126c81bc1801c25242c226027053457c53618a7ceaf9cd5fc168f54be8dc56a1396f7cdc1b220ed48874fbe7e5289c99d1ae2bb7e516885d5cdca5ad97f553365eea7e6f57c9c9b1a9bbfd2fa547acde6f4ab375eea1eacf64da3156ec78cc265a1b477a2431fc4caad02f19de89c884bfaa8d1213755a2cbc72c6515af734772adf8778acdc0efd5f1f404a24f31bf1108f293265c4b7632e35732f26a556892e4500b62063c5de2c2480,
0xfaeaf9b77f1f647a99eaf82512e215d9e51e6657aff8a3d624ae6536048dbb11f8e50e61ab8e9920197b468a5372282f5de3f81d02c2054441602121b24fcfdc998a285415514e14d85a9f3abe3704a251e326b3c8ed5d8fb205ff78feac3a391160ae0f893fad9a2203c14cd01fabfb36fc12896c6caa273602fc16728508402c08c5f1b069c5b3daa955089bfd34833c98d54321fa6757f08e4f7033abe373b63c66c83a6bfc0f2add88d079865d3b7fab93fabea2c11f1d356e78d3348faf6ba43ca7a6757c6f7f47845823ec9acf23b0fb0651b3945ea83d3cdb10301619d5f1ba47a735a3582bd6edd9073c436db1ba3ba9d71ee065249250778628b615014f94d2170ceaf8dcab0af9a3038bf0aa2502520b506746e59c0da5b3474d3610ca8f56ca0d1f5f8556393be3bd109f2a11ae4c96e359ebd3ee94a272feaa66cd794f,
0x13fa73a1950028225a56e52e93c12c2b706757c9809c2fe9bc0babe370c825120f9c82aafc23945289c8b0bc749af6c850a97aa3ec7289a9cb20dbb1978d69989ab9202534ba046009809b89c0740ae14013793c08105407e8b095b14e15505a81fabf7f4e24e41c240e93310510428f3e757c6e09449e51db657aff8c0c8b0f31afd5db214bd51f6dace513539618047a452418e816168cae5edd8d5ccb89007f937344054441602121b21c24fc28a26653655453816a05d1be4d679f2817fd56f18e514909beb5991617cdec2a1344e7db0110a875516048d4ba75d037896e72cbccc4584291805fe9ceaf8dd249250bba5bd5f1b9611563769449497f1882ba1492b7c6ac09c52d8a753e15006d053abe3799dfcaa8f48e88883ec0bb2a0558746ea115aff28757c6f3946d2340aaed249250bba73abe372c22324a44a02eeaef7126565e,
0xf619fa2430fdbf0fbbf2885c55ba9090c0f710d3e6a9137dadfa2430ff3731d7106390d3e683f5f3fb5949e536031731a58aac733134d148768bc491422dca60dd84f1a739af5eaf82513eb47af5e95ccb8948c1e729372161ecd1add10c0f72a420f47dbd7ebd3b689c72b7eaf8dc1289478476c9adfef1f6f592ecf9851632a8e4c39a6c5cc682cc3b45d8577d70badfa215f5ebbfa7adc1febf5e9a56f5bf47dbd60fd3a36b9cbd415a7a220575bb1ab81fa42deb9ba36bd5ebd34e9c720d692b10e8ab12a3d7abe09449d9827afdf3f6507106383e123b8debbd6e91c2c57dfb761951e8748592323915e9ac166d90bd1b9d36a639f0a1322914e6e5ed7b6421f1a22f52f65c7ab654d507391d242e65a8592746d7cd8c2b15eafe4b525fc600928f45945706cc0aa52e618cb153a2782621fa51c1c21b8,
0x10e18836e8746ba4e05059f78bd1b8eb2a6c4067374e535d27774aec5eaf8df160944eae3a4b7e4d1e357d288ee37994454d49bb0568ca69067811d55a6b17abe37d5c12893de2f2e64c6547f3f863a3b1feb787e8d04928ce7f6b2905f57da4c1cd6700c7d5fc79a42a6678db0bf6d631629cdcff0ff57558e7c28b5abeaf8defe8f08ecb34798d75fa5f4b8cdf57c6e0944b284dd6786b11e11a18e91cebefd5c556f6ec4afae0665daa212270ed1a64fcd555fbf4ee174db7219dba0dc26e3e4b3c39f08b211e7af57c6e3583a40944b882342dec748c6f5df5634de934eef1cf845905bbbf63ecdfd7ef34eae6fabe0944b8831c869f384a0c771bd1991e92385faf42ab7fafdf3a9a66fcfed65288489cbf1da34d57109a613f07e62c5355d451026fabf3104a26168f465c4b7603cd8197a2b37216,
0x37268b1d1add47abe09448adb79b91efcf6e8f7a8e7e38d9a9a7579d4732dbc59ecff6b8ee379941a91e40ad2a61192cff57c6e1f82512b7fad1a22b036166186eca8d3cfe6555c4710d1aa47b9c65c878b72162a8f61fc35d568d6438640405653399935f57c6e0944a3c14726b348b0bdd1ec3033818ad5ea3047bdc59fe7b1dc6f328352a6c5695308c9717abe370ffd609449d32dec2c8d0798c30dd84a87fa7996a24faafb5948ed2902964c64d87bd1cf84f73d7abe3704a251d8a28f0b348b0798c30d7c59edce32e55
]

private def stream0 : List Nat :=
  (List.flatten [stream0_0, stream0_1]).map (decodeChunk 10 256)

private def exportData0 : List (Nat × Nat × Nat) := [
(881,0x20000000000000000100000000000000000000,0x1),
(868,0x200000000000000000000000000004,0x1),
(903,0x8080938,0x0),
(904,0x81080000000001c0,0x28),
(869,0x4000000000000000000000000000001,0x0),
(886,0x100000000000000000000000000000000000001,0x0),
(900,0x3000008000003000000000,0x18),
(905,0x10a00000009010a,0x8),
(906,0x220000000200a000000000,0x1c),
(910,0x405100000000001400000000,0x1),
(911,0x802200000002002000000000,0x1e),
(914,0x10080090000000c1,0x39),
(915,0x102000002000302000000000,0x30),
(919,0x2800a000000000,0x4),
(922,0x60600000803013f,0x81),
(923,0x403000e,0x28),
(925,0xa20000000000a0000200a0,0xe4),
(207,0xa0220000000000f6,0x300),
(241,0x1200100000005a,0x0),
(242,0x181428600000,0xb),
(203,0xa000000041802420000080a1,0xc09),
(332,0x418811042d000c60,0x80),
(556,0x680000000000181,0x5),
(395,0x43260e,0x140),
(554,0x280003066e,0x80),
(717,0x4200087c0c004218,0x40),
(339,0x1002422250000000000,0x87),
(481,0x402028204800600000,0x11f),
(336,0x2c00400000004800640000,0x3f),
(560,0x421442000000001400,0x3),
(719,0xa100020000008200230000,0x3f),
(726,0xc4200000861414a,0x60),
(728,0x4224ca208800000401,0x1f),
(730,0x4024ca389c082147db,0x94d01),
(893,0x1884000000004280,0x68),
(559,0x202100200c28040800002801,0x1f),
(894,0x82200a208800000000,0x87),
(895,0x4c100c00000000000000401,0x3),
(917,0x4a100a00000000000000401,0x3),
(727,0xa100020000000000a30000,0x1f),
(921,0x402028281808210d78,0x22580),
(929,0x42200a204800000000,0x87),
(930,0x1c00040242a2c9808214dba,0x2d600),
(617,0x14000000000194000001800,0x3),
(244,0x41a9004034ee28ac02210683,0x21a971),
(333,0x4928006014ae282c0241078e,0x8a345c0),
(379,0x841200000000000e,0x70),
(725,0x305000004750,0x230),
(807,0x401010c,0x18),
(937,0x2c004000000000006c0000,0x1f),
(321,0x428010000000528000000000,0x1f),
(723,0x438110000000508000000000,0xf),
(810,0x406008604000480000,0x11f),
(853,0x1c00042240a258800000000,0x1f),
(931,0x85080000000000c1,0x49),
(176,0x418110000000508000000101,0x3f),
(160,0xc1e10000742a389c082187df,0x400129e01),
(168,0x80a30000346a3a9c08211652,0x120114f0),
(208,0x9c0802000c200200,0x322),
(7,0x2200a000000000,0x4),
(177,0x21800000000001c4,0x40),
(206,0x4110000040204110,0x8),
(243,0x802100008000003000000000,0x10),
(233,0x4040000000000c6000004420,0x106),
(273,0x80210000002200100000005a,0x140),
(330,0x4010608000000000,0x8),
(353,0x100190c00000a08501442100000,0x3f8),
(181,0x8200068006080000,0x1),
(334,0x8130000000004750,0xb0),
(378,0xc130000000200750,0xb0),
(380,0x22c08210,0x58),
(343,0x4400000c040c4000000000,0x78),
(382,0xe004200000000004c0000,0x17),
(387,0x24188410200880000,0x21f),
(504,0x1104000000100000111400000000,0x1f),
(518,0x5a00120000000000480000,0x3),
(154,0x885908110000000000000000,0x0),
(149,0xc85900130000000000000000,0x2),
(384,0x101104111400000000,0x8f),
(91,0x80210000802000b008210028,0xa8c),
(143,0x90800000c010000,0x3),
(192,0x950000008600000,0x1),
(302,0x4108000004690602,0x68),
(385,0x40000000000000000100010000000000000000,0x0),
(205,0x812000b0492807f2,0x68220),
(286,0x80280000000004a0,0x28),
(287,0x10c00004d090000,0x49),
(403,0x1028000000000181,0x3d),
(464,0x422000000000642,0x20),
(473,0x240200060000240400000000,0x17),
(162,0x40a510050000108000000000,0x13),
(520,0x40a50005b0001080a0000000,0xf),
(540,0x6000004400000000,0x3),
(354,0x2100001130005011200000,0x461),
(529,0x420064000000640,0x40),
(54,0x51200410050c0442,0x1340),
(289,0x3400002420,0x18),
(254,0x40050000000550000,0x4f),
(398,0x10908000000090901,0x11f),
(547,0x240201020000250000000000,0x17),
(549,0x200100c020c000000000,0x47),
(555,0xc000000000000442,0x18),
(388,0xc10000600000a0000000a4,0x0),
(588,0x5004108440800000000,0x87),
(381,0x1004008490848080000000000000,0x3),
(375,0x4000008500854000000000000,0x8f),
(367,0x610820280000057d,0x581),
(148,0x202000008824,0x20),
(376,0x1c10040642a258800000000,0x1f),
(558,0x2820000000a4,0x30),
(567,0x282800004575,0x9c1),
(630,0x2030000000a4,0x28),
(680,0x85810040f42a208a00631401,0x10407ff),
(697,0x84820040e42a789e08b347db,0x1481957d01),
(314,0x406008604800000000,0x8f),
(698,0xa5030000e43e38fc0f216fdf,0x410a9906e01),
(152,0x5410000643a38d810370852,0x925f8),
(705,0x85010000e43a38dc0a234fdb,0x884923b01),
(712,0x84010000c400184400234b88,0x483d0),
(713,0x240a00000403025e,0x40),
(714,0x402828000000682800,0x21f),
(709,0xc0010040a47a389c086347df,0x4424a7a01),
(564,0x1c10040642a258800000000,0x1f),
(397,0x84c20040a02a208800b30401,0x1443ff),
(578,0x85430040e02a208800b30401,0x4083ff),
(175,0x200a0000000a30000,0x4f),
(218,0x10a000064ee28bc06614e57,0xd44fc1),
(715,0xa004a0000000000401,0x3),
(204,0x600042204310,0x90),
(122,0xc100417008208800005000,0x1f),
(157,0x2824682440000000000,0x3),
(639,0x2804680440000000000,0x3),
(215,0x2003000000000003201,0x4f),
(155,0xa043004267a8658800b02201,0x4002fff),
(169,0x600000000120600001200,0x3),
(200,0x4004108450800000000,0x8f),
(477,0x4028000000004118,0x20),
(656,0x84200000000006c2,0xa0),
(716,0x80080000000004c0,0x18),
(718,0xa0000000000001c4,0x30),
(51,0x600808200c2004e2,0x0),
(424,0x12800000000001a,0x30),
(305,0x80280000000001d2,0xe0),
(393,0x140800004018,0x30),
(29,0xc001c0000000000101,0x3),
(307,0xa4008001c0000000640101,0x1f),
(383,0x4001000075e8609800f55101,0x1137ff),
(459,0x840a00000000001e,0xc0),
(598,0x8101c200692,0x120),
(649,0x300200800000308200000000,0x1f),
(488,0x1028000004a0,0x28),
(626,0x20210040010c0000006c2101,0x47f),
(48,0x4210000010200000,0x3),
(423,0x1044300000001004,0x8),
(658,0x2880000000000284,0x30),
(296,0x4001104150400000000,0x8f),
(13,0x40282020000005fd,0x1501),
(194,0x4a100421006108000640401,0x87f),
(237,0x4100000042204310,0x10),
(278,0x140000004018,0x18),
(284,0x200100004020602000000000,0x18),
(213,0x20100000000001c4,0x30),
(288,0x8280c2004a0,0x0),
(291,0x48006e0,0x0),
(255,0x10021046000000440000,0x3),
(202,0xc000000048000c4000000000,0x78),
(159,0x141000001104,0x18),
(184,0x200100001020302000000000,0x18),
(292,0x5010602,0x18),
(312,0x5100000000004188,0x20),
(317,0x244000002000085009000900,0x490),
(323,0x3020000008fc,0x300),
(327,0x80010000802030300e0009fc,0x4a000),
(331,0x420000008800cc000600000,0x1c3),
(337,0x80210000000020a000000000,0x20),
(346,0x420000008800cc00c200000,0x381),
(0,0x1000000000020080100ff,0x101),
(97,0xe00008100e2806c2,0x4040),
(55,0x80240000000000ac,0x40),
(144,0x400a00000028400a,0x10),
(6,0x381028200950,0x450),
(12,0x2c082000000928,0x44),
(47,0x800100000000383008210978,0x60c0),
(147,0x8020101000000000,0x4),
(173,0x421008300c004960,0x90),
(153,0x10901090000000000050000,0x27),
(158,0x2034000008f4,0x240),
(172,0x410800000401002e,0x30),
(187,0x90109010000000000090000,0x27),
(234,0x44200442,0x28),
(59,0x202020000001c4,0x0),
(75,0x80203020000009fe,0x3400),
(138,0x2830200000093e,0x900),
(171,0x4000302000000ca8,0x40),
(134,0x4000000c10018200e080dac,0x20a0),
(128,0x80201020000004a8,0xa0),
(140,0x808000000003c3000000618,0x348),
(116,0x802c1030000006fa,0x6c00),
(170,0x1030000004a0,0x28),
(161,0x880000008000083000000000,0x0),
(188,0x40040c000c000000,0x30),
(198,0xc20000000400c4000200040,0x42),
(68,0x1024000000ac,0x40),
(70,0x203020000000ed,0x81),
(63,0xc000000004054240c000040,0xc8),
(77,0x501000004218,0x20),
(1,0x20080100ff,0x101),
(10,0x12400000206,0x30),
(18,0x403000000052,0x30),
(69,0x14441000144,0x10),
(82,0x90200100040107ba,0x3100),
(87,0x14440200156,0x60),
(88,0x4084018441000000000,0x87),
(121,0x6100000000004210,0x18),
(146,0x10300000000004a0,0x28),
(163,0x5010000000004218,0x20),
(183,0x284018403000000000,0x87),
(185,0x10000c2a3c28000000620000,0x40e7),
(191,0x10010000000030000000a000,0x3),
(236,0xc000c60000000600000,0x3),
(84,0x12000000212,0x18),
(239,0x90000000000c000c80000,0x47),
(240,0x80809180110000000000000,0x3),
(262,0x940c110001800018,0x544),
(283,0x94200004040004a0,0x90),
(2,0x109c00c112400004741,0x44f1),
(295,0x512c20000c010f6a,0x11910),
(297,0x983c000000000338,0x628),
(318,0xe6000000c000600,0x0),
(165,0x4010003000000052,0x10),
(325,0x6000242400000442,0x18),
(328,0x10908000009010901,0x20f),
(89,0x8080838000000300000,0x3),
(193,0x100006a01480000000000000,0x87),
(190,0x100000000000429000005200,0x87),
(174,0x290000000184,0x30),
(178,0x4023442204000001400,0xf),
(250,0x222000000940,0x38),
(277,0xa00000880809f0,0x140),
(182,0x6010602000006010000,0x41),
(228,0x800a0000000001c0,0x38),
(232,0x2004000000000850,0x18),
(90,0x10201100040103de,0x1100),
(93,0x201120000103de,0x1300),
(179,0x10000c201c20000000000000,0x8f),
(189,0x100110068002104000440000,0x33),
(40,0x100100000044114400008100,0xc3),
(166,0x4038110000000d5e,0x1040),
(199,0x2002028222800000000,0x8f),
(223,0x80100008904110400001800,0x5e3),
(230,0x1000000194018400000000,0xf8),
(274,0x112020201000300000,0x8f),
(275,0x100100008040104000000000,0xc),
(220,0x8013000000000003800,0x47),
(251,0x121006b00000402000a20000,0x105f),
(131,0x101200000000021a,0x40),
(53,0x8080200a,0x18),
(256,0x883030000880300a,0x10),
(37,0x210050007000000000,0x47),
(164,0x1a83c243404000d6a,0x27d0),
(201,0x2120a12080000000000000,0x3),
(235,0x200324021400300000000000,0xc),
(214,0x113000004750,0xb0),
(225,0x1180518040000000000000,0x3),
(264,0x2002240a040800000000,0x3),
(27,0x410000234100,0x1c),
(117,0x6000411000004180,0x8),
(24,0x4400008240020400000000,0x5c),
(73,0x9030002042200dfa,0x19200),
(72,0x442000044200000,0x5),
(81,0x134e660400c255c00,0x2675),
(96,0x6200402042000940,0x20),
(109,0x42402000000042,0xc),
(118,0x110000d010508000900000,0x5e3),
(15,0x100090004400,0x3),
(135,0x110003b47e304800701400,0x451c7f),
(151,0x110000c000401000000000,0xc),
(85,0x1004a0041000b00000,0x11f),
(107,0x21a02000000000a000,0x3),
(31,0x214010403000000000,0x47),
(49,0x82800a00000088800000000,0x17),
(80,0x828002046804e8800000000,0x3f),
(32,0x211000000184,0x28),
(30,0x40000000000000000000000000000200020002,0x8),
(46,0x10240000000000ac,0x40),
(17,0x302010008a000fe8,0x10),
(20,0x200400000850,0x18),
(22,0x10280000000004a0,0x28),
(3,0x1020080100ff,0x501),
(4,0x84200030000004fe,0x1a00)
]
private def exports0 : List (Nat × (Nat × Nat)) :=
  exportData0.map fun (i, bits, signs) => (i, decodeClause 153 bits signs)

private def stream1_0 : List Nat := [
0x89ceb1af90b1c40ee5baa229b3bd23cd574166135036c20c21b0adf1e454c9302700b0479ac19400466c815dab321fa6d21621837d046fb14aee8b478e200dd7b2f33d20ff0df1412b10ca0ce1ac3316ea30413ec2b7ddb13babdb3760891c8a11d842162183880a4c897776aa8e45c2ee34a6082cc26a26664228428663455431276ad856fd384569fa8bfea5d1e6fea88151c8b8901c1a4f1911771a52fd821238b31908a10c71552c23692ac1b32bdd4c5836a773b23b6056bdac12c185355884954960db0adf9824407fa22e9f4550c05078dfcadf8848bb86946785c45dccd560db0b600504ac4b14b5d9ad82699e1a53355816ab631e2bb0d05806c2b7f8e01609d635f7e75f8a0023365990fd3690b10c1be82314aeee214795ed3b45d80dbd22f30ff0df1401412b11b01ac45d6b8c8827dafe2263226321bed6f8df57f0cd14104eb5c65c335a37c645171bed57657c32eafe,
0x1361615b0adfa905280583673c8c0fe75f8a0003d1b66b5f9a39efc17432d85c0d193fd1f85510e5449c2a5b816c2277aa8b66f4f14ee5eeef4323f0d6fb0e940f1b08d6f9d644ef19dd2825bb615bed58f34ff5c7c9b084f304ea001fb85683c15c2a17f8a123086b7e799149141da177a7d0890b05213ec2b7ea414a01609e61e43fe77f817fee0d2017fc73b4a03b683e6a8f0004f0415004aecaf9009f1b8a7e665d9aec2b7c27b0600b0673a011c5184335110596e7a4ae81fe06d71335d6fdc5c4123b32fb45a708ad3f2dc8492ddb0aff4b84b700dd836c296a1773fd2df3090fa4b76b7e92a6693b9db1d93375ed9aa474b70a5f7424ada07e6bb0adf4409827faa7c8b450507f2b7e2124b72e32e12dc0be4b769711775814b76c2bb51412b12d72c566b9aeabb2b618b3b56c2b7cf38f21ac1a1bf399a7fa7cedbe643f119b27487cc,
0xdf2d57978b10d8500b04f22bf1ff302ffdf9b5f24022b56f77af64fc0f3649b48292db7d5882e14000365d81a84f61c8adb0aff4b7cb88b842fcb85aa98464994780d97658704e4f84f04f4c55621a6c06b06751732228a5aeb0ed8555456229009f614f32a62c29feb32abdc5431be9c4177456d976a7ccf259ce76ece15410a90c0a4c1f86e6a0339c96ad1f6e27cd7615be1380583db7fcafc96a7fecd5010f7903a76ae20a0f3f03f8af2b0c150ade2a8808ac8948b8dd0de0ec9cfd5666e774f870a4cc49eb08e3c004fe41ce4ab99e90a40a10cb0cc1588d98ab17697707cb35d2e82ac64ea08c515668f30f255538569f8385707611933f0d52e6a7915e5619817645ef335319aed365da205866c2b7e8da851fe9402bf36273accda4f25a3c60f61873d3bd7e04e13eb7ece7c07f0f395ed437a4aae14adbd0c1128492c335ac903aa8ac29c2827adc27da98,
0x19388389f164247615beaacaa8470c9da5085207e065851cc882b42b84d562678cd0b50374464c9cb30360bd9b0adf552556342456d28429032c6483f0d856f80582864ff87e0ffd9ad8822b59fb67c07f152082547548482075913d7b50eb23034bda3b0a97c4a005d26279a0727fd735c1d401089e90493329acb880d9761741a70001391c1ac19d2ab3101481996eb2230d9ae8f112604707a782bcd0d7a23534c9509e09e89f18a8d3d856f84e4706b0674aaccc466469c8b230c31a7b0a0160d1e2a6b88b7c2c04b8bd8b89b2d55f803456b123de40e4049da0793feba2f22b6b7ea414a7915f981e0d2038f933b4a06fa3b683d8912f4f8a813e83c828e208689ad4355ed36562ced80d86b5fd629625ab85478a9d8b690513c57f57f6c2b7c2735833ab0e18298e32a28255657e1ccb14d6fd4c5854df5ecdf891c0f7da2d896b7e2796e3ac79a9de9794a9409686b456456,
0xeed151142a128733cdcdf9e05a40b701f1f26f38d2945c64e4a0e3aa024ed4f33493344bb12e5f45f8b84c9c11aa64984f84f44f0c54b59b2b907860da52065851c508b586244649597e697417654717d6ae10463d0a99265473173150ae0d71443352564d4f0cf005f895e983256ef56997d257b1514a164bb6a114c715692d6fcbe3b74c74fb3468e644a43d23aed45e6a8751da3a976a797c46151d5263bfdbf5bf6155908207c181668a8cd86df0768c4a001d475a49e90076112479c430dbfd781d0936fd1cf7ecd1615a767f4ba2d2f5be92c03c9f1d281e720ecd0cd1b0adfa987fa9e6500648d8532c0ffd3508e0c8a0dcd4397c28e8c9c916e849319420a62b3b4a2431011d850365b4c89e9d85b067fa2dc2b07fc6446487fe26a188800b162233c188d08c931535d05ecb0ad6f8debbbb74be696e0ff2f62f66baf3cd53629543708668d,
0xe511fba147e1ae9359b696c2b7e51a6f8f2ccc634a23a147821747e50fb68e1590da498159905b4b615bf18ca0ceba66a128fc478742a8479272878d369c13ba0f267691fda49bfda523f3615be878c69f2b10668506a668fad78683cf2e5b42043ec2b7dfe94194121b83cd85eed577fa504786d856fd884833ca2830c68f45097890ba15fe49694668d6685ac5acd912916780d856fc9348a49c4a14a94af4b153d57d65667c5cd496a40fe29e01616c9097b7c825464083f55d1419a356b19a25824016b3615bf24d2292712852a51fd2bd4f55f59599f1735253cea903f8a780585b2425edf510fd57eed151142a128733cdcdf9e05a40b701f1f26f38d2945c64e4a0f1f83ac7d2022124ed0de4bcbe17d2e117e046a992632713e13d13c3153346ad64b04802d66b7e49a4524e25090f1fd2a54f55f59599f1735253cea903f8a780585b2425edf510fd57,
0x4f74a223c2393a1265bfa844c44fcad5d7b0adfa24b4dfe49329be235271556513615bf0790dd1f18d3dd2f1508e8449b4a4e23526237f209b0adf8fa6d2a6c9f21bc804824f350921f70f0b1be4591e1e8a40a3eb641a3193028ebab22dbc735b6b4836c2b7e319441d23d78fe409e739f4e8dd1182ec747496d89904d8547605b7e2dd1d1d9625073ac9c5205b0adf9be319d09439442852b5b0cf328547f20050cf734ae8d69ea9b7201a69e8a9c47f6c2b7e31a9814106ea0cebb3fbf5ad175254f358672b3696c9804983a3b0df615bf18d1fc7f0da54514e5200a00e41424da5b0adf9be402319d211c11aa84279a84a9aa66a3f1e29ac37b2d0da978a77464be28e8dae240364023f1a3a7741e4ced24036163ca31a8e9dfc4a0da31a39967109aa6b50f47993ee4beb893f3bce8c51900dac805c6350d30a8da3cb61631a95284279a84a8886f6d2792,
0x4802ce50808e5df44437c8248b23c4812a66c2b7e319441d23d78fe2f24092db9cd749acd6735d72c1621451e1a7268ea1011cbbe9aa889e41c806f01d0d8a754c37e41aa66c2b7e5184703e85d18c8e08d5285db94478a5f26b66ec6cb7464c228e968b953156d80b4c6513b852c41cb38a99b0adf5a435a55c5a620e5a6d856fc633a42801bf4deefa0d25924956cba4a6b39a347585449a3b68ea8e17f459bf68cdfb532b7e24dfa2f34a3a58bc77d0692cd18928ab65a0026b14e664ca2771cd0838cd1671cd3615beb48538ab8b4c41c539ab44b48ddad26a571b7475a35fd17179b0a4fc0f17d18c97d178e8483c848844f14999de2e29b3330b68e492d1bc5754d65fb2e8b68ed856fc6352a5084f35095110df20937c7ee4122c86cf34784727264cb7e47a624b06c2c633a148b6650d8a750a79bc81974fc73be904d856fc632833ae749c8a79a999e720837,
0x60eeac0044848635c51d0de43b4e6a86c8665220da0acc53ce58d71811871df7a95a15b3061dfa4ec4ac779dfaaf61c3722c013302d5e25f8bd6f5d852ca2be61a7fa17c5be1aed6363bcb018f1de06b8c10c08bd99f8efd1e21e85f660e2b460ed8556856429e1bec2d253fd58543910abc28674da7bfdb61b5b4934935d668d1b0adf8c67488bc2cf1667957464746484683f835c795427ae59d85a3a47477d07dfa4c23a6c2b7e319441a38b337c7feba263a342f6bb33d22ced7957c542166523738877d06f96d665d25230b3b0b47520d935fa3936c517a31bec28de8e906dad494764726fce23615cd06f18d474efa0db59b6197493884d6a5b469c08e5b57468aaf6592cebe4c27c0e69a37a3a77d06dacdb0f20cba49c426a919a334bcb39d0a15650f454f164ad1848b3b0b20c0b4761beb2452a5423476c2b7e3e95329b27c90e37,
0x1826b6536c056ff39a3a6052a2d856fc6356753e2350c67ec4935bcce2ac6974abcdf41ca9d0b93b6c2b7e318ef4709bc92a1c8d53e44e5b0adfaac67c471f7a1a1ae4303be3191aab7aa42bc1d1144943a9f2ec95a52f2c8149186616de8749c7b4c464adb0adf8c68ca71679c7388ced3dfe91b8e3412e13b3f6d21d52566b68d22763022ca2a22be5bc5d62722b61f63045666241c4256d362330324652304d85564568362302d859fe7fa60d6e09db47a0799849818b2895b4934935a750d76c2b7d1c2980933e48d477ec2b7d532a40b318d3cd42477f1667954fe7463f88bc46a4681ae55d51b03dfa08167631aa110b2c298488563fcc1e878d8d76c29df18d178e8db5d99e942db7b2683a3a3bf615be8f035c8d08d477d424de77ef0f22c378d76c2b7db5a84231a42157ccd113fe48529c21747f0deffcf9a9a904436ad68b8f5104142843b354475e746,
0x25c8168d84eda4fc0e83c4adb0adf8c6748a142563d4a724703888e3ef4352d8cf9512181b91c74e24edc3d1ff14469da05079cb2a64f75184f83911c7616319d114483363288ee95c96c4154cd0fa7550c4dea9471b4dfe74874c0a71d38a2346342e97d9bd19d21c74141e74cdf87138e925e318c98507b1e36a95b0adfa748c67223be7cbbf46a72c78c8530a0f63c6d3ab5bf33caf14fd8fe014f53615bef0d4e518c8e12e93dd3e571efd1abf79b3264c44c0839b96c2b7e9f30454a7fa28d193fe02bff1fc4002aeb98a38cb1570d98c99660c9b47a079aa38c13615bf18c8f04ac5444edc3d4851ff11bdcdaa61188c30b51240ada92b6b3f55883c545b0adf8c63bd1c28689369e1d2da07276d852562728c6a90276af074450e01e6f908d71822896d7668150b462a3ca894a38eb96e46f8a80256d6d8a4c30edf8c2e545c7d3b7626a19,
0x12e8de8deb63ff5e6f44e44c0560ed85a148c6744af0a7cace3f6409bd25d58850d50739913ea99b0a83c8e499d1d001bd6c293b46351b1bd3a22af37cf74f92612a64b62175181b96649fa7d8313c138277372d77eabd360cd6fd2a5394631cd5c4141f3e07987f08748bcab8abcd262555df4cda61212b92511b083a9ba9a0a31533610a1121191b368c9079290cbd5a49cd1cd6c2b7e8da3192e9d1141a7ba7ca92b32a98fbb3f2d9558c188d86f4bfc9bc7a67418937ad6f82cf84631ee5c6671e59333ba6234619330669b97ff18ce453e083c9852146c8ad2637c20c2bd354cd37a46c78a366aff26d95ffec631de7fe9946cd16cde9bb17e6f5a99d19d20b7a2d82dbf3b205e926ffb49d220f6c2b7c9db878c6372506256f2e6d28389db6168528ff89b94635183a20b60b6fcec8dcb5c8a9827a8dcb615be54518ca0ca004ad3e4879b49b6a4446e,
0x1bf18ce914286e4efd2523755325c2352a61251e91e0dcb63192eac70738a54cdaf03fd2e3615bf33e2a195192352073c55294a76d6199b45f8ddea4c8f5b0adf8c674446e6e8a7d44b8a8f0a1dc7fdd2e11bb615be8dd3346a78c1ec78da376c2b7e3194391e2c338e65d3da49274096c5448782a08ddb2101d3e0e83615be0a0f8c661f94ea152892f14783963b6f0ccc339b7444c4aa2f8ddfeba96c30f2149b026e5b0a5905cee76c744f146e6be7b8b3b0adf8c6748470a143882bbe77a8223c523167686a8610ba8391129f77f615bfca7513d918c7b90154a504512f5ce3b0adf252cf6e31a328e319c0b8d03723d4a9054c51060eaf277c141f59d47c8155e1b594ba223b23d39e5848febf13695bcbb4824dc84846c8d21e837a60a5f2d4d6fd2be2ca5fc37ad8537a8c6744476b0f5e83d50d5ba76197aaef9d03bfb5e118d4f87ed5f881,
0x2371ff5e08ddb0adfb3a624635251e1d212ea79a84aa42668e56214208f544437d2751a0e634e65e39df2626ccd0cb8aaa08f5b0adf372442a19d472a3423c78699a667f08e5b1788e518d49a109e6a12a22188de9819339839c4e278d27615be98918d5208f4a21ebceb4df4943cfde8ba93b0adf4ba8c6510a549d69be7ca861671313691a8a29b10e7d8da5e14bad856f9b94632392832825095254f75282396c2b7ea411ea9318d3cca207848e5b0b18ce8c989b56fd1ca273a2a4d275bf33caf151d0fe2b22868f5b5f15095e552c880785b0adfaae7faa4aaf243050651012499a801b96f6e31a5a8b26e40b9df26833b23a2aabc4f0aaa12e9ba2a72cec2b7d1e97f231a6fa364c2510744d3ccf2a8655edc19ef6054a784785b0adf8c65002563fe66970a215708ed1fb879fd3a7c2fe6c2b7e851df8c6744054b83fafad513cc2946f78c47ad85,
0x78a3a23b27c8789b92a623d6c2b7ced2319d228528491c91e92db8b3343246a4baa0e50c4fe7990b0ea948e5b7793feba3446323025f6f74f8653192eb691a8a14712db615be8f08d0653a846a79a0ef5eef8f824d34fa8c23d6c2b7e92910231a9f47247846832f1cef46aaccffaf0b4a8725b5422396c2b7e99a67c58c646a4fe54ca8454a472d856f9287dfe96fa7aafaa903d4caf1666967f079c7ecc91b7c8f42ea3235ddaae1fa1121454234921350d4485333d545fffe6dccd9c94581a2483a4b16e3aced2022376c2c1f4454634204462df11cb7ec2b7de024516b249a4e250a54a57a589fea0fa22a1022322396f2cd265a8ed1d2284a79a8511b91c91e11a0cbc746a3acb4a6025b4849c94392e09cb51ca98a9191cb615bf338c664846a9bd1a130bf307b1e368e5b9341cee768769b0adf8c6748a4a9e646e478a6699d4c2355422a52a62376c2b7d1a0ef46a,
0x10c9a71e632a37befc1f4f023172042ecca386c2b742773ca5253fd53fc599e653f8feb69eabeb8b9599e6b9aec2b7e46247231a47a482489e32e72d48e48f47f4e9142896ca94975334aa942381c532014e3b0adf4c046a54a61c153228ca3e6565ef67150754adbbc4706288c991b0b37faf1fbfd27f2900efc5d59f62606c2b7e3191e34fc732a5b23525d2874df1fa6425b69258738a05b1f4c6223977a2325b6c2b7d060b8c64b6744e9a5d57b26008e5de31a0e42e0507e64fe8f993f8773fad856fd7b46328052a07e03e669cb2a984871a707a405192606c2d7e4633c53c625d07d20aab8d295518f5e3f4b64b6d19d7825d6c2a4123b51f69c1e99941ce14b6d856fa3d1b925b25d4cf2a8d4a98a94f1b0c3b6c3d1a3d6c2d233fd28225d6c2b7d1e0efe39974e96ca98494b6d856fc6323525c2875861d026425b6c2cef937ca8c6,
0x3ff4000ee12621d1016b6a26c4b6aa9a4f411b1521d6c28058263cf48ed84fc0febaf7bda6d4283d863762d09cf68a98a9458cf6c8743be94fb2a48356301dc7b82c6d8528e29055854cd8528228055854ad62a630284470d856fd1a166ab852c50067451cac4f19454df0ee4e121d6c293c13d13e00582ff8ffd000a9846498c558deb7d15bf87796cfb1da35663db07fcd8f1b2a0d856fdde990ff4f2a25ca3b9496c2b7e773b4c9805820b3a23b678d551c8e291c10cabf1401a71e61a9a43c5ca9ea25a70746581050782e87599e9a7713fcb81d77d945e5129da44480447a2941e624c24e08c7712d8748a48a10ca9c21909629588898c788408a98f98e0b5093b51e008a536152d8a48a10a50ca0ca9909628bb01b56231e21022a2a063866264617e1d263e1d2d856faab2aa15025b694914a142504a53616739fea001ff1ff91eb68511c11c352a975334a6472d,
0x6c35b1433a640b0e6be2ae5d2d6fa471013eca18274536033a1c6a7d632c587081b0d59024f171665d2d856f8058348c8654e8b595f89405404e022ed0a00f31fd192533b670649cca6d1012a65242ab1636c2d0a00582f54524ed851c0a8940fd385084e51c9a855e5b520270d4accdd34d948c7b54e8b59c1f1c682850a49d90a78fe5b45c45e96c07d0721753e341b0adf00b0445da1e4a78fe5b45c45e4585dea71a03b4ca480dee138330a498d0a94f8db2890ee9519b9accccc31382ee2ef0fa0d06c2b0ee0db6c2b7c02c13b679a2c61a04724a80c8eeda8a254f8d06c2e6c02c13a431ea7d36a71080832b39bdbd24282e22a53d85034273da0d03db0ee3dc0d06c2b7c6828d0b322655c63633a1b65621a0d1df4a7d81ab182fe2e94dd1430d02bc0d06c29951942ac2fe6c1d29b3658c58dbe1d59f62d66c2d4914569556158914ce96736149f080802c17fc,
0x574320046559b0adf48e2022867d84e8a37838c680aacb18520384ba5990fd7111701b0d48b64093c5c59870b61402c14ee522fce6426117597607e07981b5ba5d2d856f805827f549449789db66ca20a592d0ab2bd8f792394a40450d34013ae90e32402ab2c646d4041480e146c4064c829340758656a2ec036c7d020119263201566ab506ac80c6411b0e3100c331f6d196055a884174b61736f177229276ca7e2bf1c0d193d037d22023022574de4be9f707c284fe1cb42710114304f5cd34042038c658bacbb0ad46c4558559b0adf5d2270612af67948e3dee561ec208094a76d9b2882962864b49a009c8407195b15a955b025209011b53211b0980a4c53cb6bb08b80d86a5d845c5d303545949948332a4da990efd193d53b214f2da2e4d450721753ec25b0adf00b06bf045da1401e4a78fe5ba32a7840e18d1711638352aefc74803b3b62885d2af651276ca7ebf90b936971027286,
0x2eca8e60a1f8340d27fd755dbe917948a9faa4b161f423ad3585eeb70fcd6df8df4e3885c6c029a3c06c351dc68b750b90ed2d719145cbb0609afa638773615be654514504aacc603984b56dc9d7998e05f876b615be51c500aecae8aac644610c602e56d92d31c2f316a0c03190e61803c40ed11d3be0b969bb1ba1b83421846bc433c1bc18018433a1806c2b7cd80ceac38bb0609af96aa6387d0ca8c80a098e1558b507318c87735ee0770653615be6806b9b200b06bf1e91db1448454017b01c3f794da43442e18d04903880852a509d171200d61773b3b65c406c3568d8758a17635f6d7b0adfdacbb14cba57f07ed53b68d0d9ea3510ae8e2b771cf0ee046fb01af324f0ff0df1410ca1092d72ab1911423203476bf0fdb6850a49db0d03615be9800160d7e15608a803b43cd865190c67ec81dc1a94d69011b4771b076c5103855eca24ed8f492ed99afe0fd3697102728606c351bc,
0x25a3b30ca04e6ed0bd3e638420475379b117d31731d12e0e76c2b7e02802c1808480c0d0e3c88fc46f50c1dcd856f805823b981a1c05de44587b08378249db74df6f60968f68139bb3db1080ca1cf0e74df61839db0adf23a29c533006e8880a285a85dced445d8133537e11231d17431c0e70dc2ab0e76b90176cf91d1cf6c288e5de317fa4fe42ecc9bc6c2aaf2a91481bb69b81742ee2eb16a11d6c280582901c1bd81d84e6b7b43b67b67d8ca0ee0ee6d7e1156c28ee00582455778c44713f90bb323b9b0adf00b07f323a50c4fe457de420f0521022a6fce557857c55cd28dd1100b88b50bb88b66a22ad5d0b0624c374dae685cd994888e984bd796c1e8bc475b0a7f5495618ff451d4f9b83d02200365d8fbd474ff0f32dc3100c311d6c2b7c02c1115007918d14773f323ab0c97652237006c7e1821758b507736147e0799fe96e87e35761778b50dc341b,
0xa04366d855dc7fa2ea5c62cad85a5400b05320ab09c37b7a28507b084e7b45187b6a7c6528399fa121f42c6daacf8d071566c2c7febcdf48947a9074e13a1409c34ff893a951321d925b6fe96ca7d0b893b615bff56a80582e34a0d4e0990dfcec947d37bdbd14283d80e74273da3db0ca0fa0a48b0c62b5093b6a90dc07d07d3615bf3153293185045213f4aac459b0adf22c2285661ced856fbd23fd54628228719c5202ae166341b0a7e8ff5f550e504f5e83a6fa5467d3f05fb603a53f4162d856f9270d0005828655f858dc5ca8ee2501501560e76d6a2581a1c05de446c218737885c9c0ed8939be9d2525a4283d853f09cf688c05f4880f6c0f7dc650e5942080ab982728e28421036631c3625de5d816217e2ca646daf58e98b8970c73783daf6bd85278ee6c8ee6c2b7ebd802c13de3e048e529010ee0e728b29061a933b4664edec30343876cf680bbcbeded987,
0x33855c412d8543421256041233832435e366154aee6385da2661ba2e465c366d852ba2ea2c400b056c91c05505535be52c344388b0c869b0a2100b051281267c39ce14af46706486ccc705d4588b64825a4d55dd34034c6cdb0adf00b045f943bd78fe91283bcb70f3e9989f10a077c784e3b65285ca48101064680b1b5be7b9ca2301a1417e24ed6f9155b62fd4b53dd3d87acd7a513d01fa3c925e349cf34903b62c67db8d22d3f6dec2bfd2822872897ae2fdb0adf00b04588f68f58f71e45f9e691c940405631a0fab5ef4049789631db35928338d66d3229f3bc5f6fe24ea3e603a70a0424f6109cf68f6c3286ccf4473d3e931487ced56d9a518b14b14419e2ae2eb0e317515d32d5b7b0adf9a62906345562663489fe450316d79c224396a0663a3165dab6edbda1267c7d0e7b615be424500ab8425ac6941462c62dadf296286a0a586212396dfde9b45079c70a2ca1f22dc,
0x1eb8058350d48887cff9e5f3ee17fe4cc70a4f88503b7b0808800e3c273591db35a3da4060e73db4070ca4081ed43755ced09d0aa9297da0226022ae6ba8b725c28828615456e9ba5da3385d62e42b8aee33e6401c835c9392d30e3010c30aa6c2bed580c90ce0552bb97698e0720ae09b89718713e91c09a097355e15f9488cf930361402c15285125c9656d69f9a20b7e79632fd460f91922ed0aa1ed6c2b741b93fd1b325d1fea1c7b46cdb0adffdc540dc9fe9b9144b8fb540880a4816327700ee143e3dad856fd7e3fd1b357b55324716327726428028800e6cdb0adf7fa50efdc542911b9144b8e2c492058c9dc9901fa801b36d8c3274458db0adfb6c02c14baa6024e792c6a36a14aae510f5e3fa44a86a0e4e87684d8f2f9f70d8c8093313e2902140edec38e82509c76cf68d447dd92fb7b621279a28ca1b31a5301488cfadbd4344c03dae89b32041b36a002bc0e72606c2b7ea30b3,
0x22428634258c50efc6ef04a8c53ea11b0a9905580160f4e141ec2139ed1461ed86509ba83a2b4fa852300fa0d16c2b7d2e0ff00b04973d78fe6fe7508aaea144d8117682027915494d0752222644e810808e1f2df62104fe69988a697b08082dded2031eda038650d9a042ba9479768b90ae14895b95e95906885534d70ce0c922ea45b0a5885d4ff4b64a3db0adf00b0635144b6bb340880a4816e58c7b4f48908f35c51b476f60231b0f34f6831a125287b6700194ad01f25da5d42c4508d85a442c600b0513283bcb7a475270a943d83da3db0ca1b31650f92ed2ea1621ed68f22ed2ea1621b36c2b7dfe944143a850973615be0160b0e758f26cc30c4554a89905584b8a1d5ed54c91c94163e9c281dbd84271db3da28c3eded8ef06538ef444dd41d151f450a186d8539e67dfe94289bb7d79bdca90fb6bb367d478973615be9707f805822a8a20a1d42830db0adf8fe6f,
0x68a78924a80808f90ed9e91212b8b37010990a407788980c52890cfe3854074081650f90ea2b32b02b20e20aa6c2a1f3fd33e9f8a41b5093a4a4088103fdde69140627c9b0adf00b05e5321331ff05514a0edec20202affc76c778f6901889e3bdb4073852480ca4084001651633d25460f90ea27e21f33e2a9b21330a045742622d4a218c07536a110fa748553615be2a8016091552a0ea7af1fcdfce9fcf242c5b3da9503c52413f0fd0ed880ab019fcda2b19c50739021e0da3cd717eed8c9f4a17a44848da9908d852081bcd0c7f3700ad01f2a045d426850ed537d5ca142a40a1d856f805824b954d5ec91c94058c4044978bd11db0d166de6b8b94f9284aa8beaa550850ba828c425ec36af695b89689fd540139bc3db4b653ab31080ea7e6e0c3286e0ed43f844d3c8bf02e04c0bac3a9aa488ad580368508448b1509d856ff9755837a8612f30ff58f458c9f1d4311e36ad5ac03763b6,
0x18e8553498098893188918357417e0bb8b50d299a8bbb5bf4fc57e371460440ded2407d01efb97aa75b47c1b0a7e8ff5f550a3e0456ac02842241b458a1b4d6fd865790aa55357b2503ce3b4247125e240476d9b47cda9fa7d54891f9481c99e515ab01b18a106d0891628553642ebd6022b1982916d3f1544075f9f47ed6fa5c2503b357353f157a044afa9d057023e6c2b7c5529f00b057b8aa303782202253fe66f9f3a07fee3a3e5710c6d30f12a06b67a452c0d211ae9da27f2ab1c2a002b98cc0f92a32b91b18553615bfb5162d9805829203a8192028da9fc76c3e48d83623243305565521c42862969a05d61e62ea5bc61a6282d51f3615beac8accac03887c9b0a0160a896d458b662a90150103a9c7e73a0154d47e47c4840c8ea6c2b7c55002c11150079909d0666a1119b8ea50998e14920770113f98d9651631db4063d24075460f94080ea0aa6c2b7c55002c13a8,
0x10220321ade9f8aa7a22022573e741c71d44902c6c6ddb0f90890cc0d88c90b50b00b10af981143ac34ca44985a9a5d45e151c449b0adf90908005823a89211b476157b08082c6c6e361e69ed2031e90f9062f6d01ced832844845089700ae290e9b328f1652ed0f9114699854211403d12448e145950203e4c78c6c588449bcfc73a0210d6f88bc9081d071c7512431b909f2487615bfce87d50c9d03a8921cfb86c71b49f0f48ed91b13f86cd5d55d0421b0a66121a8401ce80b1802c1466e3bd23b624211246d4044fe46c4063854071654085740f915f31b48761402c1512ade9f8aa7a3d002510112b37cf9d071eb8ab49ad9039331e2218043a447a1e61e4a8e6142d81e6d856f805835f82a8a20a1d49554d5ec94091d6378924808ed9e89f6369b53783e0766454fe79ae2e56bc9d204a287e7f5aa2aa05de6012d14aacdd309cd21ec0840719181ed1da9ed88b1942ee5d01fc2d4,
0x28e32c9da2323124acbe868b615be0160e6b91bd640342544946a48a4cf4b500f6b50cee7680bc99d11db3c6aa7152684042a8a204b94295ed2642d1258e3d494344345b0b18d25525d261264f1d2683cdb73edd2735c8f64da4e861b49c85ba4924985bb615bf2512712852a52bd2c4ff48dc71cd5eb201a12a24a352e733d2d403dad433b9da02f2676c744f1aa9c51010aa28812e50a57b0b42643062771560b76b7de41e7cc2d1b151546e8aa8fdc553615bf1fcde2ac0160bc83cf9abd85513f858855361402c1a3e4a64823ff66814a2555d4282a82a9b41d488e1f2d33055b615bf2900b054e8d2904ec936523c2184e70c8d3d04295077ef0a8dd836d212c02aa2be5ca5c8156d4c5b85a17007dab756462433e154dab4338356dd5883231981ccaccadf61402c15ced4c9316d243beb8a8374457615bf6d8c300582a11543724b83fd43ac32bc879b67b540a404,
0x4483cd1c10bc192023d6173531f6794c8a3253a5326be6b8e2ccc723b893c9688a81c31cb728004e6b0a50fd201be9ec0528d81ed1ed8651a2884f48295c445806cbb0351722881c268e8b90ed45d6b8c885cb47a8dd2c197789301b68b4747a87f97997301b1ead856f80582223edca7517788e5330c7ea3bbc51a1101e694307714b53a8a6f6884f60f68f6c3286e83d4b90b981a8fb6c2b7d143f3452a9f03464bbbcf4c4614274a13945353d6f8f32470f36ad66548936164c2bda4b07987d9e53228c9369afb8e396b01e6d856f88f2bfd5de5243b8e7df50c1f6d856fc894252297e68a0bb9470346495a9c1779432f088b4d25a4e941d1a14737b84e8501e6d856f8f30d11287e9eaa42bea67c5ca9ea53c1e71fc25b2442f6fa8f761fd8822a54222850e67bf36e6c0d2f47e24c16f1939201e4e4c03345bce34a4966363aa165254c6c9c808138a65f177284,
0x22c22e5192eed7df98ee39454b440e3fce3a94ffdec634a07b05c409ded01b2ec0d6c39ed972065073ba9c0f4c8ee5c5d4f615bfa980582a74232d94ef28b9464d7ced83b8e54492d1038ff38ea53ff7b18d281ec1710277b406cbb035b0e7b65c8194d4f616848a4bf3e9e0614145213b53d1de7c61feda121da1f64c8a32fcc7db615be0160bcc4e751a37892523b7b8507b084e7b45165147b696ca7c08ca3cd37e51e7e63f81addeba0bf05c43edb0adf00b054405c9438772bd923a380327a8ed28c0e13d9125ec0ea3a6f29903cdadff2cab06f79458e529feaa6c3b5b0adf6880582a202e53a4a1c8803b95ec3b491c8a11c0195dcf5e9a8c3d83d9347502ffaad020773615be31bbd323360160bc9d472bc492fffd5e69240671c0192023d470a6a86f4f645850c536daa2b1bb14256a0ed6c2a8c6f709d0a0385b5afbf0da2c0b96c2b7c02c1,
0x2173537c2ada260ab21f3e240e4284043d83847fa13a031ed3f380e7b6e88ca35a2e51b33e702103cc5c648ad4c545703b5b0a0160a891712e602d7c5c5b0adf00b0604924205832404f7d0fd4cb89f0a849f128387f9e79672ea4a38f60f68f6c328b94b905705c5b0adf00b0540045e4680f6b665c5b0b0144f808d9484d4f615beecced142487941dfbbca7d72c1e03394908e03d545a02876a02121076b615bf5f16195088812d5fb8a853c8411413993e90f9e30779e51117218bcd0e5d9a033948e8e03d54594da02beb0109083cdb0aab81bfd2820e7615bed11e600b048909ca5b92809239172500768eec529be9a3b0a397c0930af67be92c1f6d4d31873b33a6c272d856fc281dc276a6229b4f3c73bcd4f6848a49473f3c0ea7b0b03c0513c02c1512808d928a400fb6c2b7c02c181248e8160c9013df43df09f107fb531f653a1196ca779
]

private def stream1_1 : List Nat := [
0x1520697626be809ab6c2b913fd3cd8a9f86940c3d0109986c2b7c02c1510a129e6440320019ce68cbc22750e2faf6490320d85af47fa14aad5e7142a52f3722320d856fceb7af4309c54bc5e9209a913913c95ed6b0da7927166cbc3615be0160a4849842e57b49643026a4310c50e9b022a007fe8cd2959294102508642c026c2be6005fe20026cd5e05e42b62c0d1de2505ea5ee2c02005fe250d856f97805827913c1360a195ec91c90ca52e220427e58a58c32032a2385922ead5fc64e2e2d85974af8a90498a5e20a4326d44e44f107676079a6fac61e6d856f80582a2031a12e1f329aca30f7cf803cdaf5900d0951251a97396a3b468c953d742646b42d3de3a50ed680e9f139d666da23b44483cdebc7eecc3b945af9a3b0adf272a84b0caf87fa500440172a66150e2d6e0f36c2b7c79802c1f5e6f8ff9d399e23b43b85c555c2e49b0a00230bc197be81679,
0xb18be172353ac89e8e94e82a41d18a7bb69419c20ea2a2280921746c2af75d88e07f3ba6d42f3df6370b8f84c9c13a9a3e21421471951970920ff2c54c838419111a1900ce18958b0365d05d8cc4339ac54c5c0d8b80b56ea641aec5dd87e8a9ddea213c82200a500de709b3615be016099058654257c56322012ebba1f4bd1981ce3c81cc13632e382179efa97a273d6171f0938b46f883179c1fe532115003625e45e65e016c16cd2ce2be6005fe200362d856fe574f01c4e75945bddbd1e73370733011506500a96a1ca4ff4d844285ec6defa171f09f107f8d88e29430c27c9926b8468ad06987445804cc59cc00bfc400661a794b30212885a83a2dd9c0223d1265442f01c56c2b7e8f00b04cc1242381ef8f57c27c41fe3627229aa38a2c0ad49a899a8796c0ad8789788cc3615be884ff543504e57fce2b6a62a414b94d0b01d88b48af8b397f8d8b614d5abd9fe9410cc2b5330da98,
0x1fe1a04003eea40e8bccd790d0f90ce15707307411816a1788423c50088f43a1b0adf3fc34f452414d205a1e3cdb0adfe561c45ff9e619c108f340223d0ef0f11752484984962f126a1260ce6c2c70179eb13af14e61261756c280f9900b05439788bc093007d856fd080ce1fe1a7a2920ec11c003d631ea37a9a0ce68c84d84e4f20f31e6339b0ae40ff4f34fe3cc9c8c86c2b7e75802c1a1277011272224a1a19588280208147034380b8b617513f03a794ec66536a178b18be1728e8eb23553ad1a4f0c85480ce24c0b66990636408320321ac9ca98641b0adf00b05d894326c1ff2a40b8abd9ff8810640822000064984f83c491d4b05d5adfa1239c3982eaa3a89f46ed0320624b14470520b3c321a66c320b00321adf58c586336312deece70baa9785b34074fa2ceb02bddec2b7c5b002c12722244323f8410a1947034384d80bce94ba57c28054817407f994d685e,
0x548297107615be6609580582ee0ec0f446bd3cd4215209211c0f7c5e7abe11d644f474f89a39cc1fea2dae1e71af31be894f434a03ce50a8d5529531558d68a23df1bd070a23615bea5b19af27bbb2ecf73edbfd23c516a198dcde4e4177a04a8e5a0c14a54c1a09f4a1e638268262288630288d8510d8c02c105de80529120681071778d67d2878988b717897e87887f16fa35d856ff7f4400160b2728511a11c1424ed2c746bb0af81260f7d2589ac6bdb1fbce00ce712b4af4672a4252ec095937faf58d5303a0694063d040c109986c2805829191c05ef7cfb3d4eb1f09d89f13663fd0088f43c45d43a1b0adf19ca18e81974f34df58c32037cf10f3248184bcb19e90fba273ac8d5e73998d9f252019c1b22ae0ce6c2bb03fd2ad438fbab579a851976b900c83ccfd0643615be0160d2a2884f14df58deba4821e47017bdf1637ee7ac4e7594751abe10f34e63e21871b,
0x135bbf272a183f8720a187e5d043d856fd094633a41da1ce1cc3c482a74448a213ad5f041d2ec535da5f26b37e28498441d856f8058296418bc3b439c39816c49d7c509288283112716a43bf49849ec2b7c02c1bfbc81006ade64089c49351086c729c8958dfa4f615bffbd865420a856354310e8f5063c244ea9049d0d2b22f2b23469f493d856ff7e016090236f27113f542563537fbd1ef38e50e78e7152ca0da325053a89e170be18218a190b00af96c96d0800803615be0160a712880c61b4544e450ea1d8ebd8fe1230664fdb0adf9e61507fa510204deff02821dfec2b7c5b002c19d6a125102722244323f8b10500410a19af14703465590930f309695205c44084fcb18b14470654b3c2d9b0adfa187904e27faf5c9f9e681d3c9443ffd1eafbf6ae16cd856f9045b2860a209c88910c8fe1040a381a327207909bfbb01d3cd7a8b48e3be49e3acc6e380c80f5,
0x3c9adfa183ac45879ae8c0cff1af9b00429050087a08f45283bca98f25202d682444c22c595a94018a4ed2c30f269121393b321954c144ff080379ccbc7ace6fd856fbab29b69d1e09c90c887b13124c9888c9f979cddc0676d25513537fe7615be4483b83208f097dd80e9e76d459d67e45b2a4252808810218043d047a348ef24810e05a1ff9d856fbfd2822830b90b66b7eb5a9e77c88023fb9b12f22f013110f5bf431bbbcd37922c3dea43a307a561e66c010c021e823d14a0ef2a7480b5a0908d6a2fd3b48689205d45bc5842b8bfc5adb958e586338fce98a1ad31c6e75bf674c449c953de44d10772448920eb07695d9ce3c81cc3cde2710918ab20ec2b7c8718d37ba177e4e4ea87f07694346a78fe77275db9d85aed0f29bfddca1e714d89c9c6614769bf6a126faef4875df7e4e4e415093790f5be9209187695209a88766819d77b0adf8c6742,
0x54c94aba056b5ae28b3be28d1910c87b0adf48e4da89c89e152d8585ec6c14aac9c6410b8508521520c90f34b1065843d856fc4c576879c3d362a1fbcde87df915292a7bc89a478219127e7615bf4f01805827594bc9cc9f440107788f23b43b30b951e8b0f34510e402c54f89211c0f7c7abe129b3e20ff1310a90ad2821602282217d63546cd69009af8c52790b3152d6f9d40d05203d272ad644c2158c56c31415ad856f90513d00582b18ff8628ffd0003bc2a42b4c582a5b0adffabfc00582fecd7d1a9fa2234fa2013fe3fa5061a118a1d13cbff13d40013e66a3bc2a4498c54751a71054c2a50088f4745a5ace0d410599c46c2b7e949a59559570a3a35d5e85e2262262d856fd294e32ae257a685b92d6d856f9fe3300b05e9141079a958430180447a294a405ac8995b1630c50a23615be3b83203c82d95ad039488a022041b1086010f411e8d23bc498918bc102d0f,
0x14f93954c3f45569a41e434853096ca74581e4d855582964605c854c951888793615be1391a11c2b30ef6c2b7c02c127296e4a04321424681bc152118e085eb1bdf1eb0b8f84f883fc3bd4643c88ad7c3b8de6c2b7c7a802c19e620a48e8e0b1bdf1ebbdbe1100636f89ca3fc3ba863b925a13d04e42c44cb14510a55143cc34a54e6409506f0cd988a6086f357317203534ad58879a34a288d856f9481a42ab13d6d331891a42c22c519b11368b157b4d81056c2bdf58c02c1dedf01f0b1b7c41fe20028e059392d1d98f20a10a415314ab14f34b10694401a554066b03fcfcf6a1fb273b114814729664145172173035200d4c8a32fcc7ab4508529be850b77b41cc6c778ff0a26409683bdbc51de64e4b496ca728429028e5c499006d7219105a877b6492160867794647f8d7df9f143f18d039be94a294d0c8395fc3bc1393e6c0674b881a8365d8b911799028a1e4d15a3741ea1ded,
0xd644952ef6f445898d9a540f0be1de10011c1451534c950156a14b2df4c40fe4c53130be6c2cb65395300583404b7c52c3f9310c4d31454da569328bc454c54db1a9626c2b7cca8d21558a2b5bc9bd862401a2f851495cc91002642232111a71a14cb0be691c50156a1001006cb662453d0711c1004ca15a1532f11456c280582b7d4043f852cc4d321314401b0adf28a29027a5562be2002382c09fc2665cc2d417c17cd96ca74582bed4c8a0e450200d20019a9c50c0c7f3e9a112281d9a5636d5903d5a8380b14510381b0adf32a34828a58e58c1c09a055c6182be2c42c86081c0d24c54d720d2b5bf2dc94049dede8b1b34a1e420045200d24d3e62d58d5cf30969c1a96725105cfd1e8a7d3d65ac6a690695b0a0160aac14714b1132a64db1130c2e316a5aeae62e41260b53111136c2b7c79002c109d4308d08589e9599628718a211814ab90b084a466cbc0401b0adfaf6,
0x1969e837bc4c248e71eee76c4dec4e759a3cdbb30efc5289ff16bb0adf2a492689ceb1feb479b50eaf648e8e00cc0a1ea2f8a2c5abb34e466a70d6431b2f4ecbb0adf32d3d1e0a93615bf025139d63fd68f36eccf3891c9414f91c019814249ebbdbdf3d128b636f8540d397c405cfd07fa7d0d297289b2a42d54d8a28b5d2a425261628a61c6222962a4d856f8ee1123fd2882870b90fe6c2b7c5f002c11fc1c02a65dc5289c94394406661a3dcd85f3615bf2dc01608fe2500a12ee492be2384502a6200a3d439e69160d79242381ef8f57c27c41fe26246e6a94329f0a9b7ea7e80bb5f4c11601701662365ac5888dec2a195333fd286714a9b615beee0ff4864a0ca19c5238d444440a181fcd81c974401c0d85c0d143fd7e7c50fdbe8975dd43303b0adf00b07871bc5101729e650eaf648e8e00cbdf40b1eaf855b5187c481c1fe1c0308865b928394fd0176be,
0x5d8a5443f24e493d2dca00864491424b415283c7042f3df10cf585c7c27c41feddd4aa18bb825be83fddf60725d149be83f52ea122116f61fe36b88df4f348b013be7bb8c6dfd4654501a9b01ac35f203036a52ec19a1dec387186797995f0c899622e2c031831451c8e037cc64c706104d0e30398300f106003b0480ce1bbec2b7d558a10a396322e6443be8ee516befceb2725a2a614814704e0d90b3222c50b50c111664517ddf615bff91fc7fab28e06eee90a2003a793916b139d6153597615be37d1e2e4ff48b1bbc4e759a3cdb8c5f1d993e8b579ce3a8757b2484703df064f57c25385367c419fd47f92829f0fb0988ea11b450ddf615beab8aac51c379adf7bc85a48e71ed3f7785addf615bfc3bfd595d21440074f7683ac89e9786f2cbadf9e617241cb29392191056ee4d9d644f4bda31bc48e7bcb2ec2b7ccb4f7fa4c27bc48edddc676dbbec2b7cb57fa,
0x4e2cd977b0adfd5f872a4e44480160bc84fced0074f3d6a7a97e4a24a83becbc754771260e153ee8ecb8a8027e4f356abee110bb8ecae4af73fb0adf18693894216e95295e9627fa1a29fbdd40942c1ce262370768832d476965a127481101d3e273accdeee3f84483b9cf976e1af8aed3a3f34f870004faf4a8f1249a7a2f34d64d68919e5c7040b3df3671eb5b7c2c6e071f10771fe10954864b9e554607e6486702d48d9331291672ea10f56b34c58216ad5722829903665ca61e1f246f504a9003fd799f21ae19219c2ee4cc4a4ba859c5c85702f5480cb06984bed772efae304515184a84a4a99ae19219c57730e40f2b514110f615beff0217f60ca2bfa3b915415e51688748082467c698794f33e432433855c1cc9904603665ca81e64064217a2aec29b14a4f90d70c908d0ce15a0d31662bb17a8b90ae22e43d854047fa79ca5432902728247943bec2b7c02c1768,
0xb485475421c74c818b7e42c1761402c1638b74ed0be21722f22339214e0aab51228a522574ef9b3940cbb66679d399bf1e20bb0b47cb6ab80582f38848d99ab17c3b53e28a520579d398e4a0b1f731bd0bf022b705f89f9a0d1f90931535ce17cd857de34bee2522730545f3615be0160dc58e2dc2f52daafe5a803663ef255f712913982a2f5adf42e45e44672423c15573b422a913b9452b85eb49f81d0905bb615be4e401609bf2802514764775c7615be016092e69d44102ab4ba50a40a85d8f0b4b4c8446a10fce8f6e66ce30ead25cb446375808ac43865d856f8058367eda5dc5442799afa7cbfaee1a5c32d1d71dafb0a0160bc82713ce97942a23ad5f6a1cab7fd2a8cbb5f54f5a7d9fbdd40942c44c49346e105afebb84bb32f1f4e77cd7d86e8f41cf5f4cb9d8206e1d8539c7907fa79a8556aa1c838884ab7ffcb4aa,
0x45743910e45843a45943c45a43d0c50f00f454445c63362da2b21f21c1e0862b614818838821fe9ff1ffa0007807887a196061b78f4fa3a182da106e6454a797d0d378e31bf180d85d1e6c5f1f39f313893906347865bf428394a18be6c2b7c02c19fa4b53df30ed28ba3a7d0e3be93b03d10c68f85fe74208508a8a197a1d3e2e766748d1461710c6ea4ab008b86006085f09307a1536505d02c817cd1b21ba18224c1e88bd440c16a8f5755613310c16d5e0be0f11262a63d0ba1528590301b57cfa9584ca02f9b0adf00b043ef59095731dc329396afc3954026bcff9e805b1e6ff288be28029f0b942ff1a7c5e9471ec1ec9e76155700b045f144918aa717cd8527e07a7d162a717a51c85084e17cd6fdff6924aea92494593bff532931b7b0c8bd6c2b7dfe94394405c8cba0a1fb98fe02eb5c7f0967f33c65caf87574e54f4e44f210551d4fb40317a172,
0x930235e217cd85b0d2f55c9fd97e8a0052fb0adfc6c02c17704d6490bbeb5b0d5728565f4b3c4a7d77ec2b7c02c11869fc04630dd1f420850a1c8448a039a1e5dff40d602550c00be66dcb8f727c9728ac8a9fc6543650b5587a29d018280ec2b7c62802c1ad7df50aa2e40bce529c15393909e07683050448f4f44ec10490b82682819aa386a436e87d13ae0ca6b24858602a7d01d6fe6d174a7b943400e88c94e601063146ac2335b0adf4a21bc36456455a22e28e590192d80471018cd856f80582a1cffaad02ec0954a9c8d03055809c492c53cfb8bceada61a2299350e3128a8e860285a1b22a333437c985cb86e8aa3ae56255e48f66631459e32c442c8b886063062866aae91307807a15333ca888bafa0c90d916431b0c56c2a3d5754383fd4022fa1642d92e712c0cd6c28058315d0e44391610e91650f11690f43143c03d1510ca0be8590315b0a6685380582f7,
0x20a102d90314c9dd5d856f80582a213cd016bddea1cffa05aa9bfe5a1886d29c431a3d0a1afbd5b49d65a7532dfa7237fb0da7027175e9a85efb89eefd856fc113e61da53c060160c4e759dd8c151d3d14123e73e851704cfa4d77a06bee5a188452baff7eb586d1993590d85f1429d823fa17b1b7ba8128588287d440ca5288669efa05a1706f08d1f0ab7b73647c481c55a5681fe81e2809bc62a6bec2bfd2872add806347a14087615beff80582a1defd6b0da2d2853b04a6ef6b8cd69672430921b7b0d5765c871003a2aaca34ae0628d7d17c51447a804dbec2b7e97bbf6e0160b5d15431358668422f91444304688f4fa9140b350086c8a30ab9138500365130ae082d45c2c0d7d856fab32b21b20cd6c2b7d5a0d50d91570a00a58669e31a619e5f62c22de63665e160160d2e42ae2d8b119ed19a2ae2aa9c019ad2625c82c29c219ad33232859618ad1e2,
0x6f09e9530a10a38cb0d091826216a17408b2e62b02dcb115ec2b7e39802c18208e2b888a832803b741147247550d578247067a4708826ccaad029ac9547e98d8be4fe163793b9050be444b284fc0e6c0b30b8482c5122cff2688b68a40d1287954a680a1ae3b0adf00b05d6925925124872ab24d4eeb8a016383aae9a94754fcea62552044a343400c4ecf35085143ae0c5522c69c4514d4cd855000ffb329e47019729e1689953ec2b7faa0160a4a24b2493ad2ae3b893d7d4f45d3f3fe80945419401578ec4d68ea2f2c6a5e49aeaecf35df01d856fc1153c0630401609da2542514121df5174bd07826eacf37bf0dc0461a7e37945c6c9538a78a80a89050ab59618a9dc59016028e95000f7287d5d8545568232160d6fa013d07e515d8a8bbaf53e55bdd49326b1af6362f8a58c9d05031501d856f80582a0ca0022edd7155ec224943a2e8ea4da9fe362f9f93f4,
0x6beac02c1272f0e57ab89a780c608ed2088efa8e28b4a282483d2f5c609a7985753947f3f99fe0b04fc61a87973dc3941bc9da35a1be3cc4ae6edf355a55baf0d66646ca5f0d10761afb0a52c51caa4f9ecc45150e30ec6a180d90d96bc682c68438c45d1e4d10e369132301582e83c7b0a0160a7e22b1a11421471480e24c42302f82e715917918a31518e4140d60eb0f10f43160d31733bf3bd17f0d6697b17c1b50d333d0d3692d1341333220e26d3b2d51a10df6910376388b50375b0a3640160cee6656890d85f1bb29e8aa8796f8b686cb61402c14fc34229d1596a9199080a10a38a408c9bb1a231498846019e8281e208c7a17e0698bc98b86b18b0b986c8c28bf8c31a086cb5df99d8da06cb48f08f99c869b49109089199f068b58c98a8ac067b57dc22162c1aa90a8caba9f5be31a3e0e15700fcdc1a841088a343cba280e55095014f91795022b1864aa4563cc3dc394,
0x868a5eb8c1e0986347b832137e74208448a03983c7fd023b8a80954809593094e514fe458ec85c751c91e66363785148acf99a71a14c41422d42302e81164645cc5b8b316305011dc75ad216d6cb948cc6eb01159f321828458029f615bf1e69bfaa77fa55c2ff2a1d71d856f80582a0ca204e5e1d5a802aedf8f34abb8d1b5844927e9ac8b07fc80476c1965bec9f28e8d26a8b462c6d9386f062886997adfb8d3c0676945d2f51d14e22edd077a41b2fcaa453e9ad8d8de51a16771d85acc2dbf89f81e9f4586d4416b16c6c6f0b321aa3455a2894719d19b1fe2c84d11a20d96d2144e9e50b27ca74494faeb96383a6a1d951d66e752e3b0adf41805826579451055d083cd0c713adff0ead2a28e12510683d856fca6079500b05029010caf34a20611dc18c3747cf34fe173b0541bd8ac2b5a49c9b3a7c86a8ea8688ec51aeaea6f27753c57b0adf,
0x25f37b14ec2b7de80ed89c8ff9feb36a005149ab1a6b53f6151223f56b29ea7e7fd856f80583db39fbc7f26783e4af395f0d396ae9ea1ca3aa5098ed7506658b71fe1da3ba1d23b1401e74fe4780c5389afc9da3fec2a565292925239d39a339b14ec2a4a2494a54a473c67479b4e623f4ecfed99e5a2f21c11f3b429c4a491ff6165292b29095c9489cd9b14eb7d28927277c4ecb62945e65eb3f558848d7d856f80582a21a767eab18e848f3b0adf00b0417def910410cd148a3794b6bb2c6c8caa21719e61723b4c4a8f5be4e5e1eaa511da0d96b7dff40aad289010c371d856ff55fe9438771ff40aae7ed50974dfa5162749cbc3ab492eaec2c7723400583d5c4b2e7985cae253a8708502ab1dc6a8ace6ca8139197b0be1d5a4b3fd2add71448a80a33f3fe29f61608a3ba1aa9e016080e8b3be824,
0x3ccefa27e3bd11af26b1ef6efb9ca28926c280583efed9cc9705ca679563b8814ba7fd0283e4aa150b63d5842ecfa6422351f3f076d50992a015c41127475a54991013bcc71b1bc34234e9984ceb7e9f31394490b0ae483be34ae5a25aa29698e8e70de4fb5875be945894cb6f267615bea300b05e68494435795f0d360d928320d4023ba5391a1e32b4abc764a64ac4754a44aa10e4f24fa501259574f8f607c967e5f4f430c40c4fc0e2dc9e48450bd1e6d7b5d45ea0ebf7a411a1aff5be24961a2e4d676e2f37e2fd856fbfd28914500286227b86fda529c9dc206d8500b04ff9e80a23e49ad4fd5728953fa5f6389d269f63e5b0adf00b048f6fc7fc0f92cfe16ffc7f2a03f614bd213f03a7922c6f73b1a3cdaf6baa4d26b20b58b2fca23d822edc7f83e44f040d000a9a1d0f66c28de166434ab451c67466cb213446883e5adfc8c4158bc,
0x8822b21c2222311e1088347887807a17e22e5a4441a31a3d0a086b614f490a9feb6637a8610b6b7e9e0383cee94477c197cf1d2420fb0adf00b05ff1439ffab586fdfa2e50a9c84e0a9c9480e000ef866b8ef4443cab4ab86c929d856fbcc02c19508b850e55a052a942ac7071246fd2a137a2ea2f96bd856fd3c06769459df71de89d804231a1d082771ca44163710158045c43cab868469cb5107db1c1d234d6c7a49cde8de8939217075d4493615bf5ac37ef8058345ca149c129799da2a025447a54bcf43f73c5c0f67ef7524d8bd5ee73cdabe8ee19717babcdf1696248f41035aeeff7c52806de88cdc73dbd16afb0adf00b0543882156814aa6ff952a2864910ad7b0afd92ad2981805827e8818fd52a8a1469ad5438820c29bd6383a4540f5bf4f019da729df50f8e21208d857fc02c150eaaead6ef86d42a9e03,
0xa838e9dd1059ba008805ca4663637958068469c45cb51abeb7dbf4a2124b1a6f3ef61402c19bd9d2e0e6bad61bf7e0355ca154f01c4e77dc77a24d63dbec5f1198e91151e852b57d2bd00c64e757d856f80582a1c8155bff5eca14d547e8410f4081892c616ff9686434214e25387de6d229220d72ad17510042c7312a91811090cd1489bd18510d0d114c91c364541be4374553cead9cb21821e29e55e5623183fe2b21c2222311e10d7a3c43c0a99fe617ccf42c42fc1692fa3201643062cdbac5c6e18c0c410a173b327fec280582ff8ffd0003c0528a98f12fc3cd5406f5d04282c8ccae73cf4b4b66be9008590b9c8519979ec2b7c02c19fca5ff55a05e6b5a5528541d259bf4a27c9848812a337a34e23a621aa1c1f615bf1751000160a5c5f46044144246126f4430652348a4d2394490a190d10b27142d12219a29061a1a229aada1b22a08608b8878a79cb86e8aa562,
0x5a846023299022d6617406c0b70b999b99b2c4592cfb0b538058251fcd018d69689aae4d99a2a17c83bf92df30e16d3576146587209e802c117c5bca2683ec29a12a91421480e22304c441daa3b0b9d996aec2b7f2b1bfebc540e4c074f6a87c97b691a542515162f8379997208201ac8228268246aec2bf93fd2fa2db16e247b0a0160ac02973ec665c817397c1f20c40bc9f30c71f40759f49f58788231e81a677a36c36eb4e0fae94aa031af61679877002c1404259fba52de69259aa0634780e9f894264223bea2ff38ee249453fab4a3b0f71d47247998d8de3e68ac68469c508520b508c131046445ae82cc17316e0d858b373360b271f6145ca1bf7c52baf00b06cf3752c43662a5cfdeea499d2d2c6bc497deb7d2512a0ed0afb0adf8180582a2099a129e6d5ccb8b17240aadff259fa8520525d781ecae954f3431a3e841f74f01e25b3bf33be,
0x37860c4eef8f9753d9f615faaa402c17ee8f47f05041caa00ee2052e9c90b74040fe246347fae828e24f12495025574f367b4246383cef2871aaf98de41e62261b8e4d45b856131cc88360634b287bd9d4d206607327f0a42619640980c6867a0fa7b28b546f1f334e3425a86ecc69f632c3906913ad134ff1293f90cf1261ef66238e5b8560fb64426a7deae82ee2ef0b871f4b70b98ac199988ac4572aa88b7defc64f841cb44b2051cd5d856fc2f5a40160a7f1ece4b1b7cd159570cb0d096a08c9662751b09889bae82ee2ef0b81ef4b726326389aa6fb0adf00b0541a0ea0e12a12927705e4ca2953b25003f6aaaaf53a1740ebdf4ecfb0adf00b060d8af070fd5074fdca0ca80fe1670fdcc7705b2e7afb1ccf32a12078e6bb3cdd2cfd0f312592aa7e03a7cef89cdd8e8b3bea24160a19ca636f98de0dd35463479a72137e6844514563424554c284290,
0x28fcd99dadb6653d51c51a19d7819f4cec7d3d67616bb7ce9e64b79a6a818d1e435a3cdd082112132ead6c8a14deccf41e3172d10194e4c6df32b01f20d1b8721c456ed94b2305415443042f90fd76f615f78d3d199ecf6a033b0ad64a71d0fb5970fb3e640f78f88f11e69f712e2b413994a8f907b87ea5b35221c5ce2ba2b62b8606ac4edec2b7c02c15fca947845c3f441b43f6afabf0e56ce7b39f6fdf33deba98f450697416c67df711c172aac1dc40d6c07c95e5909346c707a0f1d22eb63dee7f26189aa7f8b68b71778e7b0adf00b05e52512a129277c99452af13b222a500506aac172af3951227e0745e4ca6383fd6735ebd856f8ee2ad038982c253f282a10d371074d72ae4e74a30a6a9a08c966043b0a6692e0aa449d67df76ec78ec2b7c02c1a122ba8341c41d1ef5bf7339f6fdf33cf2003b38b91ed2a12927705e4ca2953b2,
0x1b514be83085908e0500505bae5f61402c18728744fc456ac021c25d856f805833ff792c2cf4b66ec49fca24434f9a19f34ff61402c167baf2ea894518d1e4351fecd14108b2f4371478c3d0ac641e3a49b834be44330c32462723885604353e61a34343e828e3e9185578c60a58712641739f50780977df86e8b9d7bdfa2e48148110b0f92cfca6cf07fbd8e99133d5649d81fd4b79a18d0826e27653c1fa2a1fbd368cccfd7ea7e8acf6ebb4b79a6a8
]

private def stream1 : List Nat :=
  (List.flatten [stream1_0, stream1_1]).map (decodeChunk 11 256)

private def exportData1 : List (Nat × Nat × Nat) := [
(1407,0x20206020000021600000000,0x0),
(1409,0x20106020000469600820000,0x3),
(948,0x20200000014021600000000,0x30),
(1410,0x20013020102000000000,0x3),
(775,0x5000000090004442,0x8c),
(1206,0x2100f080c60,0x30),
(1411,0x2108b008820,0x8),
(536,0x109000000818,0x30),
(1405,0x20000010000001c4,0x20),
(1413,0x1220000000000828,0x30),
(900,0x10602000006010601,0x20f),
(719,0x400100000000409000900000,0x3),
(1414,0x400008284e28068000880000,0x47e3),
(736,0x1001b040000000000000,0x0),
(1415,0x12000100000005a,0x60),
(737,0x10009146000000470000,0xf),
(211,0xc2165b44090009dc101,0x1e61ff),
(503,0x1001840110000000940000,0x11f),
(554,0x1100008040005000000000,0xc),
(806,0x110000000040100000c000,0x3),
(817,0x100000000048180009c801,0x3f),
(757,0x103005035069c800f4e800,0x19f49ff),
(1213,0x82080088000000,0x18),
(195,0x1a40001326030a400600000,0x37f),
(120,0x900000233059a8bd9bdcee,0x5a980fe80),
(803,0x10003000000452,0x20),
(40,0x1010602,0x18),
(1412,0x100139009819200,0x91c),
(154,0x5100018106ee,0x1100),
(89,0x1105310098196fe,0x141c00),
(599,0x233051b8bd9bdcef,0x35601fd01),
(840,0x5402000000001446,0x100),
(1210,0x426000000000002c,0x70),
(380,0x10000c601c0000600000,0x21f),
(381,0x101000fd724de600ff4801,0x121367fff),
(386,0x200000000000000000000000000000000000000000001,0x0),
(962,0x110202000000000,0xc),
(1053,0x120202000000000,0x8),
(1147,0x100202000000212,0x20),
(1149,0x21010200210,0xc),
(1150,0x1104141000000000,0x3),
(1151,0x1303030000104e6,0x1880),
(1154,0x18000010800018,0xc),
(721,0x420000000002c2000002800,0x3),
(333,0x20000000002c2084002801,0x1f),
(1117,0xc0000442,0x18),
(446,0x8288c0006e2,0x100),
(722,0x20000084002c2000002801,0x187),
(838,0x90001030000004f2,0x280),
(921,0x221000000284,0x28),
(569,0x5100c08106e0,0x500),
(563,0x101004a0,0x18),
(902,0x200100000000700050000000,0x3),
(302,0x108410c000040040000,0x3),
(186,0x200020900101e4,0x40),
(214,0x4a0000010100000,0x3),
(384,0x200100005000700000000000,0x18),
(336,0x80180000000001d2,0xa0),
(385,0x10c60000000600c01,0x21f),
(402,0xc57c383800700e19,0xd3e1f1),
(489,0x102000000610,0x1c),
(628,0x20381020802101ed,0x2901),
(298,0x4030000000000052,0x30),
(314,0x100020800107ff,0x1401),
(526,0x10204210,0x18),
(74,0xa00001c0,0x18),
(77,0x80704210,0x70),
(605,0xa00008080000a,0xc),
(460,0x182018004218,0x120),
(565,0x500000000000000000000000000100000000000000000000,0x2),
(773,0x24020000a1000000,0x5),
(774,0x9020000000000610,0x1c),
(444,0x8200850007000000000,0x47),
(76,0x80200000000049de,0x600),
(463,0x1210000006800000,0x28),
(603,0x203000000184,0x38),
(171,0x8010cff,0x101),
(440,0x20200000000008fc,0x100),
(65,0x8010dff,0x101),
(473,0x800804c0,0x18),
(46,0x80108ff,0x101),
(604,0x201000000184,0x18),
(611,0x8400000000004108,0x18),
(68,0x10000000000000000000000000000000000000000000000000000000000000000000000080108fd,0x401),
(209,0x80108ff,0x201),
(508,0xa02010002c2008ac,0x1200),
(568,0x101024200184,0xc0),
(572,0x40000000000000000000010000000000000000,0x0),
(602,0x11000000004010c0000000,0x3),
(232,0x1050e00f85ab4d1144402,0x3ec9ff),
(329,0x40000000000000000100010000000000000000,0x3),
(328,0xa40030008800090a,0x541),
(335,0x20100184,0x18),
(398,0xc0201020c3004928,0xc00),
(454,0x1000000000000000f0000,0x1f),
(567,0xa001e0000000000140000,0x3),
(676,0x30000000000a000a20000,0x47),
(677,0x110000000000a000b00000,0x47),
(540,0xb000b0000000000050000,0x27),
(681,0x8024000083040104,0x80),
(256,0x1000000000000000d0003,0x3f),
(717,0x90000002000a440c84000,0x52e),
(725,0x122000000828,0x30),
(765,0x11000000b000a000000000,0x5c),
(218,0x8000000000000000000000000000000020000000000000003,0xf),
(658,0x202061600000000,0x0),
(506,0x20000010000001c4,0x20),
(201,0x80000000000020000000000000003,0xf),
(415,0x10008c60182000608400,0x107f),
(439,0x10023042204000000000,0x3),
(251,0x4208020000000008401,0x47),
(441,0x2002302a102000090000,0xf),
(276,0x20000010000001c4,0x20),
(284,0x23442344000000000,0xf),
(442,0x410000000000d000900000,0x3),
(443,0x840040100000010c,0x60),
(397,0x104610020000000000440000,0x3),
(119,0x10000000001000000000100000000010000000001000000000000000010000e0909ff,0x1f8c03),
(176,0x401400000850,0x28),
(207,0x100002000302020008000,0x1),
(230,0x40100000000100000009400,0x27),
(277,0x4410002a02a20d800b30401,0x10eff),
(249,0x23442204000001400,0xf),
(311,0x100000000000000000000000000000000b420021024014188,0x6a10),
(341,0x80220000000041d8,0x1c0),
(356,0x20036402440000000000,0x3),
(458,0x4000000000122600649202,0x107f),
(264,0x300000000002000228002,0x4f),
(462,0x2b40a2040000010c0,0x45c),
(394,0x14300c2a42a259800b000a1,0x20f79),
(190,0x2000702000000000,0x0),
(294,0x3020880089e4,0x0),
(187,0x100000000000000000001000000000000000010208e0909ff,0xc0c03),
(354,0x28040850,0x28),
(607,0x40200002402244200000000,0x40),
(310,0x2b40a3000000010c0,0x454),
(301,0x10003000000001c4,0x0),
(434,0x30612041000000201,0x10f),
(654,0x4014010441000000000,0x47),
(643,0xd00010060c000c00,0x300),
(28,0x10000900212d600141200,0x200f),
(655,0xc010005000004018,0x80),
(233,0x304610020000,0x0),
(497,0x100100000000304000000000,0x0),
(217,0x1000090003254001418d4,0xa0e0),
(495,0xf4247040b8211868,0x30a870),
(374,0xa40410a620a284000000000,0x2027),
(559,0xc100080000000000c90000,0x1f),
(263,0x5200000016280000,0x53),
(275,0x26612441000002201,0x3f),
(361,0x401940100000000000090000,0x3),
(15,0x10000000000000000000100000000010000000001000000000000000010008e0909ff,0x1e0c03),
(131,0x5000000008200820,0x30),
(144,0x12801a000080090000,0x7),
(165,0x100186a31c20300000000000,0x443c),
(170,0x5220000006024198,0x500),
(169,0x10000000000000000000000000000010000000000000000000000000001000010001000aeeb0dff,0x6a02a03),
(179,0x100400004406,0xd),
(198,0x80009fd,0x81),
(273,0x120000000828,0x18),
(184,0xa0000000000001c0,0x18),
(224,0x1000000000000000000000000000000003006100430010000,0x201),
(237,0x220000000940,0x18),
(254,0x1000000000000040000000000000005,0xf),
(250,0x10000000000000000000100000000000000000000002022320006010000,0x6d1),
(312,0x1010000004a0,0x18),
(108,0x2020030000000000,0x3),
(305,0x10000000000000000000100000000000000000000000002300030010000,0xe1),
(24,0x20000000002000000000010000000021000000002100000000210000000000000000000088090dff,0xff9807),
(236,0x20000000002000000000000000000020000000002000000000200000000000000000000008000cff,0xf807),
(368,0x1000000b040b00000c000,0x1c3),
(295,0x1c29400900201c005,0x40ff),
(351,0x2400ac008800000000,0x3),
(375,0xf008000011280000,0x142),
(426,0x411000244d000e52,0xc00),
(452,0x4403e403000090000,0x3f),
(432,0x20c21002300000c000,0x21f),
(309,0x28020800012a28,0x20),
(371,0x4300000000024a0,0x10),
(147,0x48090e22,0x160),
(392,0x800400000220022400000000,0x18),
(399,0x10000000040b000b0c000,0x1f),
(148,0x105c518300011210000,0x1a83),
(372,0x2000000000000000000000000000000000000000000000000001054108000008250e42,0x90e0),
(242,0x200000000000000000000000018010b0900104a0,0x1048),
(199,0x401802100000085a,0x40),
(406,0x9100122011002028,0x440),
(205,0x20000000002000000000000000000000000000002000000000200000000000000128122099010fff,0x7a41105),
(231,0x200000000000000000000000000000000000000020000000000000410a112419410f67,0xc48625),
(407,0x20000000002000000000000000000000000000002000000000200000000000000128120099010fff,0x3d21105),
(430,0x20000000000000000000000000000000000000000000000000200000000000001100000411010000,0xc9),
(92,0x120800000680,0x28),
(257,0x4800100000000442,0x30),
(318,0x5028120051190f70,0x288),
(12,0x20000000002000000000200000000020000000002000000000200000000000000000000018010fff,0x1f9105),
(118,0x10100000000004a0,0x18),
(51,0x20000000002000000000200000000020000000002000000000200000000000000000000008000dff,0x3f105),
(63,0x804004428402000000000000,0x87),
(181,0x202020000001c0,0x0),
(143,0x42100000100804a0,0x18),
(362,0x800004428442000000000000,0x8f),
(304,0x104018c000000880000,0x3),
(451,0x80430442e3ea658824b08601,0x8106fe7b),
(464,0x80430540e3ea658824b08601,0x8506fe7b),
(168,0x200000000000000000000000000000000000000000009000020092050000,0x101),
(172,0x2a02000000023a000,0x11f),
(160,0x2200000009000900,0x30),
(244,0x8000100004004518,0xc0),
(260,0x4010009400000850,0x48),
(316,0x8100008080001000900000,0x5b),
(323,0x28400000200018401000100,0x120),
(238,0x10000000050900090d000,0x1f),
(241,0x10004e20e609200fb09d2,0x1233fc0),
(420,0x5000e0000000b0000,0x47),
(350,0x2a00000000001c0,0x28),
(255,0x8080000005800580,0x80),
(324,0x8100008090001000000000,0x2e),
(94,0x1210880d000da0,0x1d00),
(223,0x400a000000000828,0x28),
(283,0xd0a0001090000818,0x0),
(253,0x10000200000009e8,0x40),
(337,0x100084080000,0x3),
(185,0x420012000c000c60,0x80),
(75,0x20000000000000000000200000000000000000020082010000,0x30),
(221,0x800100000000003000300000,0x3),
(41,0x20000000002000000000200000000020000000002000000000200000000000000008000088080dff,0x1f8805),
(64,0x50000c000c00,0x30),
(80,0x4012000009000d20,0x1c0),
(52,0x20000000002000000000200000000000000000002000000000000080080200ce698dff,0xf40f805),
(114,0x1000050a03b80000081ca,0x5320),
(25,0x1000000000000000000010004dfbe7f9040ef9209,0x2195076ffd),
(123,0x828002046804e8800000000,0x3f),
(126,0x100007fba7e8800320000,0x3954ff),
(146,0x10000102030200000a000,0x63),
(174,0x202900240616241a00a32201,0x67f),
(180,0x200800002100010c00002004,0x163),
(115,0x42108400000000000000000000000000000000000000000000000000000000000000000000000008000000,0x0),
(137,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000040,0x1),
(139,0xd00812000908282a,0x2100),
(140,0x9100120011002028,0x220),
(153,0x810800000000200a,0x30),
(56,0x1000080100ff,0x101),
(182,0x5020000000001042,0x28),
(31,0x10080200080100e9,0xa1),
(57,0x10003000000001c0,0x0),
(188,0x3046000010020000,0x0),
(69,0x81818204280,0x28),
(191,0xa4080000006107e6,0x4520),
(192,0x100906e0,0xe0),
(194,0x100000000000000000909,0x1f),
(197,0x40000000000000000000000004000600000006,0x20),
(200,0x90000a000383888201800,0x1807),
(117,0x6404612000000d60,0xe44),
(189,0x1010c0000000d0101,0x11f),
(196,0x1800002030202800000000,0xb8),
(204,0x10010000a000300000000000,0xc),
(43,0x10c000e000d0101,0x1f),
(166,0xe008000009090c40,0x508),
(72,0x6008000080480000,0x6),
(70,0x58000c20,0x30),
(90,0xa008000009090c42,0x610),
(158,0x6108420800000000,0x2),
(175,0x7000000070002800,0x1),
(206,0x200e000a0000200400000000,0x3),
(208,0x800600100000000000000006801,0x8f),
(220,0xa00000000000094000002900,0xc7),
(222,0x8c00000080005c640c000040,0x2708),
(225,0xa400100000000000b40000,0x1f),
(228,0xc10042300e200400c90000,0x3f),
(226,0x88810042b80e728400cd0206,0x6123ff8),
(247,0x2100000000005000700000,0x47),
(14,0x2428000020210000,0x1),
(58,0x1220082004a0,0xc0),
(149,0x60081220091805a1,0xc41),
(78,0x1200081804a0,0xc0),
(86,0x2200881001c0,0xc0),
(216,0x1200081004e0,0xc0),
(4,0x10080200080100e1,0x51),
(11,0x90080000000011c2,0xa0),
(47,0x1228000000001140,0x38),
(79,0x85008180000,0x1),
(10,0x10080200080104e1,0x1b1),
(39,0x1220080100fb,0xc81),
(130,0x9100382819380de0,0x8180),
(135,0x71000800392045c2,0x40),
(245,0x91203a38193905f1,0x2a0681),
(248,0x6008081d0c40,0x58),
(134,0x1100382819190c70,0x40a0),
(258,0x10000f130383819200fe7,0x340641),
(35,0xb1100828190106e6,0x24080),
(129,0x10000c40018740033df88,0x203f70),
(34,0xc4005870923f5f8d,0x900edc1),
(73,0x1000000000000000000000000000000000000090001200080104c1,0x659),
(21,0x10001200000009c0,0x10),
(104,0x10001200000000c3,0x13),
(48,0x20500284,0x38),
(268,0xa100000000002402,0x28),
(9,0x1000000000100000000010000000001000000000000000000010000000000000000010001200080100e1,0x3e53),
(18,0x828082004c0,0x0),
(61,0x1050000004c0,0x28),
(71,0x80000000000000000920a8208000000000,0x103),
(0,0x10000000000000000010081a28080104e1,0x4a23),
(17,0x4e120000000208000600401,0x7f),
(36,0x1000000000c3800390c01,0x107f),
(54,0x2002340a000000000000,0x0),
(50,0x9e500003c0a228606630000,0x8047cf),
(62,0x808000009c66281c00fb1400,0xe8a3ff),
(6,0x100000000000000000000000000000100000000010000000000000000010081a28080100e1,0xe513),
(23,0x100000000000000000000000000000080828080104c0,0x308),
(59,0x8008000000c000c0,0x30),
(60,0x2100008060007000000000,0x98),
(82,0x8000000000007d3881084e18,0x5a1f8),
(22,0x10081a280c2105cd,0x1a0c1),
(2,0x420000000000000000000000000000000000000000000000000000000000000000000010000200080100c1,0x29),
(7,0xb008116800215fe7,0x50f601),
(13,0x1000080114e7,0x1c1),
(16,0x201a000a00000184,0x0),
(29,0x1800000000004280,0x18),
(1,0x20000000000000000090081960080101c1,0x3051),
(5,0xa000090009000284,0x180),
(3,0xd01819604b610fe3,0x2810f21),
(8,0x10000000000000000000000000000000100008010104000011011,0x8f),
(19,0x1408042e3c28201000f60000,0x201cff)
]
private def exports1 : List (Nat × (Nat × Nat)) :=
  exportData1.map fun (i, bits, signs) => (i, decodeClause 343 bits signs)

private def stream2_0 : List Nat := [
0x9093f4cc31c1b50f8eabc5c1014ca0a5346c2015103e84b5cb28a0794568897b19e3bf5da26226687ee6625b3a73edfbcc48c529a03e4a55a622bc9053333833a53b0a63f8765e6d45a68fdbaecfdbb9c044741d96cbbe2f34fe9aa9ea84a718075fe90d3350cb8132811c3a2740513b44dde29e00714aff48699a9ca9eb69da424f9b853c69ee1f71dd3b6a2fedd6c6062cefd21a6627ddf0dc00714d3a53b2afe9a224065c65e6430859dd0e554172b8602802138bc9a47785e6da722b83b079f126b44d4eda8aefa96d3408a74d4550b1ed38822e04cf0e89d01a72d2aa2b83ba6cd451141bc59d19c271a9b18c0c5a424fd331b841b02e80003b7971d808f894a996e43b9284d4b81cb55c940a6e3d98019534549c50e0e30c00e43c7361e98708784c874863419698880ecb6f2e344013f13d53873f538924804fcfdc7e89311687c9fa93e0888b54f2d9,
0x18a983a4a292590aa47f4c94530f20fea7b881d45b3c741d9205df088a7f101b7b863fa7640ea288f4d8397fa4a2927b90a1f52eec2cc46547b4cbdbac406a288c849fa66a1c1c5a66e05c0294ca0570e82901e9ea288fedd6c6062db7c849fa6637014a0553a1e831cb813282901e1e0e191088888b4ae0ec1e9adff21c7b47a1a8bfb75a844d8e5c06b0ef0993dcd420a40787f48c5555920b5a0a0032732e648e8269088b4f40f324a062b6aabf55e0ccee7b45aea288a0de2ce9fb75b384e320533153431818b6df2127e99a9d0dc163a0d8174d78fba855e49979cb79032a3583dcd4205911a39b497de21d21921e327126e283f564e9924b84be18a40ea2c1c2066218d0f90d01b7a02dc9280828b8d101cf4c93da289f89ea4e1200718600721e3870a70faea71249909f9fb8cd12674d1688887c93c93e0b540ea288fedd73f28aa123fb1c3071ef6f,
0x14f8a39430d151208447c9cf6e451cd45d2fedd662927127438c3902fd2f11104f4380459fbc454ed13c70e4750e0a389f03e4a39ba55ce04a6629350c74b88908b223a8704d888a909af4456a2fedd6c88e90c90e9541a7a64e68a99293817e4b89a88789dae1e9f3515070caa4f3b5173e4a7ad2dcfb24a12fb7eafb99502ecbdbafffae18fcd78583514476f9093f4cdfb759b82c741b02e9acbb6eaf247f65e79063832a9a868afac9c49d40e0e44bc0b03c43c67fe97c9714dd37b0711652642fd0e09890f42b82c04749b02c1b439f9642981455331fd7e7d9bab2f50536f44048a53434549c0c30bf44453869942d35774d1a8adc9cf42268a93818678e2209fa8b0e46ac7c85db7273d089a2a4e0619e3888880d4511fdbac96b2814558d69250d64bccd5cd55264c88d1cda4bef10e913e559d3ec18c9f5e6d52854484911688af36ca27204c48c50967f438e8a663b2,
0xa28550dda8a23fb759b147e03d3a20533128d13f4cc0bb5f7535865e51cd454bedd77765e4d4d68d197ed76de99a8724223e4e7b7228d69b14849f370362d16035e59ea742ec1f06c9a9b1691116f5663a2625f092551e5ff785861e9c620cf502f1a45dd67517f6eb62aac94e51a4e01e0229b61e422e1d9d1e28352b384e31b112a8cab0c90ed26b3ca604fca002f4dcde559d33082a27cd7a7f43a60362dfde0aa9e29bd45acfeeef94d91609b1dde2998fc8f724a2b3b30538d4e87a0459b3fa1d3353626ef07e47b92514dea288fedd738cc5497c814de521cefb7826b2ed0dcdd80f2c82b83f87cfcbeafb995537a4aa3cbd367efa8a22f141b3a7edd6ce138d5940a6626b477daca9c29b1604beffdabb7736234a35e6aa4d65d9941b7b0d7e0f84051c6363568726343e49d86e4940e7cbc21113d13c34549c0bf4444381167ee9f0a343e559d45,
0x1b7a202218f824e09ed14f68e41a61c6280bac9cfde572abe628e3383d065d9d1e8a99a9d8531fc3b56769883ec74d18d98e84f00f5d0b980918b1bed510ac12c8253d309290a39a8b59fdbac3ec74d18d988974251c77cfde9f84ccec7778a66a783dc14c7ee410b3b34635457e35671e2ca71811c71ae3cee84533559d4511fdbae71a980ae0bced8a88b0f40b0a1b842815c3b3135a776d654fd490d5af4cd0e497cd54d5d4fda7b4aa5bab5d978d629fb517f6eb6746709c6a6051c9897c248258cf13da05ec64f976bcc695318a3e1e850432eca39a8a23fb75aa231520de2a38a32acb19dd3e37653f2052f337837928e6a2944079ee86e59ea7427e0d8f18174d5bca5029ba9fb6601911a39b49e21d2267a9f376f160a60d2880e788b3c4fd0c6a288fedd6c54a390dc814cc5115b793f4cc0bb5f7535865e51cd1604be51add442cbcc6c6b4d788ad29c07,
0x7f3db1c390696f1703901b153053a39700eef8a5076803a143e2362d4578a0d808f89b928525d9359405fcbc3be13e0bb7953744119534549c0c050e3c638d1209910e10f04751250f4ef9a8aebcde9b98d1bc95705d6a0bb8d268a93818017e4c64c823a77cd35434655db7b9e844d152703002fc98c990474ebea288fedd6814cc4e5c97c4fc1b4bb1da00d060bb97688eefbacbb26a768cbc0f96e419651fd8e0f6c69120e5d2127e99a0e0caa6a1911a39b497de21d21a2a6e27124e3ea2fc390970e5da6a868c2386ac655350d152703002fc390974971f572ed4511fdbae7f43a6672040a4be66277f77dd65d9353b465e01afc1e838ca2ca6de3fb1c1ed8d1cba3fa6859868aeee4e2219c836200d5a2184724e0ca1a29cbb6021c829d0b7a143b859da26b0b0bf05cac98da6ec69ddaaf10d169270d14e41a8bbbfedd6768ebbc507498e5cb345db903934ddca98d101957720d876,
0x5c00b71a0a1b169ee1f94941886a288fedd738c6c54d9161704fc16ef8620815d377d2f8bda438f6768e40459bb7f4fa7b49921cabce41a8a458e413fa1c043be5374cc5bc03d3a4431f03f649c37250a3451da26ab50bf55cae908a6fcfa0a6dea6f416e37b477cd451122cfdbae7e81543662a664be90edd4ed197a932829df194016e372031093bbf174d4f72aae1636720d113882de77d350795d15b1ecfec70ef9a220b719883be9a83eaa5747407b928638720d72022c2de22cd059161883906a2889b17edd69905b413da1883422053903313bf4c0829214beddf753b44d5979e283079a31ad4658d9cb3d96aef8d0c3d033c38c2fd28c6c5a8b2f03804d88b8ef9b3f72077ca1b906a2c045a6829c387ef69a8a2369a053be5ec7b72e4bedbfa6ef9bbbaaf2a55263976a2fedd74cce41011c3a0a07ee41a2297dbb9da3c5074991956228a,
0x30a79a6a0f84040ce46d88b0bf2420e7a7f42cc1cc710b90c1c2f34ae71d03a8b0b0813b45f96a8363429a62cffd668173faff1f150f7590c1c7a5b91979911a39e21d210c26eb9edbc81d3dcdcd609eb6db22c1b69fc8699a0e286ff45a836da8a23fb7591620535a3554ddac9aba001350796342c20c1722cd8fc3585ee4403d9de24b190c1358905fb1a1166a288fedd71d097c815bab2f1951ac47e3451edfb24e20021024ea2190c38f1212b836da8a0b71fedd6828881218fc4be65edd6dbd3b441bc7ff05d669808f8b7510b8e4a1979352e059c32a5fd0cf6d14c6927112143881d45116767a4c0ccdd3fb75bbf2060759b9f6ecf1d0458e64ce0f40a17346747a2736a7873814c7f1cc6c46207b8ef803b724941dc2cb80b78b29cb63bbe193483b43946506deaaca045f9ec052f0cb0eb93d0db0d632d40232e45e4b939d30d30e30b5b759d4590d335a6c7,
0x6c944831f13afa8b03fdbad578b9816e341490a5f1f03f671e16594d11a230c10018b90ea143da906a2661e7f438197617302f17a22b390013fa19771762974091732af62c16bf54aa509ce2f6001500ae2060f30a4d5e6b39b06cce8ce10c08159c4328129909fa0749546b38c74d18d98e84c38559312f2096302ef159cd9283b858c74f9bab2f30e6f4e625e4185805d6734b08ab1e283b182fbab2f4343223473692fbc43a44f974f50c985a3a1869e28359cffd8a9e66146113fe9a19696216150d86b6998d592f997b75616d4578a0ff6eb05fff682dd58a9a11979e66546b061460d4040b7aa68668a68859cd1178a0ca2a84966bff3fd0cf898e0a9250280ba7a4581f2c62c22f432d78a0c1759add5aecbc6b0459aa88c54f141ffe36da8b6727ab9c0047420604bbf80f46073f68e4d4ed18c1a42aa8390b497fe86481d11800,
0xd64b68c41c19286aa18dab9ccb4bb2ac9283b858c7bab2f704d198aa42f358c3aee39906a288b0b3995b7fb7587de5aed685706b0c70d6476d55696ae3dab6f63a0c82db63db7af9dad283446db73f54684292c52eb6f41ee68548a8da8ad1075c75969aa349f25f4860e3877fa7196a29769614c829739a3443cedb54eb6f4eccb7f9ed39a6bce108c518aa731f96da4cb9adbd55079b441d83ca914ba940c5a72a5daa5ce68938fc52ed3aedcfe4b2979b8ed11a8a23fb75b442af20535a47e48c6e5ac9aa9799ab94bb7170c0c486405dcfe86a5d08521d39ca7c7b57f9906cc81902a01906cfe865490840f53e52ed4511fdbae730ae1028bb3b07b5a39a3597d63f1aa926d5c640a5c97de910f0e641a8a22b2479cebda7e9c6f8710b9a6a288fedd64f5738e8c5a858e655f575d8781ed5a20b9816e341490a5f1f03f64ef0b2ca732,
0x3ec3af01a8a072ae7e8c48c3b1c165cc5c07b9cab02f639a066165947e9a2306c640c75603daaf71cfd163b727e9af41120640674dbcc88d1cda4bef10e91388641a233fa1c1c2b01fb1edc81e83516242022889700ce9b926b0ef9e7f885cefaad02da2a4e06005f2748c8351447f6eb41067a23cbb70b3c205331204e7dbf7be63d539d49612c141903d02f348c49b1d7421207617312ac828d2b9560a1eab77593e65e9363ae8288422abd06a2b5f41b35e35d4a53d05b656064057320ddd482cbc584559051638b67a0d92065e2beea640e6d230e7126d084e75a75875d03738d113ec638a6629b9b6db706cce9258588ce0d5989e214b0c61f68c449c652a668c83506f105edbd45fdbad02d68d10d656d92d9d47fbcc85361903c9a4116d55f56ae7325d4ab21281d928858c6e65a5d9904c4bdcc9e675c71d38c6641a8a5dfedd66290a0d6939,
0x4063b231672cb296c27f038d54a13406ae85c6b2a166b68d89f06b866e1b026866c78d229f912a93009109f88f13b2558a9891356c0ca96c3514d8bf6eb40885662250b1251d5b706d0e0aba031f34e57b0d8b4477565e35632a7fca2f78ebad834430e7e903856d45ddff6eb57c7ced72ab60874bd933081c73dd13b85add1d91803965953fa1681c3408d8a329f01fe26854c9f25f1f912313b09f8a9a8c25593008f16c346e06b93b11b08608693293b351557f4da680c85d895ecd45113f4fdbae5303e8b411d91802ff2dd3423c6867c4ac0af43419ab430c00c342b2be6c4e4f813f0dc1342452bd6a2da681caba036267285de989043a9fd0dc65a87e9a227e8af4d10c494f0a101d5f1d785b0ebd87b939362362d45836b6ed357a87040ea52e8abd6aae539fb3132bd7a672a19ba174002bd6a2ccc5a676881dd1870d3562b0a1c306a288fedd7bab2f1951ab3fe51,
0x136d54cbd376aedd4c29aca4652d6ccd0bdc764774990805344785d04343d83419aa4010d6cf846c51913413e33735c0ff0d82433f23360c03c64fc37c980fa8434a0c435a83a1658e9f08d8a321fe7c626827c66e6b848697c7e466c27e4aa23c54c8f3617a858caa7c15327c26c9bd11c4f44bb8c28f65f9ab744d11b0fc89183f84fc4786152084deca4e78ec8ee16b1ce58ff3e34be2761374612ac980478479a8bfb759b133148a043341221fa41b17e5b70e0aba031f34e57b09134458929e142039ab1951fa3aefb09561cfd377757c50cdcbf2938a72fcd4511fdbad5f1d75c4c4f467272885c81c5f80fdbfa4a695790e8f81c728084143d3e0358364a9a3217e6a288fedd680cabccc4382e21a620de30359a3e25fe3b5b072cc215729d15e9359405c4d11a16a1abd2b02d869ab195145d757c57cd457cb446d72bfb75a1d4857b2999ef26610380739ee8bae770ba40,
0x8f351447f6eb40821a23c622acd433781b8cb986ca72bd48410b7fc173729aca190d6a2da680cabad534549c49d46c44e0d90d96a28891e30f03718871bc307edcb6a72738841440ffba51b93a416a50d8e570479a8a5b569cdd0198d1572dad11dddaf1ae88f313d139407edcfd08f351444fd3f6eb8584089b9ede48f896f0bb89b79023c78871ce5e32880fd35c30b0534c687c52813e10885007e9a226185dd3f26f51447f6eb40668255da109b23c6305fe3e07ec88699894c2e162101a18bb59ae3d0e5715808f369988f08f344606e31096d1ca4df6ec684de8891e4dc9b30c308548a74789ca3dc1f103d8d0a6a53280af4479a8a23fb75cfe86e5cd04a94ac12968478abd1f10f60d034366a30030cf1a86137a22ab9804fe87414a94ac0b6142d4992b92923cd4511e2b44655f3fb75b5e21d567bbb5d486998c20c1a7f438382fc340406,
0x3be1fa1b962d42c72e63dab039a1604ee192b42de7e5a9070ff58bd2ca2c085ee4e70b0344716a847bc5e87effa111fa6c1b35e35d16d5b66407b4bdc03799481854dcb6b4ee160bb9603320d4511dd5978d58ca8b69df1a28c824e24e8f6301088ac1433627faa1e280d4d160b6b444e50bb8721d226c0d8b4b98c2a00286f34d50c36f120c68641a225b47b30c560a196d69854003cd355fe430dbfa58d0b6b6659a21ae9af08f34469488f0b68c818777c2de2e079d36a1639ab537b6db5e41b2a535d1da4303ce6e614641a232981b0e7656d96d6a2889b16eacbc6ac654ff91e40ddf0b79a28b81df79c9c50d8f2743007a121d0892f0768729a9afc7226c1161d20a00bba5708f3445876bcdddae88f0b68f6ac0ab94323cd451130a8003947983f6ebfc768c00abcc684fbf720e86abfa60e0ca9b918b10c1911a39e21d20c839f36cdbc5b5b018129b268e,
0x11f451a4e998a7681f466e87cc60764649279fbc59422e7b47c9498a1d45a6ff6eb75cf81fb03f55db9216594818e5c06a24893943e0595a284d50ca2011a2a4e143a8bfb75ad931235a32800e071aca2ecb0cb45686a8dd8d55376f06ae30a6f479b7b30116049c32e37c34525515a6bc630099098c474581a8bfb75c0235a49c32e35934525519437c37635537b37835737a15a6889221dc2ecec4dcf2ca6de0c95a3be2d416f3453bef393839418078eaa98c990c04474489a8a23fb75a252e42fd3413ce7f10cd08568d0cd74d78d81cb928ac8b0500569a6150d1372b4d43e77c5a82de68a79c9c2200c03c698c990474489a8bfb75a0410d77603c7d14693a6629da07d19ba1d2241d944f49df34e8f70f16503e48b90d6a2fedd74d9f02ae80dd19ca1f3be21034549c0c03c698c990474435a8b33169aff20740e9bd45112446be82a01dd721a662a6c8f3a3392daa50,
0x899035e71daea570bb8913444b0b355965f82f2b8c68ab8ac0ef8c74222ee54264468e6d25f788748499a73e13e4a9a302310d61a7a8a22cc44790b92a8c910b08ab3f7b19db0e2177cc6cb98b80b530d7f3974849b9c3a5705e68610beb5e74dae891360a80762a75de6ddce61785f51447f6eb9cc2de4767a71b3c18b30ece93f83667030a90a7b29782203e03e2a6678b0d377b0b3b21a28a2a401d0d66888351445febf6eb85d9e9c6cf0c3b3a41b3381ca1851360fa0285821a3e285f617280e590d69fa2111721b91b22c634549c49d42250142e7c59a9614fe865a90be88bc6ab8de6ba225d8661676ab0ac0e5b1e8638ca7c5dc6c469b770b9102661154e823723b6a70bea288fedd773edd9e3a202142478a62a818f794f06cc4faaf33081d0380f45120ec90f98c2e38b1a0cd52288109a122143b1b11397ae2f517164f976434a1eec07,
0x559051368584772503693e97a82ede444003946939678f19272134cffa7219394940a6ea0256085f51447f6eb34e62a68290b421b22c671c32c687289334e72440ef8fd0c3aae5013430d10f60f50c13c63909dc2c8dd9310fe242110688a7e2440ed2a63ab77a7105c12814dc441a220d9743be33830ece869e88c1500eebb151a6f9cab446d50e9af20dab390d3335d30d1b22c618518451b20e7f4390a3b22072cd00a9098b537ce8c87f27c1fe89f0ba09b7ba1ae4684787e824e7e67ea9564f4152152d4511244fdbadbb406529a67c07c54cc368584c353fa1c1b16a30ee334f445e39ab0e211b4d45116e485cf7396dd9651a74e819e79ca36f4a042430d0da2fe872b8ac069e88deb0b72e6d0e525017f0891b0c68368369a2152aad5eba69b774e869ebfd4e4d35ea3e05f290f1d630913446173dc594e5864e52502110d39f9225283be1fa16a1b750cd3d,
0x1c3c38a969e462890f90b1ad3a7d11d3a8cd32f07b9a1610da1f21ed6e5669e5ae61946c21394d3e9635eb9a9f21ed6e78e59469ec14156179635eb9a82e7c9a7d3ea288b7249442cecb1af59f4cd4176f215259a2ca796bcefc72ee26e6698d1911a39b49e21d2126e342299ee7b6f0a96888da28c54a1241d3b0f4d8e37934d789641ff152d152719a73cd2159259e01c54b44677e39c41ca31a4cd4a02115014e55829bb2f4f869e88c2f3555c55a61d53817ddde6728f712912b82a5a8bfb75c0442f1d109989792a8ca526427338723cbb9f4152564a247fc6d1000173e4e3c2fa23631b405c82c3feeef8a58c3c197fd00054b51617fdbae5303990e8b151871d912cfc0728c060aa9e0cb0cc1e28327ca291210fae2d798a1b7436362c8529fdee14c28e0f92501bc9a6b174dcd30f6d0bea288fedd7399c3b3d35f11e5dc2ecf02a44aa3,
0x3b04fa1f30543df316c628c6c57a4852bdb4a045716f843b1a8bfb75acd45b3e56c90f99c242ce87fccf1038cf8598ec3c7040cfc3b1b4a895830859a5a167a8a47fffc1fdbad019eaa45aa8a919a1aba501aca361ad99b9ae19b1e31c64aa244d4511fdbae169af88f2edc3c3bd57ad881f339220244918a243e43b6548b2d3a12ab217b3fe53372f5e88b0f06d16ca94af0368489a230bf5c8c3eec657d092968363aecad3a17b14e173725687ffd7a8a22489fb7592b3d7ad9e1f3b5caadb30ece8ce14845d0dd9893b6b6dbca4f9bc183295a8ca42bd7a8a22440c3c1b1be45b2b01b92cd7ac56ff80df324b8f1bd7a8a2269fedd6440d04c60ab8d0921299b91a94974245017d5a1a3509135c6212d4220d11dacc530ed74d7869e88c2e5ecab821152d45fdbae570a681cd0525d090d09f56868d485f51617fdbac3ec74d18d988974299040e23cbb,
0x2d8a002cf51cb3718ec156424f1beb090f25716d9047634bcecab09136f562e3fe79e9dc63b0559095269c98a4bb7ef06c59e88c9442c3231b1c1ca71e570e22500763610897f7cbdb7265bab2f2074bf8c4a73a7d45fdbaeb28150cc669ce7ef7ccf587e6420a2169af8bb70bd570e59aba3101563e673091d810cc311725c513c6ace8ec2a45120ec68896621da97b4c311725c6a451a023c694884a9a150064b3d39b18484761f7633fe54892e7fa9cbc974167a8a2321fdbad570d368229b421b911725c6a451a028d46861d8d45f5fedd7259321d194c0c94c387636f70c7e439be9d90f9828fe8c9a2c1019f2838a98a15cab04502ca584be115743fd7a3b1230599221ef5121d21d9104763690217637d9d91057e89f90ac71226a291ef5569a0418a655f276cc41632cf4468e18720c9f6ee764c548378d0400e513e43c8244,
0x2f67fa52b171db1d630676edb93e40ea288fedd70513207fd39878dc3a1daf8ff0934cb08ab06d0320bc5b49f2cd30642e2a54e85dd9768ea288c161b812a8e0a26409118b8b18ff967b6f7974e066662862461dfbe5c16f135c9c605e1429d20d883c76623882ac4d58a8ff281f5638978172254d4c9fbdff4b458e9a31b31d09871e7517f6eb68a04b364468ec0b243484bc505a509f9939a5a64a7f22f8b62812819a3a4483b43a03a8b96a2c597edd6c692fc38c3a43a0f8c9413fc3e4475efa332880b97bfa8a23fb75ce635f11f4e8814cc4478f3d38ec7a4b363a68c6cc7422622ac849e37d6121e4ae2db20bce88b0e494065ccb2e728c71c755e948a02262d40b22347166559093c6faae502d49a726292edfbc1b167a8a2325019732fdbacf5335638e3966d20c90828d294105b4b3271c44c94265018a9543eb3f9fb967ae338884ca03152a85014fd7d7f7,
0x37d15d47273a8a23fb75ce6206208341257a32980cc84c64472eed08bf9b28884b220836665686863fe913fd67bab2f42533833a33c33e33f24b24c1171575a2e9c0cccc50ae5551c372cbb4751445a3fb75a0833d35f11ecf0814cc4e752584b0507fd397ced4d35387db475144673fb75bed3417d5a10f1a350ff096865e66382acdd67793ea0265e55ecbd3131d3664b64e74451e72585093c6fac24154a7084c70c1923139d40b8c433905c63a4ce75144598b759de4fbf6eb8289cc41665e60c3882ede70847f2eacbb044e547273ba779b061d649f5b681d4598c88e7b05dda3fb759287cdc8d00aa5340f46530392c4065c662631423d998d3225d50bc2d06734d1d113c658e62c3fc268e1872a639edd650197a7c28c98325681e4801f216a7c87ca1e285f517f6eb43f0e81caed5830eb24fa0da2c2db05cb126281d45112202ce,
0xc23a3954421248387cea288ea6e7931c875131581317460718c824ab9f25124b72ae2f21ef2b36082ad4f51445cf17790583f55ca7a5e0e1048f80ce97c0ff902719ba1c02593169316a732cf9daba50f0c232af9d451173c37c2565dae8c0cde18c289243071a9ec8751339e1de1316a288b9e1be1bd4834947e4e2bbc6f07c47fc7e12b6cc81674754954c138c474475ac88da4f10c8cda8f14bc84a9a8a22e7947456077949a2637c23ad4590e93e73c37a5dc99694c2cf5164f8ca6f4449bef8a97bfadf50bb7e0f96cc57be73924930780f7f476292a983dff7f6e724cc88d1cda4bef10e913903b1aec88176640ea288ce339e20454bdf7ae82c9285e0f7f67f2541f152d45117ae98a34692827cdf273bdfd451367073c57b392ec42fa8ae4cd54e78e50d58bac81d45a5eacfc4971bdef1e7de737cc68edee13ee7002aba703336fe314,
0x1e2035bdb28df8f394a3d2ff4b7ea288ccdcf24388eba32981af81cf1cb1260485b809314c6824abc4e0fa2477ffc635856cff90422e26569b2b7f458248f4f917d336992b22e0a18fa6ad76566b9054359ad524949127515e51941cf0ef19492383dfff196e56c4c44108b48b8992e0a18d60de1ab24033e7bcb059b01ca490d87d093118123d45a6690da7434142e04c9316a28891d39e4e34c682c4c4abc1e419048ddb02475a8a22e787b45bc1e418dd97830247482c1fc1c11d6a2c8699ad3838a1f0e5c09923ad451173c5da37c256e8c0cde17c28924307133dc9ccb3a5a228ea5308346d93d45c9b9e4e34b82ed4a60718121c72d93d99ca60718073c72d1cd9320c1f64f5144683895a438f68b783c835331bb50f033331499ea28891d39e5cdf34c101131af04cb6d5d2d11475210814610820410abff585f3af99c6d4e65b6ae95f0300,
0x1ae13e4e828c56befeceb4ea56aa2ca3077ed77033e1d178c609d2919ae4cc078263649d074ea2b5c3355a69b49204d1d1d78c6092399945538263642689d474ea5619325564733d45111a21ea1ecfdbad1d1a09a11a18609e31c848e519531667c4504c0ea2fedd6f9406c9e4f4b810929b9a2a4e24e9f3b9389c9f08d826866e1706b81fa66c97c1821c848c7554e5093b85bb27a8a223443d43d9fb75a3a3411343423433c63903059348f27a8a23fb75d074164ae2073410d14a00f50f6176d087108e8d0ce378c7206098c24291a770b12a70a49589542a139d5ac84136123d9461646ed2107f327a8a2339b4db19023e4d91effbde59941b7946f30ca4f72547c87d6f8085e0c9ccb6d5d2d11474814be121082121c419c6f2c2b613d25bf51446701cf2635f070ce340d0412fb0321c6f06f5f9c9ee4e85a47123daba5a228e97c08273d298fc3e2858,
0x728ff9b23151fe61afd922791d298d0a6a82f94344aca032717d2ad1864c941356b3a55ae9fe997cbe767c326a99344eb40a56ba8a23b5fdbadbc9da9bc1da10290220b2f5749740369974ea2889d47e7258f392e16d9771a5b5d45116aedd5bc883bbc9f7edd6d60d64cc522d6d1a0814810cd17a9ca3a4ff4c8b116a5373a7444bb0bba729554e63055af7d8c9d3e13ca9409f0a6e814e88e33c73374ecf33a458a7c29ba053a3b59e435c33a27c01cd920989a059071ab53ca51854c93a091d3b3a09e8f882cca282c9a8485154ccfa098d920909a093b6a6b84f9394a315aed7650230a4e24e858b458a051d33c86b803bf44131b20b24f84e874666f1ba7514446887a87b2503f6eb4743ca68254da11a1a519e3164d4511fdbae9b9a086887a87b2501a111d0f29a195328bc728cfd02c5a4fc8679b26fa0e92d442468a28c9c49d1b241319f4f81342a704849db5,
0x5da0b0b7df9c921b3483493a751445abb756f220eeffb75b593314895635b20520433458e0b2632f59f43925fbc94a43a5e41911e2126c90f186a413b1a505ae03b272b02ae3154c9537255f40ff3069f0e8bc62f4974950464ffce81b23a751460bf6eb6aa65e6bacb1643576eb25ce928b5948b173083191e535b3345373683e81fed9c5d05d90b0213e08492c4a9dd160df71c66fbe23a7445580bba9b8ff182d92e95e59e35c90ba751444e3fb75d304044c732d3e881474ced0ed471d451174fedd6558d520d6ae582e138ce54713a628e9f449cc707905944871d4511419ed02f6992f05931a054cb56ba2363788b856a0b9d44cb3a459127059efba7515bcbf6eb6f04089f474b223a424eb5ad751445cb1ac1ca9ab8ea05c35144579ad398c5936630d30c9a791fff7f51445abb7578b7910777fdbadac998a45ad90290219a20b2632f534c326a08,
0xe9d4511a74fdbace497ee93a8ad6659e61998d8020b36bddbef188e9d2ee34bdfdf7f6a93daea288b576eaf16f2ddff6eb6b2662916b640840a668cac163a4f74107c52803d8abcb680cc607f9604f83357452488a9d3a8a231406986a4c686f969976cfb192031fefa13e1d178c6013513206587b36633df2ac4990d169265c65d13e12b8c60a9c4fb1953740a745e31c674ccdd3a517fe09a790d90d72741d3a8a23fb75d9e0a0910b19e2716cc74d300d60f53580b835748c4941d31564fa4c64398cf5e478e3a2f43443d5a8a2332d69d074c62dc964c67ae9309d7ff93921acd45113a8b4e4624a1028ab087319ebc8f0d16a288b796effb75b782054164c67af3790d8b967901bcba106d06ce420b8d0720f7545eb51445d3fb75b963580b84e33953574941d34fa4c7059319448e9d451174fedd75a82f633a8996da8b234724e0b2630d31f7,
0x17e13a4e4b23387a8ea1659bcb756ae28bef4dd22d64790fa07fb3435b2d94f8744719e38a84aac8f6ba8a23fb75c743a5cb1ac271b6ae54d5c760f2449b9041ac7b2639bef8ce58e606720c0331c31a6383d6288380710cad7e6a9fd06ff57fe38c4146fe6807b86711c91d05b09687111e9d3b0103d83d9a8a23fb758b84831d37c731c041041046f172a61308f8f60b2821d7208d451172c6b02c684072a6ae419d43967fdaeba4910ec1f37dab161ac8229820207d1d3a8a223d9fb75a232ea0fa3313784cb6eade8dec410fe4c1208d4511616fdbacb73da90c8300d730e50a21e39e21e32689be1249250668823514460b2821880f3a151d79be7105f3941b8f66fbe3e90103d9b5daea288da681531ccb0fa6c1650439a5111fc1a633e3d9a8a22f1fdbaeb56f26f040a82ca083e2daea288fedd70b108058c8355462c72fdf3faac3a60226340a996,
0x2288fedd682cc64f242a0f20c88f109364878ca4ea0c802c93271d421e4c93793576eb4dcd6522fa07fb5b3342174f874679278bc22a1a8a23fb75c8616921e1d4265bc9abb759f0a6e6b2911ae7d06b6668e88e30e40bf0b604f49c4f977a552560ee0c60a826a26413411c28a27a0b30a86aa6ffca11b20ee4e85de4709ad77e8e16d5534aa4acc8c5b365093cb23dae93e5dac91af00e71da6c38ed4d705173988b3b223473692fbc43a44e259f4476ae993282c64468e6d25f7887489c87ae2449282c68586389f8daeb1d346366225d0ae6f5c4892514f92b0c88d1cda4f10e91339b5d93264468e6d25f7887489c87ae9f292874ea288fedd6e4cdd8d54ec8cbcf347174b663c05ce0a09118b0b28b19553df78ed5cb1ac05c1ca9aba4a0ff23074d45fc6f0931bc14164c61e11c747d20b26336a558d520aea7b443daea288d0a58ff6eb62c5586bc972ab7c6a5632a0e392948,
0xeb62c1ee18cc8e418841cb1ac2719ca9aba633a6f8c7bb51447f6eb1f440a25e981988f6b75210d82c8081ee92875e88a9387bb4445c15607ba88a938f88f820f0b00327c1e514724c88f113783dda8a22dc87742858caa9cf72e9d0e497f2803d83ddddcb6c6041132cf36001eed45fdbad020b01c7270840d14411a2349cc68b443dc75132ddfb000f76a2b793576ebfb75b7835948bc920435b3344fa5eb4dcf20fa07fcf80d77446e07205fa8706013f9e307e9e220418c11e09387bb5149f2eff6eb63035e79201de407a9e31e20b48bc8163d9a85c861440df8f56a288fedd65848378b164ed0a80c66463d5318fa4cb7c6d6074cd5c2a1a4bd305120f56a288fedd62e08143e8cc4bcdbae47a8a23251fb758b82050fa3312f36ea319a7180882c150a243e23e4170a4e3da49d260a86a288d8db90eff6eb2ca55472e8505c15639f4e8724bf9401509f4996408150d
]

private def stream2_1 : List Nat := [
0x7724fe45c47262baf1290b70fb1053b022d28327a2020a51131141212912921420a56c2fd23e921d44d4c07d84207b521f89b87a760b20228a0989cd06689328926e5844c5a3dc7bc799b9cacb0a6aa6e4c5b6182a3cecac7bb48e9cd066b5144466b23fdbad8b2418841cb1ac2719ca9aba633a6f8f23d82c808a2819a75e892938b0a6e335a2e0474e68335a8a222a1fb75cdc7ba16833596303c93066a418989cb1ac2719ca9aba63f8e6f8e6054351447f6eb40a1f4662a60dd4f6982fe44c5a8a23fb75b76c70d05e968472c6b09c672a6ae98cf5ab39be19d2f959cc18e1994d500d56701c3a0a6ccbc8e31bf9a01a019e68619c17e17c1804fe19ad4511fdbac7d102a98198a659bc08eb753946f43eca746f696fd22494cc634681344df0924928335e9d82c808a28a4e75cf388eb2b9aa82a24cd45116eed3408e1e6585b39423ad11f8ce5043895298b377a8a23fb,
0x55ac749282771f193908101761b94d557e0a5b90547c8e335c7dcee47019425625513456e9c80ba8bfb75e463ad0049249550dce8437af18d80e34a69e7f2dc82a719ae4ee4701943df25625513456ea2477b06a28990470361a8acc532cf385fedd6c20c00f2521851a4effde41911e20f6c90f194f54142e64e9929e265c4a84b820e1f6d1c878e8706013f87e89391e07b34719e31c8c8c6c365b55cd5069b49f007bbd2b0ca12a88d09a2b74c82384f4514166c8f4e23d82a1a8a23fb75b9337635532f0a815c03cef23262f4c830a53963584e33953574c7f1cdf1cc7a751447f6eb2101f440aa60662dd4f686ff89b80a56a288fedd6ec8f341afa5da1e72719dabf398eb3f8e6f8667306397f9eb52f958a5577e59b67a7517f6eb764754e1d051da366ed87145e4718edc936fccc8d81a28e03c3f59381c636c5923e093a17e17c1ce1807568da75a1b07701a625a75c,
0x75a9d16e436cb8d482d07b634a4e09d69168a31b2b1ea43067cef1964a249e23418a5d0c753213288d0efd658a84630b441146d0ff0fd0fe5de8d4388dfc6b2a702c5a3517e34cb8e7c3f6eb63230054e7d01685ac7492827a1f193908105a345a20a8d710ba7a1ff74aa5832c7482682f24e422e168dcafaf42e59667e791ffe0d2b06588d13205a351683ad39f4e1c5434721e31c686c600f749c13a5d6570dec3688460518d1b43fc3f43f9461778d70e24a12350b437e9050de88a3a23737f3bca9c0bbbf72aa54cb8e7c1f6a9d41c60035cfa10dc151ae2174ee4703a552c1963df3a41341791172891dec1a8a4a61bdebf2bbbd2a21bd111a6a7439221a96e1501f653a2dc43c8e69f0cab8c6b9840c016f9f40146e0f749c13ad20f630013e0e232e4a61b2125ad4381761b4aa3281dc2685144f416686f515ff9d0b4d2712407721bd2382324c894ea2857f6eb2b854e1b065c,
0x1661ae1c41b8482166d451145e27826c47448e9d459b514459899d99d3f6ebdd5e53de61caa0ce0cbd0e87fc1120a0b422f646cb91349709802cd53d4faf18e325c0b310e647a4f04d838091c2d1a8a35c3892848b82cc2cda8bfb75a213c9265e40b49089e21a29e324e269872063a2305901031052b80d41e774443343dd38c7bc7990de5718c6c07247bdc96102e88c834943af4454485101e938ac0b08cc20a8d78f721c4f9824e14cb0c744416888620f19a9c686e318e49066b2c224c3943dccb18202ea2da682dc3fc70de8896342c4201f220d7fc755439253a77c63a8a22d35176e4859dd0a7edd7cf2c69ac62c36d961561552101cb6a265a059c618c484b7dd87f3b4c607a50d82dc68280bb4405b8efc37a22313926ee31910863a8b86bf940fdbac62f2532cefbcd841e41802430a2fbb223c43243c650593a64a7899712a12e074063a8bfb,
0x4633421cc1d03970fd918f40cf3430e30bf4a30cb6cf846d0d70fe0fd235647a8a234c138dfb758c45090288ea659d7a24bbe3f38787e3fced05a3631bbf4d6efd90ea263da18e83cae0b19e2bf3e4142d45118bc2cee4a3f6eba148402b89ac2c662c55463893b2c396cb553d303090fa7c732caaca745b9c718d8c6331a1ee7d8508f5bcbdad67aa7d4521a6488da7ac1fc1fe7c61429f04561c2142d4587e3b62a54e2b88dab0f5e331fc95059e8f032c45c198f2c71070099a5f12a050872139938889850b444e4886a3687f07f87e8630fd3e08d435c31d189ec27ebf6b43018eddec5435c4b88d831d4511a9ff6eb86e631f48c6f8e658e495594e8b7086a5ba3687f87e8623f90fd3e08d435d53eb0175e4b813a381ec16a9c31d451127cbbfdbae1d12f90290429d08eb6eb918bcc869e4a43202f20c88f10c90f194164e992a9cf6b482cc999a641ca9f516d3414,
0x2b5a8a220ffdbadd25710b058d080ca08372d8b0ff3b4239ddcb6ab07c0b3cc606a8dc9281429438d351714af7cf61236d963e399619b5132d1d32ab35232e46b4d746d0e20fe0fd0ff13041a3e724f0ad113269285271236e9d4511fdbaea719698da707d3e39969be69a3043021681b08c686e751b890ea26398a9f4f58f4a41a3f0e821f86e351444e32d387e68238a4106848feb09e96573abfa70e334cfb161b820fc2584c60338109a01a019e19c68617c17e1804fe1b0d36c366f08cd6fc46f25cdc065b514465b81ffb7595c16342042c34120da11cb62c3f92eab131fc732caac74473074118d0fd918f40cf3430e30bf4a30b46a288fedd7538b44c63e9f1ccb4df1821810cb0cd4eabc879d18d61ebd7c8f30d823f8f67ad23153eed75df966d93aea288fedd6884be918d20d44cbc871995c3f66a820585617f43e03f8f0b3ef78335a8b2dc0ffdbacb197c8ae1a0aaa83,
0x2a7188ad0dc6a288cb703c50aabfb7595c37242e4a2851e4b9eab0f20d77dc2880e79131cda0f18d9cf114c8371b4c138c2d05f312b862c2093eafc361a712c262c858c45685085a351447f6eb98e71a9810291b6622ec9f41057e63035a354310d2eee416b88e3151614563c5d22171a8d5dee9d3563586ba37b4484742b5a8a230b3b928a14fdbadbb39255440877ea7daa83cae08b1073b4e914274e88fc732c608604d7f4ea288c9450a7edd6ab0d7556f8d84a998bb9c663059241040a719ffa566288a30e4aba751447f6eb8e8f482d4f120e969c71c19669a71a1f498c5a29ff8e658f4a43a898e601751445d3fb758ad1e77774faea31621c1950fa2054637d6981989df8fa61631a2e287e05b181cf7860e39ee34da4bf344dcce3cdac376e87226d87126ea724c7b8a5fdc5a691008838a19479d3a8a230b3b928a14fdbad7a1550f59df9c640a,
0x8317a1ac3a815ad188a10ad54fa8a22dc90b3b928fdbae851551560ae0b1b9e2e0d778aab3773e8a55fa0b0b454eb4919c9390c49ecea4398e168d455a45964994407a643c86ce6d0a9f514469827185a06c2131d05f312b82c662c55420bc6b527e861b924a233aa7630e7aac3cd7ed74405a436e71a4dffa64ad751444633f6eb1b81f498dac3e39969be6ae3983961998e35d8e2d3492c6b4ec2c6306335144671bf6eb40a662dd52fa9989f6baea0dc6a2fedd7e974cc60d820b4630e8424be6308057058cf1208dc1590e035fd721bf11e43a7514b086e07026f9d48683cc7cc7942142877c7852dc3a1a2238038428472872544db93e41c0da241c2d45116e4859dc9450a7edd7cf2b855839263278b5e5ba521e498d8aca0e9e40a2039e44c73683c63673c44864bd1ff0b3e035c8c08c8118e06a28dc4df3a90d0798f98f284243a851751b8d1b8,
0x3af6ae9183a63f078c1d629afb264f5cc74d18d988974295805d4511fdbadaec74d18d9889742780057266aa2ba4d040d28cd9726196d029ac05c32b6ae9183a6b29e4516f04f08d7d9587ae05d4511fdbadaf264e4cd545749a081a519b2e4c32da053580b8656d5d231633a6a34b2c1ca59afafbb3e6d493d45fdbae0a0913df9ec2ac574620849a6e2ac91acf578505279132fb0d7d45b3b2834c36f38c28c158e9a31b31137315ab4cc64163a6b57266ec6aa49d4ee58d60e54d5c285f1cdf1cb1cc0ce92f131c0d5aea3d45a0e14221ceb378bd31f31e1df1e12fc50b44470850ab3170d9ee4e50f9289850b51446d3fb75b4e38e0cb34d38d4c63e9f1ccb7a5ac1aa9ab8e60e5a923363831c6bda75d2e4cd54cbd69b4e961163178ad6a2bb154e439d7d780815a9bd8e8ef98f18f85ea65a6f9082a7d42c41e426ea8bd68883d7e7910805707f,
0x44e8207fa0cad6e3a8b697266aa65e2bb56e2f0153b963584910a5ca9ab8fe78d45bc13c235751447f6eb40a662a8eaf7589cff1a9e23c23c154fa8a2371fdbadcb1ac20f08f92214b953572081fcfc28b4c9d33c60e52d71d4511fdbad02998aa326cb9d5eeb13a081fdc35adc7515aad1889780b895615542482e972c14b951e3516f04f08d5d4511fdbacf11029c1a10a4b01311ba75f7639222beb8c26e3a8a237144666292cdd6668f12e3a8a22e96afedd6558555f18490581210a1428b4104c9d33c60e52cd5d74aba1551566ded520d6b0787c8385072966aedb652d06d5aebeec724457d09b894b3a751447f6eb44666292c842dd5812237e03c48fc1706ca80c6099f0f0eb00fb5f5b8e82c993d73663c058df6560584418494f4c24a45a751447dffdbae63056bb9335515e8fa0741036a5c987bb40a6b0170,
0x436b28d46b66866b88b8b4ea2eae4b2d3604e1e3f1b0d11e2e55571810a725d71d11b49d442149630200f25cc5453d2cb55a751445abb756f293efdbadac998a45ad99a2d3304810440f961ed3a8a22de5bb80ff6eb052c22a45508b656070a94092e2c86ab8430246a21233535c37e0945295c81044f458c243b7a0424953a11517664ed3a5121bfe6dcd5d45fdbac164c9eb98e9a31b31d0a602c7230fb142b495852e4250588318d30d25d4687912c00ba8a23fb75b5d822460509ab0998c15c99aa9978af71780a9dcb1ac1ca9aba8b7847823c6ebf2b3426bea288fedd77172c6b072a6aea2c6c0aaa0e74c61caa083025872b342b8ec1de252d07d451ac7dd8e0f2d33a6296838d850658787342cacf18ffbc2c61119020df8d86ac22c0784490c88f232b1b0de29872afc05f4691acd2c22acb18a16a288fedd6814cc5515ceae4db75,
0x41d83227f5f32fb3da1c0d45111701b0fdbacea24f8740a6ab9c59544083c8218d868e07be361711b0d45111bafdbae460740508770a65ec3d03d945afb0fb20b407755bf3141bad23c52c087907e0a521c1d8187db517df49da682d47869466dd5d9f974807494483d9a8aed4412aa768b18f410e6f5661e8d457fab4d521020423d1a8acc5f9c214967edd6c19babce4472e11ffbf5af0e75c991dcd111701d23a892c970f7c6e86eb64f8740a716c1aeee3a5b25cd53c81d0d45662842dd58123f92ead4a61a8dd6a288c27f6eb2c21422ac170b48dc51e0e01d433d2741971408b4ea288c9f33ff6eb82e2c214234a336934f2f774082a49f4ca9878b2813e10c8b64ab83758934d175192e013522a33f5157325969c3324e832e3c38e06a288b195a6194162a092caa9d41646ee530d46e351447dffdbad8b1a0ad2d09711b03a89544086ae,
0xd782e057266aa76465e79a2bda58e9a31b3112e84f00cf15c1b01c01d01b829b580f63574aa5167900970639e88c9f48c1d40e068f40e80f614c6e351572cc5f9c967edd681dbabce4ca1e27be931b0d4515c1849181d029cc35ce5507a0f21ac1c19ab813458ae6888854b89b998918646adfdcf444748ea061351598bf384292cfdbaf7579c8d5059e13df7823c415cd45117466d0fdbae12c78e88d9c584284558c802e0360c8437129c75084927cd5defb5924dad99f09d26903e668fddd018a906ea503cb63019f158a22e07f07e9ae07fa8c06112ba1f12d87885737b67ea2bfd5a70c88107f8dd6c966ae4f10a86e346e3df42484292c42886e92e62a29e965a86c3516d3fb758dd0d848c0e00e814c7b25507a0f21ac0a2437fe239abb87414a2e038d2dfada5a74478a6130c1ecd45954b4cf21020863d1bc530e54eb077351598bf3936a8c966af7579c,
0x4cd69d458ba00da644c3309482b9a30c391284a2c9842ac44c9dc9ec2dd69d451166290cfdbae65a10a632e231a1969c66782d2f983b7590e92865e5503e087e8fc67ea288edf2127e0e3f6eb546e1d8b132a5c8206b43267ea288fedd6d79969beb2c682053584e333333e4646241a4a014b20e58e7a77dd4f2997a1f8e69042c2aba446be88b3eb36aa6ae67e8cf8a63965d451183cfdbacc0b8a61cad66c3b0720849f487586913cbe7cf496181e8355467ea288fedd731d330cb4e325f20537949f48748637837635e167c11f90fccf3884caa918c48302d839afa8a231ccb905fdbad9f31b07439384c422a906e33fc8899fb653f96402e88b3d839c6212d267ea2fedd7155c39f948a33f51447f6eb9c6a1228a62c4be40a3f976de53bb314864cb3071f920837800e1f9bb95595418a8e67f885334e0a88d7d4551f6ce7ef8287cc,
0x19e20dbaabb3b48888a2192498210d45fdbae1028481e9a94f3be838843b49148fc838d81ba8f71106783255da4c45110868c30bf4441076da5df2d22f205905697118d02ed3a8a23fb75b5c81286cf40a8d09c698e6fad320d2507f28a1d2398396e2b5f4a821001e409a8a22d61fb75b1c5a5c99aa9978631abab319f14bc8e6367c38fb5061f941c0769d1dfcb3221f6d4511fdbacb72d25150b1d2acca4067c5419791cc6ceabc3d061f92b779769d93e90e61a5942a441f5f61079f80e96c1e0df6a288da7f6eb3a8ace1633e29cc17900f67c3d061f90efe59915a7514464fbf6eb90e5945a261a2a4b0f5f5507a081ae1f8317420185bf15c9d83a018678c721d60869d5a3689707e87f87f28c2d3e132ca589e28f01b0e1c8b940089878a0318608f8901482d3a5e061cff4361a8a22bfaa8ff43d8393086711844c8b861c5e4c2837d1e048d5369,
0x14b26747b73dc20e8408ca6add4efc442e80ca47e9803bc3b442c43c3c09709349403a8321148f9c5312813713931747a7b45bce01096a2b314876ebfb75b2f10813f3804f4ebf0e5cd1f899210d45fdbacf817c23f39fa52106e66e8210d4511fdbae3a18398e27009f909ed8b20e18d0b9b730be1d33000614c3bce0d935296db80cf6b9fd4511212fdbadac271a639969beb2f3f20d25072c73d21cd5cd550fc60482073521195b083e918f49fc32b5d07f47fc81d56ff47f0a648355ea288fedd759b0731c4873571edaa8b70c093395410a50b091152310e797cf9e91fc03d06aa9cfebc6160fe01ecf9e92e8656445ab49c7dbd262c81e91fc7872b67ccc087351447f6eb1f440a6b4a6619690c20a9966b260e4be6ae90692890e6aa5f03e0e7c7e373695ba0843bb87262c27a9148fcf7174106ef9da26a7fedd58884b514843f6eb3ff1ca28f098d0f91567b3de20e,
0x82a433474d4ab94e1fe95e7070c39fb3f620d5534ba8a23fb75cff87dba0730e47c1517603b1641b42cf80f8a99a16007430794668f514ff676d2fedd689cefdb7d45116bfedd742caba1e8dac271a639969be1d4906928e2c873577d5aaa9fa5cc10f48f60fdbc2014d1fdafa72c731c5e2ea288c873577edd6d545b86087b3345a2dbf1e9315c0a30a7a10162b2baecd83eacf9fe2e865636b873a025808c9688088021f91611506b87107e1f011ab9dfd85f9fe3eba8a22329fb75b1c3571edaa8750b717ba5e0e0ce983a831c6334141d4d1903341d4d113a8ace17c5199cc1796cdf787da830fca0e03194d90e6ae5a26aadbf1e930b715c0a30a78a8962b2b01c2cd819f3705d08e0ca82ce82681bf190d4511fdbac7d102865998a43082a65b9f90692821290edd484197b4721838d1ea288fedd67c0be11f9ddf3f4aba84f4654dcce405ccabdf56e8,
0xe613b1032430e66a2d6f698f224b24c1171196a2da694c9249415bd6fa4543ccb5ce80f368bf0e70e61de9f0b58e66a288fedd6c6482c400c38da754fe08036398ffa6e200d11858079ca53a754b7a362271323f840037890dd5d112593e62a594a1d2230e9986a2e2a7422cd2880f49d0543b527c7bc7c879403222d45118bc2ceff6eb84093b2c3162ac1452aa71d0e996b2b4e8c20c647245a5439404ce867c00635cb4842c7b6aacb00ec1bee85d13049cf7c43ccb89fc3ac954924b5befaf18e427f10f6a3e23c0fe10b6c4c2401086a2ccb1054867edd682d4d45387ef38383e07ec85aaa1016a288fedd7a5408fad66ab6f290e1f829e93875076957a227c47c04fd332de50c7798730be47e360e031ded119b9ecc1076b64f8f90750f8299a86c34549551d4d2880e7850554f0031d4d456e485f3d8b10e89f55e885c65a5f5d11996,
0x688a2140d2b59c87111257607b381e88ecc330b3b28a1c0558accfc006d5cc6cd551b8c35431fe1fc25c3226322a408e5028c1f1a9606486612b3e1919340e20d710c4be24127f11a25751472f28d310fcd343606d917351255f71c82186a446c4aea801130f140630c4051203efa9587c712724572575e31c81c64c262a561130ab1eaa08ff48d835c2dca1095dd9a54bcb67a23250ebc8314f49c7c9231373d8ed257218efc4247e4df5144557fb759012047d6b36f290e7dca70fe0e0f810ea2f2755ea2bee445fb759161f01f150b0ed1004df654c34a073c61460c5c4368039f083c2c1fc14550c9a05519f3563726aa65ef0b576ea794d6522310d6ccd02fcd70cd5d145049222a7df4ef5ad2b12a8780623516024178fedd66c06107f04f93f2681cc3ca93e206a1617e1882324a227022e1e04e449222a1548d84de1fc154d3bc7916b4c44aa1e0206d7fd53232372,
0x4a94e1f9f041c35f51447f6eb4acdf20b40eb36ae90e2226aa6326003e2a1c3f18130f0b00f1ee3ce394cad4ab8495d4511fdbadaf6a24aaae5387f3194bc1c1b30ed50b1fb1f03f644342e851552101cb6a46a63a85583d2e3b54357554ae9aa8b70551c699caa9485a9aa7c18c9048bc86f252fd04f850143500c9d09f42d4f9a7527016697da5de527e880c6d1b50fd43c8c7f87f09807e91fa7c0c89f1953e7154d45114afedd6fbb337d646b3dd643997a1b187a79f142c0ef03e863dc79d959b00ed52249f2577eb0b3ba1228a858554e3d3f2b454c643b543a44a7e88a1e22122040eb36ae90e6aa87e302304868a1b192ca1ee858640cd1f7d818e751447af28d27587f6eb3301da35c32c2044afd6b36ae90ee3b5511151a1e543618216e42e2f1f4b8487ccb19552b2d3192d62994a04f83064d035c42042cf7c37849c43d1388d4cb83f8f9a7f0eb27826d2d645094c95,
0x1fb75cc6cfd4511fdbad2aab9bf3f4f6b07deb31cfd787a7e88c873573551825054344df1861f9880be1f78ea859dd0e82383c762c28a1da8ee1b07df51447f6eb408fad66de521d4f2228545728401dae3abb53f514461677fb75d091452aa71e9d32ac205a4729414c64999406aa65ea6e61cba27c1abb75814a7b5948945ad99a3a2f18e34ce9fa8a2338dfb75a047d6b36f290ee7c7507e076a8239fd4511859dfedd6c58514aa85d93f4e99534c43a2d2394a0a1da4cca035532f30f0b53e0d5dbad2ed6522d6ccd1d187c0a16253773fa30cf1c4452fa8a23fb75a053584e34c737cc410b3b928a1462ca1228a5585543a8e3e55ab96e1109f76aaa1c0f830d0b451b90fc3b43fd1c8360abd4599620a90cfdbae829059ad1c99aa997a719ac9ab99f37d2a574630b7212a66906a1f3ecf67ea2baa32834c36f35e0220b26eab6b09c6202a5cdb69a,
0xb10748a914d8ba8fc18b9662c65152811dd1e4c1d1b461d1e952cbd4511fdbae9e814ccd38d2331cdf31042cee8524a18b2848a29560ea155375cab2f17c16b43450e1f87da3b2830fc983bbbebe3c8666c0b111e05e43b51e854861d281531b54fd4511996fdbad9f31d0535a4e04e335535925f35753f51447f6eb67c160cb4c63e932d37cd60ccd4f91928906e2eeacbd0d06187e3a067e88b1c53c652b3a1d969fa8b21dfb75b573554341861f8be23aa87c78ecb0d3fd7f0eb446b9031da8e039e8dc7cc1b033056c1fe8e4a7ea288fedd6cfa7b416965303f29da11579b8ed41c1fb42a1f044332e101a18ea15538eed457495768764a0a8689becac3f22033f517f6eb4064083fe7c21a1aa9979abb756b2916b6668e8b3511524925751446d340aa7e7197b75e6383860efa8cd0534ba8acc5f9ccb10548650539335532f3cd6eaf38cf9b9016959fa8a22cf,
0x410e3d77b7d3b1fd0ef20ce99327f984b834ba22cbace460fc0778f92902167f9d371f51473f5b4f8765ea2b787e7259fb75b7937a3ce53dbda63313c765c2663c3a95316264bb40ea7ea2d075a7ab5cc3220724e8318b1feb87108ee1db20f13a8acbfdbaf87faa5ead730c83b90cd892ecedadbe3ea5ede10a4619e75c7c83bc97a8b3790fd7dbdc3fb759f319353b16f0f9104906f865ea288fedd7c39106dd8785a1de2ecf681785a5ea2fedd62b90c736a7a5cc54a98b0bb27e168cd8b74cd8cf9abb11ce1e9fa8a23fb75cc6b941049d062ea31614c570b98ae91570ee0ef0af445cd99e5bd3313e535d4a7ed8df657ccfd868a0a912a1ea288fedd71d0d767c0453c65a631f49969be6b065d0e4a241b8ad7d11194ace8765a1e88c8735735518216b4341861f8be23aa87c71f68eca0ca7faf3608f01da7cc,
0x65de5b869d8fe87790674c3802e1f5b1c8f431157294a695d3f4459759c8c6eeff49594c742120ab9da403a41c2ddf7777dcde43f5cc78cbbcb70afc53b1f37d47790674cfbd4511fdbad96810bf159e9646066c584fa4d890778f91f7480598374ff4532f67dea288b576eb27dfb75b5948b4135b3343426ef3790fd740631e32ef2dc34ec7f5220d0ccd4d709208a51704545049b9bbea2fedd6cb408d28cd8b172935b2624ddc823bc548c64b287c9951ba349462740656c9408d8944ddf5725dae7446630b29c3e4572aa8ef144af98791a19ea2fedd6c48698d05bb904779a10b10f9106c584fc3e97686e8cf82e74ff4c984b834ba8a23fb75ca920535835769663e3d060fb19b2086575d984fb8fe87790674dc7d4511e3fedd682093b0aea11653e3e88ae4ce08bcaca7c75d449f1f6c3d7f1d73a8a22478a7f6eb336,
0x31af7ea288fedd74ccb3d1fb0b176820620dfce013fd3992cfc3ed7edfbe86f98dd8d54cbcf3457a7f1e548a61fd2982f33479b7b85f58fb8a7a8a23fb75a05358625aba63a0c1f64103082e62a53eedafaf34205e9ad06588a5d1c00582f497f88de47edec586807dd5da0cfeb13a8a23fb75b2f12bbe668fa3c25d8b0dc8a695bfd3132036e506479f814f51447f6ebcda054c6d60d5d59c8c625276162c5d49894d651748d63b989d4511fdbad040c20b859cb1a4bc8c71fe8a674868883cacfc313ac5874d038ef1b51f875e0bd4511662fcdf7259babce71e630164bfc46fcdb162ea41c386630b299f71570ef71f4e62b0f82f444971bcdc9750a79bd45c4da64bfc46f62c5cc60c918cdee5cd8b11f497735c371f302f6f3ace1f4bc7dd5c213ef514469fc7a1ca93933b23edda1da9733790fd731e,
0x22e41d45a1fbc3ed5a0e6fa670efc5b80c9618c53cc39911d20ff6b905b325d1b39c6da0a9c79131e3d0f482d598c278e79041d1191896e392e3ea288aa7525354bc9531c6f0ce9083ce95869a86645a8931b20ea288fae03b1521b4c5a49a40e4a4a070a9fa8a234ccd5f78ad2cf31812c7f25c038a662dbc6d0afc6acaa8594cf9069d1e73b9ee2e737258dc7cf39441c690692a1ea28894ff6eb40a3026669f491edf6f51598bdfdb29ea288fedd708cd72dc30286c71cfa4ad29e2a71803182ad5334e05074c7058d52b80e658fe8ad46600b9ab0e5908367484c3926786e49407d0c364867c9f074aa0b064d085cc9dcf9926de9e09e2348adb3f4f44d235f5d7596cd4afa8a22cc5efedcc612b56022998543bf16e02630a9ca9861ce33fd079879a48fed21779c96366b6beac92cf00e4ba8a23fb75cc74cc32cb3d3f14f6f75751,
0x604d7d4511662f7bbffb75cc6ba032d1f8a585b8fa8ad7079d9792238c105ab059c730295a41c26759be023d73be5e436c6cc6d09bea666ce41e6bea2b57dffb75f1d0585befd06a9caa50971cea83dc7da66a1b181f008407419b64266fe3ea288fedd64130240a95ae3b8e0cb38d4c76530d2d10751447f6eb2ac41bca4243f3ab381e7584f310419d19db8fa8a23effdbae63988cb1077de7fd4511a66f7fedd6c614310a0e12e13dc41067467698e888e11f21c96e613a8b4cdfb7598e4051f8767670c7ece94ed43d6bf6e0b1aac74d99433029f495a41904ff318495916671cf2a776bea2b54b21e32e9ebb1f1fd8f217b93c23feb55658073fc2f727c8f1d451153ae3cee79131c7f6923946903fea288d55e349cd4e49e9217b97a23de41ea2d333556798c0964b852e398c259410838f273c2,
0x163608cbea2da7c3c07bf41455054c8ac867757e33ea288fedd6c733e5dafabc7403cb70c08768c1132e395a63053c300a66a4c044165fef1352a4e2c675c2a653b61cf48e50fe0f89de9af1d2a6fb2a037786c08faf718d20772ba80b62fc0b3c2332206caf57d7fddf0582f44725d491a91b86b85bd17e1ce3bc7913137b22e77f72b23218017c17e4c81e69f01a019e19c4fe05ebc5e3b2d8921b95ffa8a23fb75f6d042633b6be9be6bc39aa4efbcbe0220b0d60f3ba22fcbfd3be62d6907e88ee4ac0cb779ca26aebc3f47e7e7446892127297fee7514d7fb759633c6f58c6e1cd7af15fbc75570fca7890a28366372858d32aa0a6400d7a833dbc744772bffc9c92ff445690f90f72510b5583dea28894ff6eb98c1e774cc32cfd8c616977de69adff22c652123dcb097e888ad35e242633b65f3b4871c795a,
0xd4193e7c8c590b85ea288fedd681415019d8666fbafcaeaa8603bd0620e20837f55db1bfa24fc26e019d4511fdbacfc1041c01bfac7a23d7e56ebaca2f4554f8a16192caaaeacf2c975e15d14c55678dc09f01ea288fedd70a131a080a69e19d99d0ef51506cc47f33c04129f231ccfb0b62c2ca27c32c64c7d4511fdbae6333edf1facf19f72e83339f239335532f49442c5c37516433ea288e9507fb75a081f21770b
]

private def stream2 : List Nat :=
  (List.flatten [stream2_0, stream2_1]).map (decodeChunk 11 256)

private def exportData2 : List (Nat × Nat × Nat) := [
(1333,0x8210c28,0x10),
(1336,0x6190116000004162,0x3a),
(1337,0x4010040400000000,0x3),
(1338,0xc28000008210000,0x1),
(1339,0x1428000008210680,0x208),
(1097,0x94000000043,0x3),
(549,0xcc20185000009024,0x810),
(324,0x2030606,0x10),
(185,0x4018300000c43000,0x1c),
(196,0x802c0000002404c0,0x0),
(487,0x4018110409210ca0,0x10),
(754,0x901000008a100000,0x20),
(1331,0x4012000600000056,0x100),
(175,0x5800000000000c20,0x30),
(605,0x100000000000000004130000042010203,0x189),
(606,0x88180000081004c0,0x0),
(157,0x8211601,0x1b),
(1078,0x8100240200000000,0x18),
(1291,0x911000000e120c00,0x700),
(1327,0x5000000000000c20,0x18),
(653,0x100011400c0115fd,0x10701),
(985,0x8000608000000442,0x40),
(957,0x8000280200000442,0x58),
(391,0x88280000082004c0,0x0),
(316,0x8210000000002300,0x5),
(218,0x100000000000000004030014001210343,0x861),
(780,0x19404140,0x4),
(717,0x123019212c20,0xa10),
(919,0x41080000810004c2,0x20),
(921,0x4018000014010000,0x7),
(674,0x4018000005011104,0x28),
(835,0x1220082004c0,0xc0),
(187,0x4210000000700000,0x6),
(922,0x9010000088100680,0x84),
(923,0x6202c200000,0x20),
(980,0x4028000000001508,0x2c),
(1043,0xa010908,0x18),
(975,0x21c0300099104fa1,0x401c9),
(1079,0x2020122011400000,0x10),
(700,0x100009840197000308100,0x3c0f),
(757,0xa838403800000000,0x388),
(381,0x466000000524,0x164),
(339,0x82400008021,0x1),
(216,0x8010305200003012,0x406),
(285,0x200000000000000000000000000000001230080104c1,0x351),
(399,0x4210000000390602,0x58),
(505,0x8088200a00000000,0x30),
(163,0x2920022009000000,0x8),
(351,0x14908480000090101,0x43f),
(21,0x100009050105000000000,0x78),
(15,0x90080220080101c1,0x699),
(209,0x24c0400000,0x3),
(268,0x1000000000000040d0602,0xb8),
(302,0x40040c000c00,0x30),
(217,0x4020c8400000,0x25),
(211,0x20000000000000000000000000000000122088010809,0x189),
(271,0x580000001006,0x28),
(22,0xb00802200c0105cf,0x15181),
(13,0x10080200080100c1,0xa9),
(56,0xb0000000948,0x20),
(289,0xc010908,0x18),
(184,0x200212022000320000,0x11f),
(10,0x16880200080105c1,0x11a1),
(24,0x568802000c0105cd,0x8cc1),
(25,0xea802200c2105cd,0x31c1),
(156,0x2000010021,0x3),
(168,0x80108f9,0x41),
(107,0x10011,0x3),
(235,0x8010df9,0x41),
(248,0x10021,0x3),
(273,0x300004110184,0x30),
(282,0x2000001105e4,0x80),
(297,0x8000800090005,0x3),
(298,0x40083000100106d2,0x0),
(60,0x1300212,0x30),
(46,0x420000000000000000000000000000000000000000000000000000000000000000000000000200080000c1,0x11),
(71,0x2024280408200000000,0x47),
(83,0xe01072a4380d8fc1,0x1110791),
(55,0x1000000000400000000040000000000000000c2905af400fd0253,0xe110ff5),
(94,0x10000e288628e000d0201,0x60dbf),
(96,0xa201a00000000001a,0x4),
(99,0x4000000000400000000800100418010000000000000,0xe2),
(176,0x1000000000002000d0002,0x2e),
(85,0x10000000000000000000000000000000000008210523000010053,0x1255),
(177,0x801010008a100000,0x0),
(183,0x80000000000000000000800000000000000000000000000010020082010000,0x71),
(192,0x10000000000000000000000000000000100008010500490018035,0x1425),
(208,0x401002100a100dc8,0x1000),
(159,0x1200000000000828,0x18),
(249,0x90100000000004a0,0x0),
(261,0x500000000c20,0x18),
(6,0x20008010ce9,0x81),
(68,0x9200000009000d20,0x1c0),
(103,0x200a000e0000000000142010,0xf),
(181,0x8008000ea01800000014a010,0x211f),
(244,0x12c000c000d0101,0x1f),
(259,0x4918081800090101,0x4f),
(279,0x400090040c60,0x80),
(284,0x6010000090040ce0,0x0),
(246,0x80380000010c06c2,0xe00),
(164,0x80000000000000008010000040090ea0,0x420),
(210,0xa210000000000850,0x70),
(102,0x4084108450000000000,0x87),
(167,0x700020000c000dc0,0x0),
(186,0x40086108210000000000,0x3),
(162,0x7000200000000c20,0x0),
(178,0x100005200538c0000c10c,0x301f),
(161,0x4018000018080ca0,0x40),
(166,0x301011040850,0x140),
(198,0x100000000403c0034c008,0x3f),
(212,0x4004000000000c40,0x18),
(202,0x1008000000000680,0x18),
(204,0x442000000000cc0,0x10),
(120,0x120000000eb2,0x101),
(174,0xc210000000000212,0x1),
(224,0x6008000080480000,0x6),
(179,0x100000000000000000000000000000000f000100430010c40,0x1c08),
(188,0x3046100200000000,0x0),
(172,0x8410d40,0x10),
(4,0x20008010ce1,0x41),
(12,0x1220000000001140,0x18),
(155,0x4210000000321042,0x20),
(97,0x10000000000000000000000000000000000000000008210100026131184,0x4010),
(158,0x1000000000000000000000000000000000000000000000080000000000000008210120086010000,0x629),
(160,0x89000948,0x40),
(213,0x8200520006080828,0x188),
(62,0x40221042,0x30),
(36,0x8002000000004180,0x18),
(86,0x820052008e000d08,0x1604),
(231,0xa000000024024188,0x100),
(237,0x50000c200000,0x18),
(243,0xa01040102402010c,0x400),
(245,0x500000008820,0x18),
(220,0x60101050000000ac,0x60),
(193,0xa00012108e020dac,0x10020),
(0,0x420406028863,0xa03),
(219,0xa010101024020dac,0x4820),
(223,0x210220001c4,0x20),
(2,0x200080108e1,0x21),
(31,0x81024180,0x28),
(41,0x1a0000004280,0x30),
(173,0x1b02010200000a000,0xf),
(215,0x60000180000001c4,0x0),
(222,0x20100000000001c4,0x30),
(250,0x5800000000001006,0x28),
(70,0xe0000000682,0x40),
(260,0xa1000000686,0xa0),
(262,0x10838000000300809,0x21f),
(269,0x7930000051106686,0x5880),
(264,0x18100048180442,0x0),
(106,0x101848180000,0x40),
(43,0x90085830080100c1,0x1a69),
(66,0xf0083a1089010ec3,0x1208c1),
(109,0x4a0000000206,0x30),
(233,0xf008000019190fc6,0x48580),
(236,0x21000002300,0x5),
(238,0x40201042,0x18),
(256,0x90080210090106a6,0x2240),
(263,0x10900008904190c00001800,0x783),
(266,0x80800000000083800300000,0x3),
(270,0x10c010100000000000d0000,0xf),
(272,0xf1080210101806c6,0x11080),
(78,0x10000c0507810d0311c42,0xac2f8),
(242,0x800040008442404244000000,0x7ff),
(165,0x40016090000000000000,0x0),
(280,0x160b0208040200000,0xf),
(258,0x8613a610260300000,0xff),
(195,0x8611a610220100000,0x3f),
(17,0xc0080200810006c6,0x880),
(81,0x2a0000000284,0x30),
(104,0x280000000284,0x18),
(108,0x280000000284,0x18),
(117,0x10838000000390801,0x43f),
(29,0x810801c0,0x28),
(14,0x900002100c011742,0x250),
(40,0xf01878100d1111c7,0x491081),
(47,0x60000a0000000286,0x20),
(87,0x402000001042,0x18),
(100,0xe00808202a0111ce,0x10180),
(52,0x6008085088100000,0x4),
(88,0xe00802100c1107ce,0x20180),
(50,0x41000001104,0x18),
(67,0xd008020000000680,0x34),
(80,0x3201140,0x28),
(1,0x200080100e1,0x11),
(3,0x10000000000000000000010000000000000000901800000c014ec1,0x9081),
(5,0x121000000680,0x28),
(8,0x880000000d000d00,0x80),
(18,0x41080024014045c2,0x40),
(26,0x10000000000000000000000000000000000000800002100c014ec1,0x2481),
(7,0x10000000000000000000000000000000000000800002000c014ed1,0x2101),
(38,0x200000000000000000000000b4081304004105c0,0xc830),
(58,0x100000000000000000000000000000000000000000000000000000000000000000002008020440410000,0x87),
(27,0x1000000000000000003008521008014280,0x1428),
(28,0x60080204404c0000,0x4),
(34,0x10000000000000000000000000000000000000000000000000100000000000000000b0080210084d4e80,0x32520),
(39,0x121000000680,0x28),
(51,0x10000000000000000000000400000000000000001000000000100000000000000000a0000200094d4fd0,0x1e0900),
(54,0x82000214080146c1,0x341),
(11,0x100000000000002000000000000000100000000010002000001000200000000000000000020008014fd5,0xfe403),
(35,0x100000000000000000000000000000000000008000121009014ed3,0x11201),
(23,0x60080200600147c0,0x44),
(44,0x20420400000,0x3),
(61,0x10000000000000000000000000000000000000000000000000000000000000000000c00812100d014fd2,0xc2210),
(63,0x60081204044c0000,0xc),
(64,0x600812140d0c0ed2,0x2400),
(30,0x100000000000000000000000000000100000000000000000000000000000000000000000021009014fd3,0x1a421),
(65,0x1000000000100000000000000000000000000090000a2008014ed1,0x18101),
(69,0x6800000000004280,0x18),
(76,0x165a8218044210009,0x101ff),
(9,0x100000000010002000000000000000100000000010002000001000200000000000000000020008011ce5,0x7f987),
(19,0x10000000000000000000000000000000000000000000000000000000000000000000f008420420411042,0x4518),
(20,0x800120004091680,0x230),
(16,0x10000000000000000000000000000000000000000000000000000000000000000000200802142d411fc3,0x110601),
(33,0x1000000000000000008018101008010680,0x508),
(37,0x101000000c000e80,0xc0),
(42,0x81000000d000d00,0x40),
(48,0x10000000000000000000000000000000000000a420000024010000,0x81),
(45,0x10000000000000000000100000000000000000a00802142d411fc2,0x300300),
(32,0x100000000000000000000000000000000000000000000000000000000000000000007808020420410200,0x986)
]
private def exports2 : List (Nat × (Nat × Nat)) :=
  exportData2.map fun (i, bits, signs) => (i, decodeClause 343 bits signs)

private def stream3_0 : List Nat := [
0x1c3d816ec93dda1fb9fc28f6ea3f04d43b26a9add58a2ea92740e40cf0cb82473b24eb3b35cd4906db41d73f8693ebb67d35063a3dfbb7649e8b5b87d45535375354d7f97ec4d470870646446680ae7fc3010958758efdee0b62b432a80628b0245dd927aefb5cc056e1e8e4958f6cf74f70fd9bb24fadc3de81fb2481e91fb915fc306a3d23bb089df52d7225f3b46ce691d91d990b2f39174e62e5b08b706b082a926fc1add927d6e1fc1d783e63e76106c7760d1cc5cb60d6ecbbf5c8a5adc3dda30492fa9fb67348ec8ecd585c3e0d6b125cb6086df45fd49000cbd1fad923d1a6aa029fa4837649f5b87d407ff5acdf5cdc1b933945406ecd5823f41ec591e202202ac5b766fa304306ab70fbde8f4c1c47e920c0ec20a9c4aa920dd927c2a40e4902466eaf9d7ad2ac2b7cc35447e9d020b7820b53f41026640f4906cb75db2c60f355f66a9841a8cc8f963c1e,
0xf2a5b55e081eba079ecad4b7bdd927da75b87dc52565d23b822e0953f74f7b22c065e81d2e0819c1bb909f4f6fea5ab7bdd927cc073e297464d4e9edf2e0dddbd8cf8b548971d3d6623b69d0920478b167fe5ab5f73bb54d524837649f6ccfbf5f2d55b87d74707008e48e4ce508bbb24fbdcadc3fffa80b4c8b338019792700263980b004d427ed3dd927d6e1f7b17f4e4969befd7d74706e4ce5169e93ed39804d4dbe425bda7bb24fc1cc0cadc3cf7ac58f292f9ed006d50cbd777f017b26ea416b5cb18b4f7649f5b879a622db355f7ff4fd7b8959240e3ce110b4e38e0d0b076429e7ea2ad364ea7c19bef4fc39d96ec93cecab70f01db460d552706e51794e4c8d13dd3ac848765bb31dce8d84497ca5c1add9cd270ee2ce316d1bb24fadc3ec0b05aa932be0d873b6a3c567652e0cfb741d96ecc7758d56e1f6b0955b39a4768764766ac2,
0x414d40e8f4c1aab28fc072418208dd5c982881dbb384101501139c8ccd59206ea46e55d03b7649e8295b87c915b37ff7b94fd7498d9b225674c2322c065e81c8192e1079c1c1d047a11dfd047bb24fb64aa4adc3d35383a3dca2f29bf61dc9b2b48e9d6a02422e9eec93c23adc3cd92600529a9b7b7702dc697011eecb314e849020641017c0f5c018b6ea11b3e11ea072064b82066ec93d9763706adc3dac9092e69c29d22532e1a75f74a364ad8e0cd512629c0174ec119261296191110d2c9047bd38f4deed322cce0065e49ab24146f0ba4a7eacc40e47c970ba640c414dd927dfd56e1f6980dab241405820dd4c44de195d5b3d2a8d925ab6f14b7725c02ed3ddeeacad488b3382f24a0a5d256623d7afddb3c1f83efbde93ef72d8105263970b009ce414dbfab16b52ddec074fd5397dd8289b1bded8b5595a7bb24f7b401b5648303a80b051979baa63,
0x38342c34d2263333cc1ddc607ef2ccf94fd71c98885905905c11ea282264902266ecb3e3a37552e99f3766b70f8ee666a7eb8e38a398828ae452d8138f25f00dc72da199b7649f5b87d533333786ce692480e620aadaab920b10b20b999b7645bbdc7464ba69add96ee746d98852f83f85cfb37bd414bfa414dd927c915b356e1fffdee53f5c72563b43b370e859405d3d410a6a41446afde17e9eea03414dd90fe9785c6f454dd5e60bde59a6adb29fba7b7d1228d5b7d1230b87e7d8829bb24f410adc3eb83ffbdca7eb8e4ac768766e1d0b28090437649e81d5b87b772565c76092086ecb8d43838c43757a207693e718eca6f8047197486c9795474e36eeae0c048f4922b4f0188bacc0197d8023e2085d31d96ec93eb70f799c63b29b846e110b5348e0d0b081d2456cdffdee53f1b225651d20a552706e50dfb932344eb501211047b51d83433e7c52bfd4f88d5a7,
0xe12b71677649ed6ce8d63d1a5f20b4d25b06ecd6e1f5e15397956b9d7d42257406d737649f6357f57d16a4904939405a741662a82081e4d280d9c5ae6eca793a34052fabc35978f4a5b96add927a2856e1f051ffd4e53b706e50b97264aca7c96a614708b64706af0614dd97687f4764b447669d6428a7cd6149aca8e614d27d525b935c35b4eb53b6ec93d852b70fbfab64caea9135187e0f08242b9b1e0c4d622021433fa76586303b96add927b0a56e1e899ac4b801ca36a476d40482cd70854ded04163706b7281e44070ae0f4ebf720c614e1524c29bb24f5cd4756e8dc1b0a25c5b9145ae27c98537649f5b87b2f1e933e9595e8794e34e2ce31051a4f40ef5ff74146b8b1ad1b5b2286ec93eb70f3b265e71686a7dd0392b103b49febfee9a8d70bbd580650534f29979f73b2dd927846764f2973bf4b6e76482a71686a15f4d0410529ab7bb7a70885aae0,
0x610be6219db171446ec93eb70f162b6042a4aab724d24b89ac4ab7814d1be64e780874f08697cc3845116b4ab84642c5bb23bbaa56e1f0091e8c39d25b014d3ac2266b1d69c19101c29f6bec614e077431524cb1369528eb8cf8fd4ca55e45e52d2a2269693d309bc1f793440abc05df321a37e535bb3dfc06b70f4404b87d8eede0c61ab3b6ec6b296c58b7d7eeed70b2fe8ec82b162aa23a8b1abca3e4bfa29add5f72ceec93edeaa72c6ab70fbd86ea6a4bfabe8b5251bdd3796ea62c93940476fb41661a658820a187062cc0f3853b238b2692fbb338c2569c1da9c710d1892a21db9c820f2a68a6acea0e8b88b08bca31a451668a6b5adabc2759382d1058b7649f6b96c15b87d1d54e5e55fd5f45a924e5013ed0590a98aa081c1a079c293497e9c0b3d7d4226653c0df0e12ad396ddab51677649ee89a701d6e1f4333b465a99c8e992a9d09bc087fbf5ea22ce12a8690790754f059162,
0x1be95136dea152dc0f5ad6201a1c85734926d6a57f57d0de08c0fb3b3524c0dd927d6e1f051ffd4e2612602565b22693120cce68e50e5364dae2fe8ec8dbd6894049a5bb24fadc3ce51bb10fbff67c6370f078407fae5bfb1a032141de9d960e537649eb9a8eaeb70f39a43ee0fbf13b727726b8432cda61693dbd19db4763b89a5ae1058e536f8ee4c0dd9278b12285035bd5353ca4b53767afddfee8bc9347acf30777182b796332936b607dd8d4c6980ea8eac2c5a8a062dbb24f450adc3e81adea9aa5aa3d18b9bb0ed3bbf5e508eee3056ca56b93708556c065bcaabc9cc4ae9144a9be45c4c748c0e60b16bcb0a5354b547a166d605885759875051288a9cb1a6f0b52bfabe87d98b24c1d96749f311a742a29add9adc3d2e2029554f8511bb24fadc3e1ca692fa2d4afe83282d040e0d03ce14bf4e02c5539794de0fb28842ac9a1a255c6dcc9843b8b16f7f01684,
0x984958850ed0eccec935926c734c2cc48dd9a732bf733fb36583be3a0321937e2bdd927db256e1ef34edc1b942e5f31c992b10a1f429f07b1f4a6b1c22691e91101c1845300ca3bda74707aa20dbc6dd092e2bd8dd8dfb3e7f8cfca88f58699a7aab048c488ab88d04fca89a3f43eca60a304c0981a4f4d47eea3dfc07b347787b26d077b56916a0b211a34a31f50d322055c3fcd1626f479162dd927c1f47636b8416ac085a4688581b6dd927d6e1f4edc1ae52b29f26b2a392e2fe9fb8538302c5bb24ff891f61adc3d979948f99ae1bb3f7dbcf768d179adaa72c69351d5bd303d0b0ea9bae0c41142e1fe0ac4fc34c92a10ed075d7c1242f265dc9e70f507ccfd0f90809802c435d0850fd0c104d768d8c36c2bd91a2822445704c0d1c21be58256e282162dd92cd6e1e2c47294d540d6f4dd89816c91e81fb7c2a254e5462696aee22b4a8388dd7ab7f459dd967cb6cbfa6fcb7e,
0x29aa812ef2e21bb9028af81cccd62c815bb24fadc3ede8e297f31b9a46ea38cd3af85f41fe8c48fc77b77b4a1834d8619690d1ec84725b772a9a8a8578f71753bc5d51635d62843bd205693de5a300d7a46292814657102c5b7bc8a7ea9c62242a618b02855f0b16acea18b622df7649f5b87eaf3731408e5036ec44cf2de3d2f91a3549729c1d7e3e63e7047bb24f40aadc3ea72c6ae83ffbfa5f06ee2dec7b7dfc16fbb24f40aadc3ebb29fb57b738c4d842a68d6569d98853b7a5c3770cd02b7649f5b87c024397fe5b9c65fe2056b4458ad377cb7dc14f5cb765e6ee90d6b79011eec93eb70f7968ce35ca47a60b2560db6ec93ded2809ec90d1331dc84cd3d27bcb45bc2bb34fb742a162dd9f5d57c1465e6eead6ef2b92a10dd2fe9ca01633726476afc920bde40a3b2ceec93eb70f9fa25d49e8215a07302823b3a8edbac8ac38b32442b1b6ffea70588d3,
0x1ba9878d50232caac5c42aed9102956a4d934aa70af68cc41a7b1b1a2af5574656b14fd53977c6f89b0ced4f8f2abdd927d6e1f4654a57782c47a87adffb7710c4725bb7eabc798b29deddf39901bd18618890a9f3303a482c6a2a0af319ba1c51be1e650c46354d1751070cf37c3ca0f537d3cb53637f4d438073c5c2acf99549540ba05b244174864157a5c0ab609300c11742cc166ae8a702c10d9512ce2dd0fc0cd1562d7cb92554abd6c82ac2ae2aa5dc5e62b62acdd9714712adc3da300875c6c8372e23cc9102602d460aa524516622e0b357453816086ca896716e87e0668b7e56c86ca19e19ed2ac2ae2aa5dc5e22a62df5eb946dd4c3c6a811965560b7a32b881b655aa9c38c62076471686a2bc1d042dca17abc1b6dd927db256e1f714ab1ffd190db5bd07f0bc7a5b623037c37e37d2ad6ced5ee5292ac6b446daf4902b4b740aa7ea9cd5b7a5195f458116fbb24fadc3e01201bffa52,
0x150d431534309a3084983c449cb656a0309b5345845e56a150cb3c30918d308309a75167c33443ca9ce4411ec951c51be48e48259e54354d2d7bbac8d0cd0fc6b76e5ab52b20e10e66ec93d4a7bb7ea06b7a3d6376798a183e61907f4764b444c66fdc6f2c868f2907907522833567d234dd8c86ec8d70df0e63a329d0cd6ecd6e1e79923d6289187fc8a542257254df22e263a468730643503a5a85b3766b70f2cd190b654e5c52aac099dafa1e51029f26b0b3bb24fadc3e0128c8d53ff6f02516c80a13b728087721904e0b606b67f4764d1da20b6693d4b00900d1846a97d16a44a9394052d451434b1e71bca631ea2f6321a4f16280480652da950121564eaf2819e6c7af290d05b368d92337393428162dd927c375b87c395c44d754e5c59d92aac09b79e59b8db2fa280a9f0d72bb6b64284169ac6fedc93012ba34383460a184f8a902ceec93dbc1d19f7a7ffd0aa9aaac21bd,
0x22c6d957673d965891bb05b2d9217ad4f220a0e52b372959d08c5b1f7316f5caabbb1da92479af02ac16cdb1a71d4e1b0156698b5031556ec8c256e1e3b5408b5d295ac0ce9a92e20a00708f667bbfeff6812a72a996bdd927ba325525658d38ea72818de8d82b23b5b5db3e788309b7a43f17105918416cfdcb3bb24f184b641da89fc35496e4bdbca2632715c13cb3cc0c268c80fc6ec93eb70fb641be89ee23b4959830cf8ed6ecc7a51b52ef28f28c09a4f315bcf2c3b5bb24f6f0746162ffc6fb6c6b2ace037c0ecbc309a5945019096aeefd71844e0a366b6ebd2320e59d27e554a6f46ec308309b454321bb24f450be8adc3d2711f882fb98d0a8642b379563c6c08690790752b095c3983f12dbef1c47c8b5b8b38c38e39004630835c37ca70309bb35c8f755b87bb238b4de864ab051a0ecce314dc5443843b49576a71c53876e72021c21eb3a1848c6318,
0x77a72ec34fc5382f22f86ed7195885a29bdd927d6e1eab0854719710321a76fdd06554ad8086954c6e8be12996f5079588ee4f694310755992dabea68678eb9de0ba8760751cb2e240bd70f73d91a69b57517551504142c0a00520abd3a63a015055a04a705a91b60c2901b626025a58a50ca6c62972903bb22d85202a09e93782a1bb2f9d008f942c0f995342d9a8129c46e609830a416f89809696294329b18a5ca40eeca04a405413d26f103a815cc5c820a2c61822e45cebac1c053840e8b626d4862ac5811b16a1b626025a58a50ca6c62972957b318b7c43843443c414b30ac45a8e00d118217e1832ec0db6b663683670d10d16ae42e616a4c05d0325228b9cb303802c0ae82c1aab8a855eecd6e1f5a844c434a7433da3a8e58b64c12944632e6236b7c4c04b4b14a194d8c52e50b66c542acb245518d37937c2d9ab98b9058c305758a10ef459d55e9e4226fa61062957b18c33cabd,
0x10d2432a6ad02f0157bb24fadc3ef629b38c61a872b7a34eba23266fa951a9ed28610d2561368dd2f82432a69eca5b2ea7ae3ae3cc2e2a7e3ea45098096263a2e1660750b356253821e55eec93eb70f55d3f657569b08554f9a732a373114ede4fa5c4e40ce5c10d1369dc84e63bb3314debc866267d7f0c232c5b919355e5d710df3867a862709877cca9aa1e2602d425a2e24da21072c580a705a94587b8db3aa4f4a50b5c5d931d9bc5c822a160dd927b783a369d0aae61e73b55c4974abdd927d6e1e5768a3681ffeb8115af92b2e6103bb31e95b87a06e61e73b55c573c97481dd927d6e1ebf94d9c669ccb4d56f4ab6fdd0296e8ab81574349583745f07b4a184dab2bb949a3d954d48abe5b2ea7ae7783ae3cc2e2a7e45263a2e07507610281dcaeace311bdd927d6e1e854718e90656fdd03a521a41e393595dca0e9caafe15ee59b7a3c84a7ae27784da97a47c91c3e6,
0x306157b1e93155fd755dcc6ade73b55c573d31dd927d6e1e854e91a732ba52ac6409f29e437493797a4923e6c37deb912a12aa5e2b3374416ba0caa6d21a57757148e54d48a47916117917c04eabdd9bc855d3f26b26d3eee515cce4cabdd955d6e1f4dbfa3b238b4ddd9ad11c61868d3ae88c99daab91c7216c61db9c81aa2a6af01c8ad014d08e88b875958957a4fa6eba10d1f7978a6f765f39c9acb5b87be639523f26d0eae58f68f64f5c2d0c354dd37bb35b87b3ea88ea23c0778d072e1cc538168dd90ad6e1f5fc64d4315342d146d4f4955381bad3e4c17ac8610748a1f345b1710e15374b56b54deeca96b70f3741cc168986bc01dd4e1cb85a35f7a7cf9b759142e290ca6e4715d0709cbad688785a37649e5d443809a74e1960c5c4c73a31fc13054816a3a8b3059a9c2b110f537bb24f55d6e1efe8ec8e2d37766b4471861a34eba2326ae476a71c8546aa1876e720,
0x6c44855a73299333dbc998aefbd747a6beacc16cdd9adc3caed198dcb1b30b44ed5ee34d5f52ae991d45a37649f5b87afe1c6195be8690796583a47ee0e3d05a345a29b51d9ec8a9bdd927d6e1ebe0648dd43142d93b4efb4d1ce2afebd37c1a3b3e63e7537bb24f16cadc3d2b1c7b049c729fada1af32e6d0a85b376f27cfe0347a18ad278b60c53755cde6e22a2ade8c991534f7188542d9b1e95658451dc315aa516cb9bc9933102462d9b5651e98355c93494f82d9bb24fadc3cf65768af8375206622ddee1ce5377edffdcea2adbafb05a369bf5dbba398175ed4deaac5b834d6af5654ded1d1c620754aef9c64c77649f59adc3c943e6a8c3cdd52815d9b762240cc69b55fd748ee0dc99ca2b3bb24fadc3fffcaead2b10aa9f34e6538c36455ed7b793ec68748d7c8f563177c0b9c09b48da2d81fa7fd3eabf1f31f3a9bd662ba4184b72,
0x5368588f91fd6623f5d250a0b6693e55a7590d29bda3abd822efea018ff55d6a47fd8f455ab99ff7649f4dd6e1eec52447f51d9c94f71856dd59a04bd26ec23fff5ad729852b0f34ed59dd927d6e1f7114649595923fafc18aceec93eb70f7c8838806724770872184c18ffeb2dd9581539716b8a760ce8de57eab3bb24fb66adc3dbabffa3efba9f92b06d85b0065e3987f326634324a0dd26d669b31194ffa4948ee6873378b95c49cc0e06b445a2e38c35b036dbb24f1cb0f1aa6545a05b03f5d94f9b75fc55eded7d77c338daaa4e0d239f31f385b345b08b34f4eabdbf6b6ee634bbeac616cd27dcd21568cd3dd399556abdd927bb453f3ec835b87dec116854ec0ecd594ebcec8ab9ac37edbc52f2971549c1a473e63e70b6695da27182d1a4fac9fcbc074d87c96bb1ba8c917c36e3142d02d93b57b8d35731ebb5f5cf47a537a4f,
0x3649fc530d3f56e1fc1a0f09bb95dfb2447f2f1b60f9b237ee823d19f80d1fc7333f7649f5b87ddc0ec58e21a2162476583c7267721da8a083a72a57b3c7572c778accbbe39ab819fbb23b55b87b3eaaaebaa691ba399250810b887baef6323b4aeeec29fb2a84073976d3a8dc3bd3970b62a1174396b0d77e8ee5851a02d87e44484443643593aadc2b416317613b11e2d32cf2b20a95de4c4b3177ed0a5bd22a0ed693eee11f91f10b2852b32e907635037f3749806b8db0ceb81bb86db7649f6c95b87db835dd220186735869308e63a55a970e71484083c699078e4cee57497383a72a57d661af0eae58ef09291d436d656323b4aeeeda751b877a16cc35424fc72ca40ba0b896286db47716c2242221ac9d70215a09daec88f2a69590950948781cb59ebaa5d41721b6dd972e74653853a72c5b349f6c98ddff19c1a6125af31ddc35f45b03f73a9cbde3fd701ff49f1e8dfbb8ba0,
0x8f4b98bb84beb9c4341d5dc84da3bb2d79bdeb3443ef28f36dd6f5f945447879880a7968083fb3d57ebd319afb71d4fc83c7fd27d535df21a3775b507e37c9733f7649f1e97717908588694290f08f10ecd1dd927b5de4d923d2ee2f210b0762e990d21e1bf876420478a7eaca32ade8706951dc4998dafa718cf3fb44beb8239a5b21a461fa3a6bdfdafb5997957411d8d517497ac91ef14c34fc83d7ad73ba68f41d867eecb783a3125234babbe5fe0fc7a0ec3477649f5b87b44aecfbdc9da1b6922b66ffcafbb24f9d6b70fffeb811e86d89f47bf24d4a80b640f8db693c6dafa83f39d7415007fe95af90e2ac06db6b82e298f2f8afd9dc1fc8bee77e16dc36dbb23593ad6e1e9757d53ae94f1fc9823d0d66ecd6e1e9755c08f52dcea1f9ceba0b9c9d76f737b3ec6ee65e0fee60beffae66993aeec93eb70f168c6d9f77a567fe8acfd,
0x7ce6be8aeb2d5a7eaea3b392d876afbb24f2bd6e1ed7922b66ffe9faefbdc4acd5dc79c726ef2719d3764d5f7649f5b87b3ef62f22ef2e52a938372872648e9d64244229ee9709bcdf5a3c3b8b38c33f76493725cf8a76badc3f579b9e11b2344e928f05dde24925c1aff2ffa472124eb6afbb24f6bb3eb70f3f9252b11c91e9c6af72769c609f7161b6793ac9cef0b9457e39335f40793024e8a79f93047a3feec93d9f5b87b8d5ee4ed7fe7f450fdcde6f6adb8befb19fbb24fb98adc3ef62a012faf2b8313772434b009d69ce47e9bcf71ff7649f5b87a563b422e0953f5de7f764766e1eef2e392f9e59ecfd4538c7968b3ef20ffbb24fb94adc3ea92bf3837ce7cc67eec93eb70f420970e0d07a0ea0f1a3bb2358d7adc3dc6a1c2f727692e9a2e2d0d53771886e472fdeb82c112f9e6f1ac79afbb24f9d6b70f77079,
0x15494b8ce8826c910266a1089813e0afa64c644fb1b6dd927b9341e64e0f5b8799332c33139439541d4b6439cc72c460798a18a9a9d4b3b3313d57c2d8339ac1b021c21e21a6265541ea1bca1a9d77660b8e633d3a97d07ec3bca3cbcb1a90db4da1a66b2b7a0aa0b275d27e578af91648a3b39cec8932189a57b12410cdc36c691b6dd927d6e1f3ae578ac4c0a4106a436c699ac7f47647161bc766b4471876a4c471c76e1b872021e22eb409d755215809d86e3765d192baa414b94787d86db7660bab70f6f44aa82c82a9ac4404ae4c0a944f89d7523bbd23dd9b80746a3648cebe6f4aabbf765f3a0f32707adc3df320e8c99231d5bba4e95e2cb6434404ae460a7e8612aa87a66923dfdfd7b7c6b648f7666f7a5515cd6e1e87c3abee0e8c9a0f19741457da049beec93eb70f6b8a8a6bdb97ffc1ae5ca12b2e21c9861123057bb24f55fd7adc3f8348e7cc,
0x1bc70abb96da93d718c74093879078b0c8806c08786b95a09d967acf8b01481441f348f47e8812d689d8740a4aa1acf87437649e9ec9f8f99026ec91911a10f56e1ea84ef4e5c2d8e5ac41742c30fd6ec92812612756e1ee90e95877584403edb3f0431dc5b08806c08795a07095915d1cb1c2db8048ca361e0dd913772b80bbea92dc9ad923dd9278db5bc1a632ec62ba6a2ba468543c101427010ee48683ec0b3a9bd5266ccafbb35b879a95033edbc2913af9bde512aac787db764782b70f162a361be99848c6f4b7e3527cefde861f31bba668754ad0f0f06ec93e75adc3e81adeadf8d492328634ef9ce4cde0c54f98e55478e583dc95d439dd8f037738c78352adddddfae2d93643ddbb343ca0ce8c3ec95c9f15203c1a4f7905b1e6269d77649f37bd27466bc4baa06ad5e4152fac7989923dd92795eb70f8061b642a48e75b80a3648c80a83ab7280883e6b6434840,
0x3e6265bf5cb933e81bb7feb5be911f5a91202cf543e6b9048937649f5b87c6adddc1aee03ede970d6cd704146c22221c1aea7855e28054d5b8893765f529e1d189e08b14d088b5ad122b6f5af7649f5b87cd75c42563e68c1831014272a0fff5f010ee56e5700d70d6c97c4149a28b770cf668243ed44d41c421afb8c23e7bb324977be737bd2aa640620a71a650c2561dc84eefdd9adc3d2fa932b5fde6f72848a72620ad27dc45bf02bc9bd3e63f53ad8f62432c1cf9ed1b2465d371d0a07eb7660284e021dc8742932e0bab349b3768764ac27667cf6c794a8603a1bb377d6e1f375c8ea26ee570097d4bc2f37a2f5b95dfbb24fadc3ee22df815e47410a989b8fc519dde3c146d5488c09703bddfa410c98956d24774d77dc00f051b5b94fc24d0ee3a1bb291d6e1e3c02c4e90ee4e4dc7e29872ae94af72a400ac23386ee1d50f9de1cb3126936c66e,
0x11f953da04bd22cd0188f132b9aa620a23cdd9adc3d0c2a11c749897db585e6f6b4b7223cdd97ce83c7cc83aa842cf765bbbd2a044062327ce83c7cc83aa846ef7649e4655b87a18219706e3b4a5f35c4df6e4465bb24f8784cae6b70f4be876ffff7ad52288cb7649f5b87dc425638f3e6e398308c101427d7ca83ff010ee56e570097cd6cd68d7171b6841e6de5ee4aa5c116513507377a4f24c1e250e50a2722d22c851222cdd9836746a0e748c374a224dd927c9249d56e1e32177d025e92041084ac3943e6265bf5cb933e81bb7feb5be911f5aa3b36f3f600fb7a3225c35b35c11110e0d753c2af1402a6adcb5eecc0509c043b92191086bc6d290890db7ddfbb24fadc3cae77779085025e92031121164ac26572415ff95f7660284eb70f8087724307182d2f8f59bedc88b3766e488920284e021dc90c10c8173dd4287aa436de449bb24fadc3f83728,
0xdda744e749331d1196b750ae4908c81e57a06aa6ae055d22857addd425b92ae465bb3a55cd6e1e6ec72c9758920a6ef47b96b159ec3e2bdd92793f2193adbe34ab70f05e30863f892b5d57476afc89eb98333dd785c1c0edc9415a53d43761d61fa22021e9765af766629d194f07eb49188d15995a075875b7649ec707ba315ffff5e7eac29155abee7983ddbb24f3dd6e1fc1db92ae7bdd927c3c2e6b70fbca876ffd2fbd7ad5228f7b71dab5ca1815f4ae2b332bc215e9d95cafb7a446480c57dd93d92d8715ccc8ed6b6ec8f2e22df815e6b23dd0f17950ec3f559dd9278f72a6e8d46d7048c1d7cbf0eeffdb936f25c24d25f1a52b0d9bd3074770f7693ee00740de953d278fd0f00e81bd0f76ecbe741e167c7adc3ee99f320e90010a10ee37c88067247708726ee726acaa6e55ebfefddb9635237523f2573e72fc3dd59dabeb94,
0x47a478464479b40d46c0af2a9de51236ec93e02a0210c10d08f2dc9baac383f54979957c479a4febd579beb91ba8de29e0b6fd718479bb24fadc3d8e0f168a06b7ab806ed2eaef08c9231182028eee320210d08d349f4293dc858465b5c091537aafd79ed377bb24f3dd6e1e9583dcf9ad7d7af72a031db95c0385a29a20147bb49e9189157113dd42961c8581fbc8fdee516bdd927b1c1e718e8d701ffca83ef5c09143ddbb24f7ce83cadc3df320eb833deced1662b6ad3ec38c703e7b1ee9245ad8e0f9e4b7a3a615ede937750886179154937ad7a3dd7897b0b5de939237750886137de40f76ec93d8e0f1ee7463da3ac2be56ffffe9155a8f7693c92b599934507c16f10cd2c669c691a7472480f8fa4f096bdd927bfc3fb49d1993fa11911a02c2da28f67bdd92795dd1bffae09fa7dd2288d348c8cca1657a06aa6ae0ebd2288cb5f3bd2,
0x54054376423adc3c678e806092daaea6126f8b8ab4061860b764a420f5b87bb819d0c13b926d1b62bc949de060b641a40096060b712a5ac843c0a8c0693f274746986f8715319ba04720943153547c5d52012045a96bb26c48cd74033745f034d0c1b654d17512a10404699833c4a4e594e0b000f766ae9480b194206006085813d058350f094b334952284a9acdc33c3a8e594e148164600b8aeaa2a8b18869421de894b767128781501d5d27c27254800f47987914814b3530ae84754469018558e0fad23a019e299bf54d13d3964105d55705d858c2d44c15ad37c03d5ac5ae16a16ad25f332282d9154360474aa8ae8e5847b2c53594746e848da4ff5ec3a74e64da6ee98e543f319ba4c31d050c53f53547c2d9228361170ae8469e5cf324b11e69135905e85704a12734c717548552014817145911a691a1232d647977811aaf37b755e458707d6bdd9aa6746b80b8e4be79aa4,
0x60e437a30c3007410db0f5a926c48c5c44689cc3a86e8e59a4db0a70b22c118d0deece253d28d2ae8982b408d3766b70f3cc76471676671876a71c76e72018254a5481bc182d91422821a226a9077a586186d22e21eb40182dae06ba4da6ee52e56430dd06086022903f2fa90e180dd9adc3dfd1d91c5ad11d99c62f01da9c71db9c82d0060b4f329f2349149168b8180db0d5f1dfa4f85e81a2a0af37a174d799c747e622bc22d77649f5b87b1c1e2d16f56fd3d98dd033cc1dd94cd0d4ae31aa858dd4478030fb7c3ca51d1231a63771be1c537d5363cb1ba2f80dedfc11d0c1e632d38046354d51f524739754d448952117000f766b70f8a43640187e2a033c74075037b774574860ea4f34b72a00e700f73313d22811d213720a86b2d4880cb51803745f0a18a9aa3e2ea20e182150ccd2848a00f4678e80751cb1501869063bc958960031945c42a1a9b46d84a430db9343a6b029c2e2,
0x9dee39fc22554128d9e29fbd7b4c4d69fdde437a4aa33caa689acb4ab48af8eed3c947a73f7d935045004271cf7649f50540502dff8ae9fa7411286427f6611350c90c403d2551c4d0af7649fdbb3dce05a80aa09e674275bff862a7e864b9ab30e39fd12a939b446acf06bdb86c02b3a619709dcaced935953ceec93eb70fbd88388067247708727cad5ce7dbf7c61564574543dcb5be741e3b9166e4cf99074afbbe72a77823272c0196a5986dba815e5888de0efba6ea8b04fc71e97bced5f766de2f08e6e8c8fc1fd2e950dc8740c3cf90df4fb094f30b60b06d3ef58b3bb24fb7eb7a7983bb2dc619a5eb1a92153ec6d9881889baa0b8d3a86061aa688221bb0d5f664b3a279bc19883e3d42d935841c43c43969d0dec361f9643ef28ddcf2d5c0de0cc55a848d957f47641bc4c8b4429054c86f4ea1871802cec89ea5ec0c11754394164154361fa3a2466ee6f0,
0x17313b46dd991252e92faa0bd7ae0b5e92c85d675e56efa03c98437bb249cdc0b25d2247777feec93ce37486c87e93bd7fc364936eef2be8e3b02c8957915049accf1ebc37ab7995e263c3597915983b08cd657929f6aaab54aeed58f82ffd9d6bb86a2bfdbf7413b071dd927d3540b4374e5bbcdecb9a52a9a7baa08fe0e3b94428f4af80feefbb24f9dcb53f6472636d2f77ebbd71f83213d84b67169c38eceefb3409df4945668552c5ae93e7e897a02d412f4540482d31eefbbec4d5983d73d816bbb24f86c5827b8fd1e34286544bd01a454c7e61bdd9816444694874160a021596b3bc895d7aaecf02c1bb302cd210d953d0cd0d1c3d985de16bbb24f3f63f41609de160dd927c0b2251fc75eabcde6174a700b06ec93e1b9ee3f4e3d0a19512f406915306b86f766059a521ba0215ce82255413dd9e38f6993f0fddc47a437bb24f8163f4,
0x40d861af896b80e3bb24fadc3d0b36b03950ffe68b83a7df7dae67813d06f2b080c945761d3f8fbddda398006ff2e9820e92c83d27885c74ad319db2d0eb77d8b43f26efcb49635c1cce807bb24fadc3dd91c5a1a98f594ac7687cdd990b36b03ffe54268b83dae67813d06f2376b0884e69a3817fbf9691492d3206b45e750a0ca12a589e22f62d626a89caceec93dc6a1c2b70f7189bc373ca437ff6855c161c4b59d74be68b79d890892b3eecc4244440b4454463494471cf7649f540e8d10512566dabbc75945963c81cf77696a0201bcd9ee70c4f5d3ad0c8f61660714acba4acd417ff7353bc8332ade63d73d34481644a419fd07bb24fa729dab98816696ffcdb24fef7fb4a1c767b8e22b8627ae8647b0b3001cdd561afb2ea8224d7a00f7649f4542c102c9580301ed9344d1c776648a05b7779b3dcc6ef5d1e8e20f6166071a72,
0x62c2dc4fcc8c65a5225122f0162118043a79b565277a47aaab060b765cca11ab70f7368447384c873aa54550180dd927d6e1f5c13f52d934491dc1b5f79703f1f4a92d0761c3344c884dc8b5f89e707ef00e9a831d42dbdd92d5d188e8a014c95b06c0a515e8b5da305745762942d776bebe6885837649f5b879c7afa7df7e0e68b4b81dacf41bcac2032515d8724d3ec50aff6beddce6a64a64017e5a2f2023a85060d80d74b72c014a5ffbb3fbcc91f7267776183b45e404a5675084652d064222765090d81100d710f52c2c02565985ac5044852e8af0285ef9472ca52f15f2d32945b6285bb29154c13247dc99ddd860ed179012959d421194b4190889d942436044043c35d4b0b009596616b1411214ba2bc0a17be51cb294bc57cb4ca516ddffb68561161c4a71dd927d6e1e95883a1438bcc9b3a653615c1f1d7b6e841eec93e541d1b83ffda5a66fbcd14616d6918de5c7
]

private def stream3_1 : List Nat := [
0x4724806abedf68ca1939b99919f607d8174b09dc5dc4d1335224fc2f82d7765d192a12ab123a9bb35b87a4b3ed3ec25425a5e902dae865b6c38f499224f36047c7471d2ec1917a97182dd927d6e1e304532a8cb5ff37aae7dd3300f92c37a60aae4c0ccd2d13b9ba0174f3b33c408a14bff7669a1d2f9daba307cdaa61a97ae46ba8aa6b5452e12d31232dbb3dff45d192a323d792d6ff2564493b2471c60b7649f37aaee8c7dc0b3300f92c34660a0fe06666d09689dc0b2d750679c1f3a6b7a9989d264e646e3d9a5ffb15b0a4524b1ad26990b4fc799893cb607e9798641eec93eb70f6f60529d6507dfbcfff7fd0a3790b05b64b61d690305c1cd160577f4b5f1e53247c48f4b44962d6b3bb337d3256e1e2b94291e3b748f0fc48f74a9b249ac37db1451f0c16970287508ce65088e6c968e70e74a7ca64504305bb24f93ea2d8228327365a58,
0x6f20599855d974b8640b5e93caa5337a32810d8d3c120a5b55d3ba9d16bdd927d2f0bfef37d3a56e1e91492c3accb1adccb02e6c950e703dd61cca2f24d0ec1dc8a03d8e669320fb4ca643bf31b2dbc8aa67530d3381f54e54c6ee29e73a96e1b020edd9279e71e83a31287ca63a9943114c33a596c76bc93c1eedd927d346d5f2e90fa1a1b516af050201fbc040757221e16bbb34495b87e463a92cdeab8f54770ea0efddb573b64c35833b53b23b316ba4f8fca7124c8d755deff7166396a3b0532a8f53151bd25a5eecbe5d2e8c6d43a9514b44b8c48f56ecd2f0bd6e1e92c32cfb4fb09509917a43b1bb24fae41d4adc3dc69c61201f69f612d12d5792c32060ab1ccd209ba29e97a3049632c9153cc990ea141897b154726abecca19399187d996974b08105dc4d00b4ee9d499a5eec93de4b51820f929b40cb42f15a060599837aae41d471a718,
0x4a48795c84a9bb3114e6939c0f4491ab70f4bea4c1d6219cca8ba5e17a682aa4b07c6f3a03a2cc88e2ebd1dd927c7e53892646badfebbb9a4e702e6545c7414d828b5dd97464b64a84b4a8dffbb2975b8796b7fbc140807e4bbc040712910725525f50225e93d6b3cc3d66394cde894b49e0a0f37a5af442a543c20edd9adc3f2320e4be2464a871a252254f5ec2b5dfe47843bff56b5af4962f52a94cfc81f7a44a84a9ade54297a93121e35608681a9981f63d7aebcef492001f5c16f540c2b4564903b7da1d1316ecbed5837e597100facef864090463463cefd43b1ca967dbec1f95035bd69517b77256183bbd7766b70f71663a5a38c5e912a029f91f750312d7b35602d3360cc0c4b1a4f62a37a92c1099030521e32e6699408af63b6e8254d1dfe3dd91e2d64a5b393ff126d448da79474c1f23cd71663b8c5e92392403556b3d63d0,
0x48a748839ade01d29e11e189ea030342c6ee4eee3cf04f330d3c461c5f27a16a1476ec93eb70f1d49e8a38a65532865b5e2304c803e662f4a78180a0aa0b343068520360434aa0aa838c4f5bb306d334e8d86e90e94521a7a0de56165cfe22f1dcc818e4cc3eca3b7649e994ca52ad66d86ecc7bd4a65532833c6f635665f1edfa450cd28629609a8bd8b593d098a670b32978a895415507189eb5e21e286c1e315409ab766638f39d1a4327994f9e2057161098b49e7a0de56165d0a4fe4c6658fbbd7765e083f25cf41e00aa45d0399e438426a14e3d5e12a6ecd6e1e97c3a9072656b3768b463a454f620221d1d9176c7e53ed6ba96bbb2965af44951d32c14d0f9da87c8b9e083f780ae443c4bdd974d6e1f91dfe95145bb60ef99b12d5bb51d31d036f21e3db3b24af3dc3b325f3de12c3e011710f2993e111768dc0de2b52a513b12c6ecd6e1e96c974f041f92f03780,
0x1bb24fadc3d2e92dbbf94c0de090b1e028510e0ed182df8860f684bd765b8ad771392d6ec93faf7de68a9fa74adc3ef574cb05343e76a3aa5721a1287d9d2036125d0b28538eeccdd0be8870ec93d0436abc04532303283c202c8a3c319450c13555d54d27a17516713012d28a4627c718101dd925428eadc3d2d0a492f87529e4cdea41c92045cb58aede9f6d30874777aeec94a3c056e1eebc1cd6f08e90e657a94e3c33a539b14cabebd866c1ce0ca0cf27983ecb9e0e3d0639d61cd023f35e4cc3a829f52c1a933611416b1315eba4f7f4764639bb3fb3b30850b0a7b6f529954cf1972782660a736f56f2b7a65d0a0299419f12deba990a55aef5bd766892212292306ff5d97f9a1432031a29d0df67a07e5bb92d610a114a693e030342ca149e048c998e3dbd5bf21d30c4cb4c81ac962f226695c0cb92289e16152c864581b61496ec93ff7a5eb70f4964b4,
0x28532723331f1eeca5d6e1f36161cdd4553d025c50a5f1bc92f8a7b7789aa5c4bd27b0c3131dd0d16ade850b4943e97791c74384bd27a4424573d230cbebc074a85885561c4a1fbc880e93d2ec38d18cb9ba90a8a7437dcff0a11e84074943f79045c84ddfa5eec93eb296ff0ed05a92d746037ad343e5d3b5250f9b521a7c6f041f92ef004c4ce841d295ed372b3bf1d2f32cc1a1e24b5ca03d8f251f1e93cd6c1ca5e6728a6650cb6bc460799da163b364dd919624a01ec1eb060f6399d49471e579ba25397b60f7649f7295b87f6ce91ae93b9c7af4a7297b71c42c6747189e871660f7649f5b8793138f77f2971c42c718a14e3e4dc590810e1ba0d89ab0721af75688c4ce929c53ccc4f19450c55d54d17516728a7c7956ba2c68c428e21a60d4fbe3dd95505527461b029653e28ed5166f4f8fe3dd97974629a5f654839af0d6cb328262,
0x1ce15accabd307bb31f94f4bd6e1ebaaee3b092cc77da23c7d84b69bd063044a83dd927bfc3b412d16b7ad6e1e974b87e37a4b3ed3c03ec3c225b3c353fd7a5a2451ae65983258ce6223d029a5eda437737535a254aa4c44f4de4f3a1442860f65397b5d627ccdebbb37ad6e1e97497dd7a58ea4c499250fde41af295ae9af3d7fcb7525eda458737535a1554ade57f44c5a4f242efd0b3e3a1462629d0cf5adea47324bccb1f72462f77aeececd2b77d1f8e8cb5954f5b324ba5a3411fe485a4f25bba42c766a1476480fc7a4f250fe366c853a19eb1c648dbd12e9999643480eecd3fd7d6e1efad344971151dcfb110cb5bee24824b5bd3ef5707ae8b44a55b0e6b49b280bf00a129f4be11437925f12152325e93de7f1a1524650a40749f014bf8c943f790878f3426766c9bb24cc6375c16f4538ce3a84bd27d874d835a3753ccab70c85565,
0x262adc3d259f69f612dad22c24a450c444c5a4f6b492ca7b0537469498b7649f5b8791c25d1214dd0b12aa850a496b252a0627a262238dd91d4c49074224231496ec93c977464a81d43fd6b378434b7a29ccb4893d6ec93cab8b25746626a1dbd1eb4892f32c950c0c7f931693c7ba5b8ad031144cc02b1112da41a349611c6b569ec74451bb23dc4a1fbc82382286ea3f26ad3d6b31c8eeae443c84665c2235e0ea4dc7bb7d7b0b5d12957211c6f77f16ba252ae4228dd9adc3ec3ad21ba9ad2b916b252b7acc92f3648bc934762b8664e74fc0fb7387de79bed3993ec39b0f76ecd6e1efb8fb0874950f379eec93f6ee8ca64a7c2b845047148c8555e02b9bb30bd2e1fd6e1e8360e6ffdd229258d732cfb4fb0951371d47bb4b99b0c670ec22f1283cec98987107bb35b87a5d25b39a3ec755cc9f71259169f786f7ea670b6c7e8a427e421a7e27e05405323a0,
0x10f6ee49619bed25a3ec15769551293d14e4929c27add9adc3ec38aa86f4963d23ce7da11c7d86b44a8d59556ecca71d044e238f291fb5a22f5c5e62b79e58aab47608f18e539bb35b8795107ce80e99aa37bdb23924b3dd3ed3dc3ec25413d6ecbb416b7ad6e1ee3df18dfe5d2e4f492cfb4fb09699929c29e2a2f8f49e4a1f6223a82995169e71e92f653dad5228fc9ad7be7d1e0a737649f5dd4466858e38d74ddce319525716962c6e864f5bb24f80d6e1e5284c5f1cdd7297d3957084504ac45f1e93fe3b0e27a42af8f7324ba0ca537649e4c5708e8d354c4497055a7c8e09eb686533d6262dd927d6e1ff19287d2faf20dd14a858d79429f1e9eb1e80283d7b346658c991c6ec93ea23371c42ca147187169ac80c07765d192d12e0ffc49b720f49e96832381248fca75d4fb977998055ac752b9098a2a7a44504ac4497bb24f,
0x37f3378b01e87e77649f5b87b7b2563b64dddaa2bfbd6bf99bd218f39d9895d92db8aeec93eb70fffea2b9d5f066dcffb862a1f252bdc71cf35f6261bb9420e6f263d8e1ae850cea2ba4fb0e43e6b811c1dc6fdbcf11bc98f428654fb470aa8659da4a45766eb9d5c9d219e3c74321df49ffbd866ff8a4735c1de1afcb496fce93d2ff30bcb715a0625a22827aa192b1125efc61f9fe4f41f251242b69bae75751960418ee5395147735e3567e7f3bb23a8e8d2c0954612b6dd927bc14080925e43c040713121e1bc57209268ad13d09214e8327add9262746b844be4aa9b93d6ecd4466697464aa380308ad6ece649741ba35447512a92a2580ff3ff7643fa5c9eb322b41f252b61bd258761f698efb130d7f87fa78529cba88e15b6ec95756e1f61d4d037fef29cbadfe238e68fb0dd4e65364fb8fbcfc0a7ca64a802b42b5bb35b,
0x4cb2385542f676baa4a1a919a3ed1ae6e997430fb0c4067439cde499137a9aaba208202234520a345542e48ac32eec93dda2b70fb0e6b8a3cca37e57b78b7706b930a1550a3b32462303793b264e6424d9989bf4c8ead2133510d1130da29e1977649ebd9e22eac793689a15243e7da385541dd0c37424a3ed32df61bc93226edfa1551351a27b1010b76d466b054b7649e55d5b87eaed7c92cd70297be19f16e39f69cc9e00e6b16fb0e6cf086573878611c7fe4e768c14297f4f78854ef8b6f71a543e7b6f8c5636044043d6dfbeaf82a4e782dc65dd975a7f49c1370b769280f11270f24aa2970b70ca2d32910a916f2dd0a96ecb9d3c44db3a31433a43a561ac25137c7aaa8aa047d6deec93ee3ab70fd5d22b83c5c1f4adfd174558590a26d9da0caecc36035c66cde4ec92ddb3936f7d05901a86269a8d07f0cba2481f94f0de249b13c657b0ff49e1f25b8e6be1bf2b3a0124,
0x172d0cde8854dfbb33b249b0a944d21f2033ecee4e928517dab1bec23726457763dd927bb456e1fc1ae4c2854de8ecd428ec926c2a4734970df8a501ac6cb65dd927d6e1e1f25b8e6beae032af7c1ae67a9c710b1c59c63f3b0d9f7144ed98f26d3d48612c11dc8786b83c9a1977649f5b87c54caf9c0f5ab3ec70ffff5d64d853f9cafea1f253a2b8e9eaa3d0c27d383960aa84703bb2a4a1a919a3ed1ae6e997430fb0674de42dd5d0b754d14b10110427a13045d45e49932f7649ff588077cb0e15289a6b843e7dd1f5508e077430928fb4f01374cb7d87846f29727869ba150b751a70762f11a992e14610f10e2d27d77649e2494694374984808e7a6d13d87f0bc09814b85bb7649f44c9ec9e8404249a4f6beb8ee28cc945673561d273d50f8ee8f7da0355437effc687e77649f5b87fe7ff1243287c96e39af86fcac93728744c7a3e4da7a90c27d383960,
0x19942738b71edd9200bb4bdd927d6e1f594b6f60529b2ecbffca158cf5b9f3cc38a563db3dd3dc56749f7a961256b8b0eb1eec93eb70fb2a566aea2b9efe58383b1d8735c5a4176238833d41dca203c777d5bc90f181a8520ee6542d1a8e6cf6cc77db9c3dc1e21db3de3e0194698882dbfc8f24a329028f1725977649ecffe4622949f9a9ca513327f1652dc1727e77649ff943c4fcd4e528b6a3807c99f54c5c078d9fd2862785525b278d9fd2b22a64a049e3008ae90421e4a44a37e7765f09ce9d194c8cbbb23a4374360e8ca6cfbdd927b8d07c97df71c5739e6bec4907570194d707af2b1eec93dfe2b70f71efcd87595ae3af5ecbb3ee14d8e5823bbead7c70086938869b8a1e21f41dcc9e0285a45cd9e10ef8ee70f0c854fedf1bfa1100d81963ee56887aaa0790822bba224fcb6f53266f7d3f96e0b92cbbb221d9ba325f7d77649eed061,
0x1001019c624d9c585bb50e325b4d077c7c55d9451691791828fcdb3b1a6e287c2e5bb24f768adc3cfb9a097b348cc54b838d5d91bf76640016ede7c527dc295bb24fadc3d2b26eb9a8eae5819e92cab71c73cd1457392c49072ae2385d87d2d0d7070cd242ae647a926887ccb43bb9b3db31f6fc7d4c998b69ce1ee0f21018c293f9ef09c0b21f00ca440364438cfb5e32ca31c0fb4621f2fca5e9736df100554ee57c6ba6ee8a8e312007d5cac662862050c374588a583242e42f8da81395d13b36b33fbb24f9484fc1df753266268a95b02702e42865cc5c2240fceca54ea3ef7649e9dcaf9151c624073c572759435493816427e13332cb6ac61a9622960c90ca0be36a2d115d13b36b32f56c96986363d6305562682766d45b02ba2c46d652c17c65e93d73653924bfaa5e87c96622e38e78aec258935a1e597766b70fb0eb8443e6f44b820cc468c0732e89a,
0x11649d000d71e244034ccc54218bd278365b4a30a344e42e5bb35b87f3e2b497095403cdef49db172ddc7c47bc87ced4368fe8f6cec841dbe6dfd9ee1d991c8cb8cc9fe9ef3e24ccff8f80791e94807da83d836a6e64fb08482385b4e6ce70651b02201ba78d3f8900b20b989c14106305c08185c8c38c207188a827b1fbe2f8b70ae44fd00439d0003a4db18fcd7dfd2b82b04a41d2d6d46d22b81ced57c57e2a478f46985c96685cb47906e9498c20b209c093087254ac64fc480afc375a34c3b8328b34375a3b8f229128f1730da6ea65b42e43b83c8b3ca4c2cc312c82e6596194dd94fe2e65041e820609d6785985cb47887707916785bb76be7c52baf3fbb24fadc3d2dc79fe1da05285b896e39a28de23b85cb1b76463bb33e779d58484d47f0fa3a49a6e2668968d753f0514bd9bae756fec579ca43c7f435c1e4d05cb766b70fb0eb844be6f443cdf475571c16e1725eda19bf,
0xdd927be314e038a642f91d2a4c2619c141e934726a6cd53f9d18fea12ac25cccd1090790a084befd5c6305c0818dd0c39639b60272782162fea9d791781758670cfbb2158d84fe5042e62fdc9f1d963b7bb24f71a66b70f9fd76188185239707028c7edbfa3db17d84472dca04af49fd9ee10c3ff80c80e6ba7fa7bc4ee7fc7c0328d80d966a50c509004afd000474948604600944bb494c3413fd57256c240cd77649f5b87e36d14958ec8ed0f9f3eecd7911dd79d58484d47f0f49b89a53b13c0a29908c13f1b76106126fcd685c2f9bb35b87d875c27be97c879ba5538f3e6e38f14b8a7f1641dbe6ccb8cc91838e514006ee6fe5f3dfd6124402ae8eabb3662460dc944cc0c79bba5f1bf750a0c21c21e1b0c5e2f6852d2800c20dfecf4d2331528d5c59bf718428400aabc751018490faaa55b8e2ca28b48bd479767a18bdd5dbb925922b172f9b35eca79bf,
0x49eec93eb70f14b4737a4deaa958e3ce3953fbf1f92c07011dd7143cadf5e2df9cd7bfa80c80126ce30e2d53e9878b9596043c8ee14eec93eb70f250fdc719d2d2b1da39f8ee43c42698bb33b219f6580dd214d26d897b490ce8ccd8bf75751374b299f7649f5b87a583fdf49929bc3450be3beb9a88b6cf4ab9762387908333a5f7d63b95320e0af6cd7490ce8dccada8776126bc6f2736d4f6ef9b9c27f46c2f51851881381643db3dc3de3e01946c8870be380a2fb2e46301f226883adb2df2e10ab24f4a186f15596d0902b757e83eecd467ee3cd53f8848860621f11779f18bf46d0071496d19d81184a3a0d667dd920edf375b87d0518718447420476e0e6b7da732d4d1d0c41f61cd9ed9ce1ee1ef1f00ca4383643619a9433e20de54e9fc5cce34242f3399f5c73f8d8ab671e8f20f31262932e81731381640e41202d92da0c46316f2a7,
0x10f3394cbcaeb9d5d463fb8336e9bdc2ffd95172c390fb4f9b4566f2e7ccfbb24fadc3d2b1c7b9f71c2bd8754e97c519fbf1f945b795c73687c57dd94b6ee43ccae22a219169f3638a944d21f1052f6e395f7ce012f4943f71c965743c4269367187162bee27aa71073c692be93cce4a1fb8e68aa3c62173ab2bb3d4af2aee17fce92aa18f3d867dd927d6e1f8da563b231dda1d99f3170a4867468c173595dc5ae862376509a22a21925916b2b170dd927f3f2127f6f7464ac5ceacae9d52bd1d0ab9e406746c73349f0e3d1fbb35b87d875c219dc7b9fa3d72e3953fbe67d33e8cbd880aa67db8c5fd6fa4f192b8439219dc7154e21bcae39b43ea3f7649ee8c958b9d5d459e90fa6f7fdc3b745c456d399f7649f5b87a4c14a65e67b0eadc5285692b35687c41dbcc419944d19720342771dc5a14a142dd914915a8f,
0xcc8cba6238ef28800f2dc5dd927bc03ed0674749adc3de09e11f61e1baa5e6685529d3dba9880de157b0a944277cc812bdd5dd9a183d6bead875a419719944d3751df1dfd0aa61cfc56e8ff0fbbfb35a214297abbb24f2568a74655fd7b0f0677c8ec67bd2d2cff5951c9f7dadaf3abbc7c9b0d5977649ee8ce90958e94fbcf33c461a8027a16b19f7649e93adc3ccf4307a5f9637c0e577daa486746e64fb0e6ce7165250fb457552b31b768e7dd91d9ae6ae32bcd7977c93dd927ae757519be8eb70f07a1935d7069d8d78e906be2cdefff3e368e94881a996d16f6dd4c18c0c20b989c09a141079079b0c9306c06c8871743352402865b4eaeec93ee12b70fb0e3e232e89a33263c68c2ae9bdff7b63be38ce7e11790a11039f27d73ab9bbdc0da2123de6a65b45bc4ccf80a60652e61b02205041bab2e9df1e44de97be58de92c57dd927d6f5b,
0x9f909287d24a3a08a0ed1d97a87588287c0b6ae1fa21e2201b2566a3f46732bbd2a3ed22c39ad32bd279287dbb0671a2af5157f5e3231947eec93eb70f4ace7dc7a3bbeae3884ce30e2c9ae364b95eecd6f95b8d77fa5a3c943f5c031092c3397a84c5285e990c64e8bc3a5d2bcdf344339bb24f23e81ab57deb70f299eb1ea4b62563b613eec8ed4dd4eccd5472188d29da45870c451efbd1fa4f6b4d5bbf2789a8c72bc4d1067f1268f33e2311a4f188250f9bc3455703beabd859ea33a518cad65089f8ee99220ed2e95dae925af23d2319a4fb48b0e68a2ad1fcfcfe37966c62349fe5b5a6addf93c4d46395e268f3083f149aa3f48fad4f30f50f59c59c61163c3193ce5dfcbdd927d6e1e9592a14fbefcf9de714ae4b95dea131657bb24fe2d6e1e9584a1f768378c6ef223b9d91099d9b2bdd9adc3ec3ad21179269ba9e70825579a,
0x6ecd6f5b87bbe69cbde01f69cc83349d194de09f61cd97a17e8c21079b78cd1ce14a1535f1cd5acd2e69eda1a98f0e11fd517b886e1dd2d1ef099b53f8be027f1e41949c0b225788806c887196cbd95cb062a98808e16d33ed78cb28c703ed8c07cbf2cbdd3f56079bdff70a2e1d24fa31f4fbb24fead6e1e959cfbe629639bf7577663faa3aba2418835843c43025248a5445626219a09bd19da3a373f1f0a2e75774effb8516b4fbb24f5bdd192b39f5ec52310d0d29d3eeac5b6ba18824adfbb24fadc3d27fff574ab583c172b23df3ad6b912b1c685b1885bc95a2892abd1ecf493dd927d6e1f69161ced8d14ed4555bcf89a30f28f4bc2217646b6766aaa2c2dfabbf77195d7c2740f28b7edeaa938b7eecd6e1f71480c89c8b0f2cb7b8c3cd31438b7e7a715d1421f53102c9e0a090f151a2287106ba2194f96fdd98ee74620e4be188d,
0x8447365f26de73835e9dc69dfa8f7e154b41dd0917e3e3f9d4cf22bb8d84feaf22c8edd8316d65d3ba7f14476638cb04d10773a53258c2869fec1c8686c0b116696794b05505985e965a0fbb23916e927fc620e39fc55fd07d0848861fd9779fe8ad09b7fc8e47fecd46ca7fbb24f2e428ede398e05cd460f212a59c1e5e0e8c32cd20e2288c719609a20f36ce74a6450d97d21c21aa385922a083eec8f90e72ef6cf70f78f80651b283aff6e4ac434644438b24b2031cbe8b7493083fe63021c268c48cc41d6d96f970855a0faa291b915c4ebb376dd9273babad74d7803fe77649fc3ba371f26959d7af6cb1a7dd9d3d6e1eb7c7f3b66adf318876a43c43024c454434742404e73b33b22dfbb24fadc3d2b39f5edc7baf8ee148c438e21e2134a5c63b6870e2c83c774fadc30a1f64fc8d6d3eec93d2e6f35ab1074681e578aea577c33a341c4ac5f2edaf6fb,
0x1d7fad43095d03bc23a1c6dad5e143a4f26cd4c8007f9711470a28b59600911cb27c5b25b417e1645bc83eec93d6f26c4f66296b69f765af1d194a97cfbdd927c9e77f5b87fbdbd8e5b836bc75d96bbf3ee647c4914e6d3cc6bb2b9c39d299239140587e322ca78ca0489efdd92792956d20f88cc8cb86f5dd7fc76f246030eb069bbf33f13f23a85065092de4d89ecc52d665eeca7a28016b2dfbb337f5eabd720ea646d78e354f25b0e33232e482e3d3f4933f4d74e2c21718b06482474b0aa7fc66632cd64991e1a7eec97d6f5b8799a154a74f05ae03be5bf2e67e0e5f60723d9016fd9bd5765c05dd927bed68eb70fa7fbcbd2299e8f89f62133cdc70fd066867c26820a98edfa660b22362039a6f44ac7c82ebab2fbb24ff7ca83a31f125619c581230cfbb24f7cba76b5b87d121b57064a1f6583c15f6b7bed42368dcc833497d8,
0xaaaea8ade1f5ed0a38c38b1e64fd50fd64a553de628eed77c9a4e2ea83b0aaaf8702d308780bf5eec93eb70f6de4ac9cbb653dda996eccec82b9faa7ea3923a776bbd5575456f0b2f7649f344c70e8cbbf0690133e3e4d0ea9fbb3021e990d6e1f01d1989ddb0cf619e176a6a906f48e810d90f03e0b4023baadc624124e50dd98073de76433e9290c465f764bb950adc3ec31db0ceed523c7a95bbb2785149d98cfb435ac623d3139e378494e82c38cc8cb9f897f69e3dba19f7649ef00fb508da3a4866b70f8447d8784786cbd0c1eb5fbdf323eb54a847471a71871615cfd706c7133b2fbf7649f4fadc3e68b8374865ccdd2bde674a81bfd7eec93a77da0fea919131863c86bb28d847d26b87dbc25179f99d41f91f88c38c28930871426644a04410752a5284afdfa4d9a9ad51452d92c00bf13e2d341f49009115ea13a3cc36507,
0x14ed788fd0bfaf76496ab70fbd4b571e33b5e5c72a84867dd99bd6e1ee38674b4ccb1f36f23f156e32bd77c67d279a467734bece304ae2d8d99f686532f49eecba76af9a68adc3d079b78943f994b4a8dcd71d080cd2530beafbf7649f5b87a4e7ffffbfd63394f4acefd7eabd559793f8f76674969fe9e12ea4be1b0e45e49adbe4f5ab125af4bbb24b1d240962688241d5dfd292ccbdcb8c47c56badcfc8fb897c361c8bd55dd927d6e1f345c1ccf02bff4aee92cbfdd9adc3c6212fb2eb5a66c3f1add011ab2599b4885feec93e9febf9fadc3f839a2a74c0b57376964643a438dcfd4d496ba7eb552326f03438426e3b5748b9bc8aad5dd92791efbd6b5b87a5638d77f9733d3daa41f5cd1706bbe05ab9200f39c6095c58f32860f3dcbd227d0d924816bf402f5eaaf6197a5eb480482eed77,
0xebcb5a74adc3ef54b448c35a85bc9af0752aba7d7560fbb0ad6cb8a1dd9a5ff7adc3d1827e1d22e30cc9d2a173cd7a587a7f5eeccde075b87a85d206fa5dd297f3f186be9a77ca87766b70fab0748b0ba54fe6dd182df9e7086f34dd09ddc7e1df3a7c32501e4a122201b075084bcb3ca18718412610e28464a0ea54a5095a8749e3cca152826cd4d49143bb35b87a5b3e7dedbced199bffdfbb35b87fae9e6729a544dccfbb34fadc3e6ee90951a774a25a2d69febf0d2d12312a6b5ffaf3f8dd5b725e2d3f6799bb97fbb253adc3c968b5ebdd21bc97e918e9455d39adbab0ed23d79e6a7eec94eb70f4a85f94f1faeabbd3e5081f7a432c81077b749829ecdf4ba4553e9fa4f6bc6f277caa6f0bfd29e3f18229c258cea7ed6b2d91e8e8450c7513a3f71d773d24762555dba8a7bb35b87a5b19d2a2ffeff5799,
0x37649f5b87a5419fbf96c8fa0685e27a183ef490f18ff54becb9b8184cfbb253aef5b87a5a24902ced0098fa338411ee6acd599f7649eed0fbd3f7af5e5ad6e1e57f7b8f12c0812f01c7a04c455378fa8c44dd09b1b76676425dd927a486df376fd4350fd5f71dd3742671ce2b8c12b8b6364bbb24f079bd1b81bc20cc2b92571c78d872877a34e9ef25425dd2f9674f7eecd6e1e920969b7cda2d24635487b5a8b5521371fdfbb2fb508c930ce8e935b87bec42219fdea14a8c8c3f2d91f40d0ba3f44e8e8c740f29d773be3de925a20458537e0b4ee0fefaca78fd7565aee19298ec4df4bb1c6085730c1f0feca103ef48659020ef6e93053d6bcbd207dbf56febdd97de9f
]

private def stream3 : List Nat :=
  (List.flatten [stream3_0, stream3_1]).map (decodeChunk 11 256)

private def exportData3 : List (Nat × Nat × Nat) := [
(1550,0x410c000001480000,0x2),
(1418,0x1000000000000000000000000000000000000000000000006008000420490000,0x105),
(1551,0x10000000000000000000000000000000000000802c0000000504c0,0x208),
(1013,0xa00c000008090841,0x149),
(1015,0x440000000000cc2,0x0),
(978,0x9010000008010680,0x68),
(1167,0x10090680,0x38),
(1448,0x1000000000000000000000000000000000000000000000006008020400490000,0x105),
(517,0xc012c0212,0x0),
(829,0x3040100400001040,0x4),
(549,0x100e000000070680,0x8),
(472,0x180800000c000c18,0x100),
(521,0x9808020402400000,0x61),
(1338,0x9020420002001542,0x100),
(1341,0x10421002010453,0x425),
(1204,0x880800000c000d08,0x100),
(1399,0x6280421000000000,0x1),
(1455,0x6200420002400850,0x8),
(323,0x4080620002010453,0x125),
(332,0x2101280200a,0x28),
(509,0x800000000000000000000000000000000000201104102001010005,0x63f),
(563,0x2400ac0088000000000000,0x3),
(238,0x400000000409000904005,0x11f),
(245,0x901c020400001dc2,0xc00),
(607,0x2000000000429000904220,0x21f),
(673,0x24002491ac100881800000,0x15f),
(176,0xa02042103600010c,0x1020),
(204,0x2002020000000002221,0x4f),
(199,0x20000010000001c4,0x20),
(222,0x302052102600110c,0x0),
(251,0x20000010000001c4,0x20),
(193,0x1410000000001104,0x18),
(92,0x201000000184,0x18),
(341,0x48000c001c06,0x180),
(206,0x2000342a000000230000,0x7),
(208,0x4010d010d00000000000000000,0x0),
(174,0x160000004210,0x30),
(34,0x60400004210,0x28),
(107,0x21400004a50,0x20),
(196,0x220800000c010000,0x33),
(179,0x421000001220,0x5),
(110,0x10000000000000000000000000000000000000b210021004911244,0x8c70),
(211,0x12180a580000,0x104),
(223,0x500400000c40,0x38),
(229,0x10181c080000,0x4a),
(163,0x8204c000442,0x20),
(181,0x80000000000000000120a0208000000000,0x43),
(236,0xa0080000001a4184,0x240),
(213,0xa008000009080284,0x180),
(24,0x10000000000000000000000000000000000000000000000000000000008000080809090212,0x408),
(39,0x2018000009080284,0x180),
(60,0x2800000000000284,0x18),
(29,0x10000000000000000000000000000000000000000100000000000000008000081809090203,0x1009),
(11,0x100000000000000000000000000000000000009200000088010000,0x59),
(17,0x201000000184,0x18),
(219,0x18401a400200000000,0x3),
(218,0x10c1184,0x20),
(212,0x500088005c24,0x226),
(239,0xa02010102c20010c,0x900),
(224,0x800000000000000000e4282080a1094421,0x3077f),
(250,0x1000000000000010d0000,0x1f),
(257,0x800100000000003000000030,0x3),
(71,0x1000000000100000000000000000a0081210ffcb5f6f,0x1c9225991),
(231,0x50240c201006,0x240),
(260,0x100000000000000000300070000c010000,0x141),
(247,0x410000000001104,0x18),
(272,0x8000000000000000000000000000000000000140bc009c40040000,0x203f),
(166,0xa01000002b000000,0x29),
(263,0x1000000000000000000010000000000000000000000000000020240024010000,0xe1),
(273,0x40000000000000000000000000000000000000000000000000000000100004010c0000000,0x23),
(277,0x100000098429cc0050201,0xf03f),
(282,0x100000000000000000001000000000000000000000000000000000000000002000002101c0,0xd8),
(291,0x40200c209006,0x100),
(234,0x80004908000081084800,0x21f),
(252,0x80018070007000000000,0x7),
(23,0x10000000000000000000100000000000000000000000000000000000008000000000210000,0x1b),
(279,0x140000000c204290,0x100),
(280,0x810280001c4,0x20),
(292,0x800000000000000000b42a208000e31401,0x30bff),
(180,0x38420840000000000000000,0x4),
(42,0x1000000000c6000600c01,0x21f),
(167,0x800000000000000000b46a202000a31441,0x60afd),
(186,0x82080000000011c2,0xe0),
(194,0x80000000000000000000000100028020001000b30000,0x59f),
(171,0x2211140,0x38),
(9,0x200080100c1,0x9),
(14,0x8080331,0x11),
(4,0x1018101000000631,0x249),
(53,0x102804a0,0x28),
(162,0x2800000000000284,0x18),
(0,0x42000000000000000000000000000000000000000000000000000000000000000000000000000008000000,0x0),
(2,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000010000,0x2),
(6,0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000080,0x1),
(10,0x320000002028,0x18),
(37,0x168400000c104290,0x880),
(52,0x7940b0010000,0x245),
(68,0x9010100088110589,0x831),
(175,0x30100000000000ac,0x70),
(191,0x200000000000000000000000000000000000000020000000000000000034412405200410000,0x302b),
(198,0x50220000000184,0x18),
(202,0x2000000000000000000000000000000000000000cd000020c011104,0x1048),
(233,0x4050001400000000,0x1),
(235,0x200000000000000000000000000000000000000c8d000000c011104,0x1c08),
(244,0x40d012000000002c,0x18),
(285,0x81a000000000019,0x1),
(290,0x42400000002c,0x38),
(262,0x40440c400000,0x28),
(265,0x100400004404,0x6),
(296,0x601810040000044c,0xc),
(69,0x10d0004000000000,0x0),
(99,0x200000000000000000000000000000000000000000000000002000000000000000000a00002400c0101ed,0xec91),
(299,0x8601a400200002010,0xf),
(185,0xa010000000000184,0x38),
(308,0x1000000000000000000000004100020442000000000401,0x183),
(327,0x400000000000000000000000000000000000000000000000000000001c000401000000000,0x2c),
(300,0x841000000000010c,0x38),
(326,0x4214c2108000000401,0xf),
(160,0x844009008c4109c0,0x2011),
(288,0xe0003800000004ec,0x968),
(302,0x80140000000001ac,0xc0),
(313,0x200000000000000000002000000000000000000f45210000c01040d,0x3c019),
(173,0x4166d2060002820000,0x13),
(91,0xa000000000000000000000000000000000000000050140011410000,0x111),
(246,0x20000000000000000000200000000000000000002000000000000000000f41012000c0105ed,0x3c8191),
(275,0x108000002010108,0xc),
(328,0x20000000000000000000000000000000000000000000000000000000000401040140c010000,0x129),
(58,0x40c00080000000a4,0x0),
(90,0x20000000000000000e40012808c0101cd,0x11449),
(283,0x7018000089102d28,0x848),
(304,0x6008000000008048,0x6),
(329,0xc0080080000000a4,0x50),
(334,0x818000000000928,0x20),
(333,0x200000000000000000000000000000000000000c8da00000c01050d,0x1c031),
(340,0x200000000000000000000000000000000000000c45a12000c0109ad,0xe0881),
(95,0xc0181000000000ac,0x130),
(172,0x4010108000000828,0x18),
(316,0xc0181000000009ec,0x888),
(346,0x40501010000000ac,0x20),
(146,0x1c00000000012c,0x40),
(187,0x4022442000020400000,0x3),
(168,0x108000000818,0x18),
(145,0x1000000b000f000008040,0x1c3),
(109,0x6000080400000000,0x3),
(57,0x40000000000000000100000000000000000010050000000000000,0x18),
(13,0x200000000020000000002000000000200000000020000000002000000000000000000000000008c0105ed,0x3f191),
(48,0x830c81050000000000000000,0x1),
(114,0x210000000020a000000000,0x0),
(164,0x6010000000004180,0x18),
(200,0x202000008824,0x20),
(137,0x2010000000000184,0x18),
(182,0x106020000000000000603,0x8f),
(201,0x20044322a864c000604403,0x15f83f),
(217,0x200000208024a000000401,0xc3),
(228,0x1401940180000000000,0x3),
(184,0x20000002304210c0000000,0x1e3),
(59,0x10000000000000000000052b082010909,0xb51),
(81,0x2b0a2820184,0x2c0),
(21,0x349072b08e815ded,0x3650c91),
(189,0xc00012148c019387,0x9901),
(209,0x8108850000080400000,0x3),
(7,0x1100000000301100,0xc),
(35,0x80406008,0x18),
(135,0x600050000c4000ac,0x180),
(158,0x100000000000000000000121206034009,0x409),
(159,0x100000000000000000000523282014989,0x2b41),
(165,0x80024180,0x18),
(183,0x200000000000000000000000000000000000000000000000000000000000000000000440008100c530000,0x601),
(18,0x440400000c400000,0x28),
(40,0xc004000000009024,0x20),
(41,0x110000301100,0xc),
(121,0x10000000000000000161000000203692d,0x6101),
(205,0x540000000c4000ac,0x300),
(195,0x600020040c400000,0x8),
(31,0x1020000042004200,0x30),
(46,0x4100001010105000000000,0x18),
(50,0x6400200424000000,0x4),
(56,0x100001010105080400000,0x63),
(28,0x840004c0000080c00000,0x87),
(19,0x601830000c40044c,0xc),
(45,0x763030008c4105cd,0x488c9),
(47,0x240400000c400000,0x28),
(55,0x6a400008c01018d,0x521),
(3,0x200000000020000000002000000000200000000020000000002000000000000000000800000008c0105ed,0x7e991),
(12,0x80408048,0x1e),
(44,0x10c60080008600401,0x40f),
(22,0xa4002010a400058c,0x1190),
(1,0x20000000000000000000200000000000000000000000000000000000000800000008c4105ed,0xf391),
(5,0x200000000000000000000000000000000000000020000000002000000000000000000f4a402008c4105ed,0x1e47191),
(15,0x2000000000000000040c002048801c5ad,0xac1),
(8,0x200000000000000000002000000000000000000020000000002000000000000000000901000008c4105ed,0xff191),
(16,0x20000000000000000000200000000000000000002000000000000000000905002408c4105ed,0x3e1191)
]
private def exports3 : List (Nat × (Nat × Nat)) :=
  exportData3.map fun (i, bits, signs) => (i, decodeClause 343 bits signs)

private def stream4_0 : List Nat := [
0x72cef787eb278bc65450cf08bd5c0df3092668f7883dace713bb79683159fab14fcfaf848b9544b24fe4da0e5bd3b5c612772712793cd38b7964f179da44cf54a43b40e4a24a0fc4c4f1885e1b5c853f1480829f9b92678b64b605645684b3b5b3e53b5b7fef3b85c9475997c4189cf3741c542c0749c97f99cc8907c98e3e31a46253c9f1b67686303cf71d11b125c9706406739265d787dfea7fa76b674265273280a76a7619f924a243629dade558e3bc5d687a743692a7cbff9ca9d09f0142a2efff67c3af67e9fa00a382e0a469f0ddbff72e4a3af8e65f127427d8e79ba0e2a7612ff312063918189d9a54fd2743796832dc549f93c5e7c2c6650eb287a75a76a7cb7968da8c1639d132abacf86d264f842e297c41896f4f942e939bd36fccb7417912a9c777ff9c020fffdc90195214e5011ff49db45c7451f9ce4fb064d8bd25c94753e1405339f0,
0x1db1ca4a53025212b73014c22b92bb26f6f2e4a7951449e2ed0cc8cb95a1ffce88d896fa2207ea7b9451379499f30d08667f9a31d92e02e10fd6e4d87cb5265407280568a5016707d49b797265da4f17ace728d09f2f9853c9bc544f3054dcebce70b920e1fa6a4cb3f338526f6f2e4ada4f649e2eb7cad43f4778a40a28684333fcd18ec97017087eb5f314996c9ca16c148364c156a29bcb923f5290972ec684ad0b649f8f98b61c57cba33da3dd14f1594941d03cc15e0b9f3d04d4286ebdf99c287eb65225d9450cf1591ca15893f37957824f1772491e8cbf32ef304715f2374bb8c1853c594c1c3f5d7b082150fd6c922776cbb4a519e2716f2c9e2f41147d489ffbe32da4f64f24f02b55144e84ca2b427127927742d3f2879482811bd276bffde5c9a0293c5d9197295eb42037442a2a485d6928976b8c4a12362a160ca906f2e4c2c06548b1cde9194fcda249243624f2d,
0x2090ed98437964f175d4fb233110e687e49f8ea159b4655949b7979f79c3946026044fcd3cc3f8109f96f294f49e2eba9f61de44439a1d14568d9f779c89260260429ede57fe4a32a7d969b3f1f66f2e4be14a449e2e7e49e4744685110f9853d599d64e54e64a4a88d2815e09358a7b797256d25224f174ee3425b256a7cc5b056829e8cb7a714ac0a8a520a6949acf0453da9f8de9c59f829e29ede5a0c565227eac52b33c3f27cc5b4e7cda276a0092c8b3f2de5c97f058e689d64eb15228a3fe6a87e5bcb932dc9e2e3f4c14c18c10a4cc1d195143f2accff3b234a67eb4c7eb797256d1480d08ff998cde70fc9d08b7baf3f2de586c0793c5cec8e515c15b983b795f0a4f1794aacd6d137a32a4ca4dadfd121b43066f2e4c9e2e684f98b6524cb60bc096e8cf68e511c1250798a48e8450d69ab72ef33f2b92ee2bb4991654d63662936f2bee5dc4449e2e73,
0x39a2b11ca1d707eacc614ac8bda6a6f9449b736639cde5c942292851493c5d508f30eb9d196d28416c1755b23424cd122711b135d35c26f6f2e4a1121d49e2e75c77c798a28845b110039ca21d6f2e4ada14f50849e2e77d250a28798e8cb60b64685448c1944c845a333fcd18f33797247e8f324f1739c3be9285145d663a841490eb866739b110e68729959e66f2e4be14a549e2e75cb6853c77d250a84e8cb60b64684994e26bae2b5c1631d13cebb33039c419ce6bef11072853dbe5d2e7283f5bca9dcf887793f421b7feee4c5c860c74539d3f8c14d16089dca7d5f3513841f24a621dfbcb923f5278be87ff29e5be60a68a5cc60c6086885d05265d27c2948accd096d137a1c16ca326d0b60e50e8cf6896a4868c7991c050c990adda35c04d6e7d5c9710155d9719280ac898a6bbbf8028529b261040229a9e23bcb33faebe07908877a1e8efd98470a3be7990e85f0efde53fe58e,
0x86e1ee6874ce445fd12075d959856e0d996d99619b1bc019513624829163621dddf3bc2b649acb605d9ff9461552a34a5520d49529531f7a721fb0a337960ba03278b9a91db3453447ffbcaae0ae4845bcb93278b9441ce74d4e932a223df3beded450660bdc9a11ce6f2e4a1149e2e73877d250a2879893875ce8dab5b45b04825b2419a11ce6f2e48a62226f96e93c5d2d0eb958907b756656489e422de5c960493c5d089800e720b1452001fe8eb9d1a0598c96c120a3f906739bcb93278b9df1ce0a6220bb8e737972580a69a4f173b467c39c51471e26d08b797264f173be73814d190a139a4df204b705d963cad6d96c0d816c8e73797264f17f79cf1fffb3e2b6300154a677cd31ce21149428a1e61d73a34ce344efde5c993c5cef853110285379761d72b134559a559592718df28934e8338aa0d89a71aa18b6cd08b79724e7108937a4f173be9a888829e,
0x2588bf1589590df36e83288240de5c993c5d450820ad0eb96c16d16c96b5f99877f02c45da939ab330dba0ca216bd3fe560f33bf5f99a1046f2e4c9e2f1891d47385527c28c31a7fa80082c3ae5b456a87aee238ad0401449439440d49444768e3c4d9551532e56c0b75b29099f4231d01b23bed444a4d79006f2e4a911a02d93d71256c0de89b2b6988e5054cf19bb95b1ac24e4131b558df39321e409008b8bc08f3a060a7926085ac800821d6a1491a88037948b8490e81829e498216b20020875a46a22ede5c993c5cefa40a1e284e68297223ae2ec2f65b85b05b65b28fc8bea243605e4cad788bb8ed3338131a49c49089077cb72524aaee18c2ef18d6f2e4a6f49e2e584a85b31cf54c61754ad0618d16f120635a219498c26f6f2e4c9e2ea75d328c82c8007287fa3ae6325b08fe5b487c0773eb6544943867d08dff9835766cc6c92128cda5c490d93ffde5c993c5cefa40a3f,
0x4ba2473062d92d815940e15123b59789e906193308564aa9501fa60cd48e65e60c856dba0ca2123b725790a8983183357fd593a65eda28a1860cdd1cc069d793797256ca4f17a1a5b0e7cac8ed20691dbcab68a4d20cb60b64bc4b593e2055729491cf75af57fd53325e2d5e25ac336340a4749d6dd23b578aaba3bfe17ffb09712f16f292814418a19f35e0b6a4b4b511b52f16e495a1592ad49b7241e4aa19068ea88e8c47fa3585b27cc5b0ded500ad1775ca702916f2c9e2e67c41b498a6ea558cbc8135877805b2c1b532d1ac69ac6ad38b13428ed0a806b1ae005549c5b929381aeaf12558559bcb93278bcfeb22b2005199d5108b8c68de8efa2211e468900eb8e7379724a324f178005143ae2b45b45b05b25accc17e6f5acf8c0134c635b02ddf9466f2e4c9e2e45c77d1108f23448075c45dbca8eacc4805f8bf56237c564240d,
0x14b29b198c1af6f2e4b5f278baa21d745f1af5068fb14e052289035435edc95b27cc5b049e2fc890cca7035fa71871563f5f326bc5c05c9959af6979125f309b127b4e61352522de538c8be58eb198c1b00876713c7ebd9791776565e5bcb93278b9d743d1caa91dab5c0018d14caaa28410b5ef2e4c9e2eaf475cad4b69420ad091dbaa8a1462d6a8868467055647ccc7ef6400a80ac42381f746728732252928536b1fd49b925b6eb5ed123433032bd2d66f41f22e33829002d7b130f31b73383303345b27585b037ade5c94783a93c5cc68de96b0fbcc44c68f6e660670b64f98b606d4eb056456076867a5f1f43cb5eb031bd19c15fe9488deb79727bf81c9e2f000769cfb5e1f5adf68ceb5ef2c9e2ef31130a6d7fe8fea741ffd0532175b1eabfe6a8d7eb432bd03c9542401baec843432bd1002916e4c2ca6a890f52228c5ac3e7f2e8,
0x7c89d259638ef2e4c9e2ea8875cb7083058656da2603eb30c3cd44b60ac4b6521c6b569804240d38dffa3db92019c16171884dd1101fb19be1263e61c7725511af6a22408aa5629b8a9e4393dbab460539814a9a9120697d17e54ed45bcad7c9e2e1f8d4df16c96c1e80beb03ddd6a9246a45c47f94a4a2ebd5142a286bf7266e22221b3fc5d15251835fb923a94e22148b6f7aa0d512278e60ceb6403b892d80ebb923a93e4472fccfba97d2a22b175643875dc90fbcc0eb1317a865512278ce0bb9c793f0ebb7a944056f5dc9db8eaa45ba99cfe5f4a885cc548b60b646f9619b88ba91ca301d77bba9ce0375d88838037ceec075b22f85b0522de5c9aac9e2e91d8fe0c7527a5b801f2b7167b85b65b05445b29fa4d663875d474e0de560607a84aa4bbac6263e23a1f2051550b5b672235e35ede5c935e93c5d511755403d5bf7cc29c38c,
0x6c0ce11e5395c5f0d965b8a93f2a86843aeb9b376664bc123b796419fea4f177e23ac81ec32dcff39b75f4785c81f9ce6f4e5c19f358de55b487c9e2ebf843d001058ff46b02b7c44ee81c80e6325b02408fe21edc97e29e09ec80ee9ef761e7df30800d00d60d63794879539a9856f889dd01dd353a240e7cd797e8931e897dac2be84004f043dbcb924935c9e2f02865dbbef64fc64e81821828d7b79724d08d0163bc27784fc6602952aa24cda24a1c366362909206f2e4d084f24f649e2fd380edecef2c3cfbe64ca10038010f1a025078487b7256b05bbedfcb812e26113629b577f5c496c18a3ec58e090cf8f5949524ed1e70e5e584c8786d105887b79727af8ac9e2e9847791905f14d016bd85983257d79006f2e49ce2d7278b9df2472dc4bb1af48d23adb0ea63471bd4900ce0b0bc790044407de60941de2c713d4644dcb64f98769298b6094ca5,
0x3a64b57e26c57c329d01e56e4a602471e50ea931b49067fa7e2340dedf306d3797264f1724c3bc249adf309b14fb7b85c62fc4401c151c3d4a7128120313291cd66b9cb98630f9cf2c262c43bc36882c369bcb2ed000b1c7783aee4c554813912861eb20c7953283aaa01974eef98719638a820029c4a04de3cade5c949c9e2e65cbf849ddf7b54085c8014d8a70a912836b89948e4f2ab35967c87ca796131621de1b44163cadc93423402f29de5fcde558e5d4eb2651433641937937b76f5ad30363f5ad50016efc110ebbcb927389393c5da1a3f86ea75aceb1c88cfa7d21720029c52ca6b35ce5cc3186586530127a74dbd82ccfb7f7cc9722d7bcb929393c5da1a1718bf11004fa14e2965359ae7485731c88c619619e0a601e56d693d49fefb7e64b9127bcb278b9de6f60b7cc4c25af6b2d22401d52721700acde0a72a5267c93dc953050c,
0x1268ef15693de52182ce70326d07792555dd0717f4a6433b843d7e29e418b3f20d22879541c1941ca54b08922c630629a6283aa4710f24e171890048a1e524f5539691a9856f889dca746bc629bcac6cc69abac8ac879f1357bcb3d93c843c9956153a05914d59e54a502c328336825026c482624aefd2c3c496222fe31490c07ea7edabdc949a4a0f09e56e4eadfea51926920907abdc9def720b34024c7fa21edc987c5548144439126529c0ae170bbfd4c72864ef1ea538a5daa9b25924c622f86d341ea12a92c474624751ac10f0da2a72d23530adf113b94e8d7a2aa40a3f7343664c2fdec7bd9c66e543bcb92795278bef66045b0480bb89bc6bd20cff47586812d92772f0450c6bda4984935edc87e50c6cd6335ede5c930c004e64f173bc74a6f4843f8cbd17156a0cb169937b794d997812ec6bbc918fddb938c4dede5fdc9fdbfdf3669dc,
0x25197581e5b364b1c9d19d3e61af6a471af02faa196be2bd7b3edd86101fa9b18740026f1876f2b5b2c7464ef38af947e30e15e252623384261da6b871103b5fbcac611593c5d8ba32665295fcde528c52690693c5e6099799c8da99da076743ac4ded35e262159af6f2c9e2ecf8c00534ee35e92e059ae1b531845692c5c91cc0969b0133f3661d93a47307491dbcbabeac9e2f193bce2be5260c825291daa28cbc411abd8ea8c4358288d590c9f12636893de593c5d9f1800a6f89249110a746286bc0bbdee4866119ce56b3bc5a4749612473025a6c04cfcd985ed2dbf746442afd3d0af843de5c939c93c5cf116a2c2b4c5ec64dd7c565276c91db92a5109a51ce6f2e49e52502c71de28a1af6864166d0629bcb2ec3358e3bc5af79724d00d09639453c277843ddbfdf5acc2056f89abde5c9d5a4e4f17ac828ea628994433ca4a0,
0x131f61f44164042201f6de51881da18a93c5d6416496505c0701178d7b797264f17288db986554ef208bc2b91cca36d6918b482bacf44a18b18ac842788b50b4c65c6c9696399216d4a4f38588768628621030c3b5450a64f97f9af68cc337942ab7c9e2ebf48e47e30e53c4c44def482faa196bcda98c2ff62ed59de2e4c80c88c3313abde5c936493c5eaa988d5853f4c2ea28779e15c8e4cb8b1aff109933584a5ab8f3a24a2a9bdbcb924b8b1c2b286ea8b6940a2877865cb948ede5c930e93c5d1f817d50cb5ec611562ed59de4678af932230c2a2c48acc813baff36a47ed48e29a771b5526ffd5eaf600137923b797264f174a036429a7728a1de4a50e573e1ac9971635245bbfc424f064c78929b09e726b45657a2e18d98d0c48588768751e291fb44de587d865858905858b79724a0163affd19af1971de2e4d93794a3241a00145156b1c2b,
0x1241273a3f52b45b06723cebfc9f0a6c792e28635c4ca06464d89f23185ca92b25b482d293347065e85ec5f047e9121d04527e042ca6e9bd5f217247ede593c5ceb16d19d1775b267867a9a016e17017242e416de5a0c9e2f62b20678b243d8f98b29592da35e16e40cd137961ec1ecde5c9aaa9f31c9f035d1e253fa4b856544f93ce9da96d6d2240f3b79727c2b91cca32462d20afa344858c564213c44fe52c5a8bfd698c925279c2c43103b4314818789bcb92519058619278b94402d061941649c1999815a33b41d9c99d0da8eb20730cde551455ac70aca728c4f8ba99d40e3196de0905b797276f5593c5cc3127124066660568cecce4ce8759038c65b3144c2acfaf57e3c657cc4a7906a5330cdc94a030e36455a4d6dcc30c3b797264f173bc3caf0ae47328db75a415d653b8b1842788b50b4c65c6c97fc1cc989e252c73ce2da1f61881da18a40c364de5,
0x47f5394cc20a7217daa9b2066f2e4c9e2f2913285b4938a7894056959cc72e74b7155cc8909542a22a4fab1c8b27c24b8f7aa1571bc4f38970a1856f1d05865af3cedc94a030c962fcca41e50aeab1112b5f9de5c93c4fc9ea215eadbcb52f424d1e47a53b8565329c4aed5fc94d92ff3bcb278baeb335154ad8789b93f93623d4425485447885363c4413c4ad4c325fe7724a709f22a92bb53c435c231bf1e26bf94e258ce20f136b22b54088837c95afcfe7797242abf30c362a8a401970ae931106f8dccf39cfcdf1f57089256c56e30cde593c5d757e88aa01e1b14257056c89256e362dc95cca57874265865c2b9bcbfe93110dcc6f8701cf9866f2eae4f1730e30c3bca6d0619058e840f2482b29cca3804a516d13e46573a2ab98d7caa423124c60d4b13abdc97cf14a88b6b4c50d719f1d0de5c993c5ca22abb7822ebf6b3c4,
0x1328a23724360cc089f242f0493de57db18457af67e46bf2158ea5fadec58c5dab526998cd3c16fde5c958e8c9de3e78a644565d1d5ef2c9e2f554c28c9de18716d18a0ad3bbf3b92fb0abc56f4a0fca932ae571f7a61891c6c9f9daabecc3bf2bcc6b1189110531b427c7def2e4eae4f175e67d9de5360b0ca0cd713b857329294568fbd6b657a3588c428821a0db1b57aa4d2b83355a4e55776f2c4fdd9f189830aca73c0980dcd2b49744f8494bd49af331619f57b79627ee4fb3e313061594e7813027d9b994f256b663927c40d552c92dd05106f865d398f1314ee93d308adfbeb7f4cb1372757234fb71a9e250444436f115cb14162866af72502ab5142c415c2ca65450f8aa89071efe5e32c4fb15d124442774ad3bf5535c28841bef5c6788818fb77eaaf30510b30c3c833ce35c4ee80429c233ef724f595a2a2888,
0x4b559d8e5b38863ef2e4c9e2e4c096778b9d2d96d4ca4a52e6116685f5a4ee6618ac9290e218f6325a260de5c993c5d535902605924ee8886e685cb583fdd5812ff2c4d1a521861592d831e3e6f8bf0b6526db99865b6594b1add4461c42de5c5e1953d802609a9254c33794d33993c5d368ec94ac05896007808f9ad1ae6e4b13724fe534a425abfc9834a30873044c07f88851450654f6002570a6ab88850621ef2f5ec611567e468c212d8b887f92621b49825ae669e1f9dd4d8edd84b41fe8ce806d3794b6a65252a770cc16d16ca9bde5ea82c3215fcaa6ce0ce4432da9949dc65e67467621ef299d2c7654ec8cd83fd1dfe74043dc95bdf64c5f95595949a7e7724ce1d60d29e83477f9d07e77aa0b0c854ce953ca99b3d068eff3a07dee4cca4a515919c7d56fde558e3bc8c96d25ea4d8c92d6f8599c15f113ba3a8d623137b,
0x1269291f38ff1109dc4b8a9cca1e413058e8c8eca0094af00a9ef29ce2c72ea87431260d54e1f10c7b529421d9bf416162553d67c56c60054c980f22668e7153dfaf84f88f6a1729e260de5604b4ec6c04cfc7c0a9f8553de58e680af420e4f17fcaf33e216929d265777b3004618c096353649468a70857c5ccd2b442c02e82c22e912e4ca2dc1d930130043dd216d96c24016c97e97fa8186e86f90e4b9bcb93278bd66c890f2ee8d19098f1c29751f31e41e063e434402bbcb394425cde5c928c93c5c87b72502880ca4d40d566956354ca65390f8003da86ceb27d087b1114647bca9e92e10ca70f54d8aa10f9843d51488850625cdc994a87a8319c54f0dfd4172a29f454f61667054ee7c42d8fcef2e48571ebf3392e3167e5e24c4900a993014631cd27fcae4001f02ad6f9708d297018fbcb93278bcc16a67f514342676dccc328416d2dece4c7674,
0x1bcb93278b952259de29f3e572b9c6983ae619e2e7553bbca305a2efd81fd311a635a553d2ce16885e5d28698a2d1a954a75637fe4e9429f32c2674a0d2902d1bcb93278b95225a9f1de2e71ad72697cae619e5dfb924354eef3f94ca921e4b82d17ac1168e3f8d6173a253a96e24087bba92e6ca9d16b52f1204b9b0b8c54da241432810d1a7d3024b9a2d04b86b46b9b9168dc90cd8d290d66f86fd0d92e6fa6076ea6f450c9d6168de5c993c5e2224923585e1c94e92a8b5a4bbbbdd6c6c884dc50cc84bcc4b8bd0bd8be08fc388b690f2ed8f15b1801c298f95b93f1df9875722da94a99417c20e5763429847b05b2dcad81c41594b6619004869a349414abbc848989e50980ff0fe91b1682cd1baefd1d418c7d6260d37c7661864444321c41c4d50625c94826025cd5083c8dc884cc898365d8c363659e424a084973797257aa5aa4f17dbdea4a019262,
0x12683f5b0db8da1d0536675c7bbf724a67f9284be0fcb91318cb0785633060c3322a2a0425ae3d145dfbcb9243bbe5ab6e4a05108349a26216855c0df3bbf34ab4ec6410684f990544c0533fd0d26a7a61753a2d60fe5e2008bf8f805f08d38a45c2934536c34421a21b10810f49b89824914e8b60b5beb004ff9e4484f98911e19e407987a1b521e05f10d10d884098361718a641376bc029b3ff0ba9d1306f2fee4f179763b267c67e208de593c5cef12febc55ce3525cc168de5c993c5eef9241684b3bc5ce96e52a5d8b697308b354faced1512da4485dfbca518a286702d0410668660eb1896766723c6674168de516893c5e5d8ff8006b43e06b26ac6ae168de593c5ccc19d8d6f98a106d45b4b7d8d9c8e219d25bacc5a34a67f1d6ef27a5c9464940b416712e3d73e62635170b87e5ad77e99842b31652254177508a2898048c97379607f4ac72632eb0794a330168,
0x3462b143b0dd0355f7eb7adfbcac78e6a7d7b14c7700f0dc011ca30247830140d2ac0057d108c7de593c5d8f0355f7eb7cd510c961822099f15b1802d39a656e9a267e8ab3eed50b8ae5c55343687823fabb68ca2a6c18fb06ccf8ad8b7d0f843d7da7fc67c56c5be60087c9a28825bf797264f177ea3befaf161b0af98022118fbcaf84a18e614af74fc7700f0db9e1ca2b81ff814aab715f2b645634543bcafd4ab3fcf31cf2d367e67c85a86050ef2e4c9e2ed0cc8cc0cb94af4779c542930fcfde618fb7fee4fcc74f029b1cf3053041db4ee5672346199b734c429d4b569c6260d0b3fa5224f797f2c721ad74559f91aebd2cc213094e8a31ff5aeef5bca67f6ec0fd31a868cb6933263ee4c9228a29d18a3c116c2551a124a2a13e62dfb75ac4982625aa81fd6009f39ca1ca9e1b355bf4ce96fa6d6c16fdc9bbe491450c50d08d29f320f033962b2,
0x85d204fd44444529453fb93a3cdc4c5ea195ed96940a790b88865ee4d36cb86e9f5283f40ac4543913102b2f7245353a941fa56be98723d82ce973d560e2156a9bdc97224cc859fd29053bcb930d8a149e2eec4a507e95ac0f0e47b059d22765585e693655a5e81c45ec5f25f0a7f727bb01e8c9c8a169489407f5ef4a7978883deeedf701cbe3e3bcb93278bcda10da3038bc55f7eb7ab043f38a2af2df1da40048242c2da73e6b5b25b086255855a338fac3341e4fe1aa1a2971246f03a0f8c3868e0e1502f50cb5551087b1cd23443de5c949c9e2f368a163b4607178abefd6f5ae87e7145be3b48009048585c25b4e7c92f5cb64a6cb61f586494e5ac5aa8e28620f92761695b21d96fde5c993c5cef9c521699f18f15b1ab18021d1a3b1cd4f8a57b8ec63ef2c9e2fef39e3d42fb8c70fadeff91cd4faf6298ee01d83a008ec95b206952be,
0x1f2335de5988fdf6f93c5d478eda3596190910a8810efdb49ae5a8dfaefde5c98aa86c50a4f171497f1a93452e62be68f36d10ba0b011317ad66ba4b0819566a6c14cf0b302dbd353b45648705622704a657ca6295f2165a9bde5c954458e81f6f2d83dabc9da0f24d9fd16190917508c871916a9bd35cb51be0a7797264f1722da297315f1a21741602b35d2584566a7f37a3898bd432bddde77a502a21310a69b88a9dea755c3883f496af4c3942e9487b7082fe3fce913b2a149b295092351dca9fd0533c2cef2f0888ad4fd0efde5c98aa86c5096394a0fd0bfa07fde1c8f60b3a44ed07926cb0c848ba838c80c8b446577ee4ddfdd80e2d14fa5012d2a20578f3bc4513f1c41ee6d8be1290ff4fee499e173f5110614a51b79dfba74c9bf446ac995ab116a0b46e4ec8a15df4fa5012d2a271e1788cfd26da221290ff77eb7e99d39c41c04dc5dfb9267,
0x6f2e4af6cb93c5ced23f88861c56e988a3b25ef7954f0f7a7eab8cb65ef76bd8b42f7b92a65dd9170e2116694368389be12321c45ac71871367f5927c2ba0ac5c4481951196e4fd48c89609812227e2bac93e1174441853736df0e445db9253940912131c56c574909b38b26e68a6260de5c90533c2e7e9638ae8c28c3b79d712c6f2e4c9e2e69490d3f23230c481d756719c4f99e7e88cb4ae8d1a2c82bd55fcc412c1e71196f2dde6a59bd1aa1266519545e38c00ca9798ceccc609230b9e937d7a17aaefdc935222deba5aa458df23f888726859fe810a916bde568a1c693c5da20cf0bace7ea220bb0c296e16c36f5b65b24d471b724a009695138f3b8549f8f65a85f1e93fa8f4720e36f28da49e2e6a445bd74b548b1be47f110e4c7f5d63907137945a1a2a4f17566688acc6d3794ef38852a5405ea10e6a7b3c857af42f31dfab2de98d6,
0xdf29e74d118508829152359141509e3adf7bb01cbe11bde55706b07584ac9e2eadcd5db2700284bd4bfdbcb51761441a92f320da295f17a0e61a2160217acd610f914694b1ad1a876c4095bef2e4a3bee5dcdf278bc493023db2b72e03012b92e230e4e0aecb8c50df5f0ba4d494694f3e2d159bd1aafe99fb443071305153085b0e1419b6cb5056d6756262adc529e50580ff0fe8b31e046d19052b724758753231904667d641e160160de5c993c5de82356e63b2590e9ac937e2ca2e42012001211436f2b5d2bf715ae15f08c89c3724ae8aaa240ce5384c1bcbf9ac71cf1d94444dc0ac8cb61b01ce7bf322ede5c993c5ee6768765f990c9fdbeb34e83095d15c5666226e1bf14588115f161160071b797264f1735268acde8d5f1a21602b35845665efc238c765f99da6dea3d11a74544810caa35a0fb32bdef2ac32c72122151021026e4d194510ae16a3c539511c6,
0x1b78d4a7b59f1802698e60e0106bfdb9441386e48ea37346bb728841a4d19dd415f038e76f2e4c9e2e5445f55ab7a0a11813ae0e14d23be0e72142270c30e168e15b6f8089c385a5dc608672cf797248ca4f1720e85fd3fbfe63a8601b20a7b93e2a257bac1ff269395e6524a7d7ed74a0c6f8d70bd126cef8bd8850be030c8fc88441dbcb93278bdcdb9a3520edb94420d26814ce5dc5e0df84fede73c5fcc14af8316085809f6acd6108108cb7267f592ee1d433b7346bb728849a419076f2e4c44436b1c2b85cdc1512ea765120a52921d6d872fdc7536b327cf58f1ef2e4c3d1df72ee6f93c5d5b16f98032e53d959088860456e5c05926025725c461d5d9718a19d2392b293e53c33c1a3b22ca2e42bc4c220121312110722c0b06e4cbb3d6025440f78fbbb7c58f428c8d865b2f79726b793c5ced0ec9e809c09fdbe356e6232acced95f1601610811d90b5,
0x16a9a215115889b0585cfdd19ca26e14e8ada4e177f2cdd9e49f3a0aa751b272c3fa6de1e89d77254a14694f3eb3f2ce2288cedbdffa33303a0564908922b11733ec6fa307dedeb13019228d0a9bb0de44c740fbd1deafbde5a089218d49e2f62babfe5748a45045510083832044dbcbd7c559f308226f7cb93c3f5e29f81167ed3379c0e1515a0ce336bf85e5ac53a5645aa7fd5889b2a651e9f9fe4c9e7bcb93278b9de40d57dfc2a40016746706b3f2e48567ae3a0870cde8cceaf5898d28654e89882a5c9bcb03efd7eb59278ba9d2d53fe554ba9ee4c9d18fe5c9b03efc14ce55459dbcb92b69278b9cf30530446606abefe002150fe14f146b479b7fe7ff5898bd432685b983ad919d2d82d62d538c4e042c989f39bda0a90008986da63226de5c9dbc9e2e544baa94352ba93e7aa95822c7f483c73a346a306ea2c4deec0729e5cbe0b0b54e925a17,
0x20fa370ad975161a0a86c90b08d3e345ab2ef2c1f49e2ee34859f18d96f2e6e4f175ca57a53a5cc57c7fd741601479749612c26ecf9d07cdecc20f0cb0cba88583d1f1a2d4ebbcb92b5d278bbef2eac0cf8c78b7cc00539d6698efa06454fbde5ebd9f8ac9e2e6103653ab202e107ec7cb80455193bc57ef7d5f0e7a75dc98bcefd570a8668694555fedd06510455bcb3abce773dfad5820e7982a75de5e2fd7c3278bc67bf3385fad629d2d53940d96f2e4c9e2ef3f7d5739e60a6088cc0fbf559da2af1ef1fc28829e5fdca1ffd1e6e7fef55833deaab5cf33a9d7795638ef0eca06f3de5c97dc9e2edd876877d037def2bee413af8ab3f3b8610afdc50fd5f0e7bdf2e47def2e4f3f278bab53ccefa00207dfaad5a2151f73a96746706aa893f2289b8bff4674044c249460fbde5c9faf15a18ce08b51a5fede1796b25a9a2b37a7288250564,
0x34f79e731c2d9a2d474195c2e1f96b0b56f2e4b0568e4f175ca57abd48a098a2618217315f0d0a77acd741601e717496105b17718b7df3a0fa0aa1498410017516190b05abe345a16ade52103a08d4daf6f2d85087ce82a8526104008246d416c1661b67f643217c18618247416cd80028c559ae5a8cc0a9b7972484337a393c5ef522826289860a3420aeeec10a7476cff99d3e74154292000b50b312136c3fb1fd4242a00ef52ee38865f18be21b1086c001462ace68e820f2d4660421a5ac611b5cebbcb278b9de13ffbedf1957e57c39e726f7c56da52c031aaef2f17ebe193c5d7295e88b68a57c5cc6885805d08cac22e940014640eb33388545b496adbafe17b4eb644a0511655b0759ef19eab19d3f83c9b82628529d6175de0f8b8175161abb81e84e6d8b2eee77b53a2feaee07a5e1b605f10d90d084275de5e7ecb278bae52bd28d2e62be4eaba0b00315dd749610f90dd9ff,
0x33654da785e5440533c2c9b9fcdc49c169797e5ef2e4ae750642248b996245fd4b3a339510359f9730de44d460249b92cf99798a31adbafcd28a210631de5b2c9e2ecf8b7c53cb8c6abc5f0fd63245b44345597794a3206454abb4c5a85f19f86231d3de79faf2c1ef8c4c2063bcbc5faadf115116670b81a3cdaff4eb84c19451281ef6e45f3df9604ca188be6f2e4c9e2e2f90b8c535950ab20affc161313e70c14ccd2c3bad1e90c31ff20111a0be68d31a6824dc830dbcb278bd670550a4c20bbc2611e1e83902100d9377b5b6c4280c16f2c9e2fbda9d5641466ff931566a84f9de5d85e1a0aa1498425e0f407a07789105f07f1b610da081bc85f379573a824fcb7278bae658917f58025d5709ff5c03543345f8b56f2e4d96aaab2ce80028c8191506b19c54d3f16c16a5cea093f2dc85732c4f9a8c27533c7fd7e574a5cf550783ccf2d65,
0x3eec7cb34df7b9326081288ae172949ecf79092e5c451d3549da33c33c2d6c9ca16c3cbd7df96fbdc91b21860aafdf66ec670660bb8deac86045b0ac54b9593ac19e17480668904a519b9fc9c52fb923044fc4f491b7fb93401b2dd1e6c60860b724d318627a27e48c17b9340186dc90aafcdb94b9bb8cfd554434f737a31820aafdbb8db861b725258a20941ff0ca4c24d42c60b65a9eb88f98293a5147dc230ae167f98c25c2e817cd11c55f9f302124d96a7ae33023f7972573a824794649e2ed0cc0caf4715ccb14f653856ab999e42f6ead1320b64cf8b60f5d2f49e86a8bb88e054ddbcbde5c95b451428a04570b9484f65442b27b91e450b61b75b293a65e20a64948164f5693a0ffc472039f7bcb93278bbeeca77c51903559da1150c4a9a0024139f1243a060ad1b04797f52ce5440d48a27f65de5c987c0e4f1785450451a3b4
]

private def stream4_1 : List Nat := [
0x45d821a22b35df2e532b228e5142b033d20294e71ee86082abf40a0746c82abf98240aefbcb92b69278b9bb2ee3796c40fb59db204ce0cc16c96c1d60ac8cd0cf9b78c3a484adca0776bdbfaf2d2ebf725470e83a31596c9f2b22f6338e7726438988c836327c27a27e9fee6528d0b13b924a463039c499e1aa6ee319f8ac352f633e2779724918ce5453b5120b6831d9461c8845658c39dc9dba9c144485065e09346790ef2b0534549e2ec10d11197cef2be64f1796a0a8b74928b054558223349dc97cbd75fe4a0510680197cee4bd713f13e13d02e7e685294f9de5c90a8b74993c5ca3d7b3f155ee39a3088c9cf2f652fefbe57998b0ce5b0544bd0bf9038acc8135aff0599652765caff2542689fd2fa6dcddc51de5c993c5cefa05a560eba4f96d15a95a1f797299474981580c54afbde517c124a5ce828251,
0xf583a93f6621c9eb48bdb4b53331944b641d9b89999b19a0cecd44f11a82c33996bc9485bc4ef2e4d864f175cea0c565b27c5f1732c64fa1ca439588cef292a38a7d890af54dd8cb98aa8118a0cf18997e1ce8cf3b4564940b6907911949de595893c5e508ef27f59e88ea4854722384617cde5c917c93c5e561f3558c9a5e3e8ba5eb0751470f5a7eb482b39e5a8ccd86118b1969935a526500b182326b0ee4da6ff32c4d6058c16c9f0ea655f3553a0a48be6c0b2072b95d18b433233032bd1c4e3b65b2e91eaf431d6866466065caeddceca47ec565b27cbd977dca9cf1d04b511ef5d2612742b84698e9503fc9965779726831527e5b5de4f1723ec642678a0d11a9719e768ac96d0f716da41b2affadd41e4fccd2338d51e5ac6151ea1e61a05bc08cdd9080b51721a22224482181fe468caeafe4321d93095015aefbcb92c14d1527,
0x2a2dbcfa446158b8eaea69407f7def2d5712acd278b8e65616e15916d9589f64e058555de5c9a48e502f5c2b85bee4d0bf0be9511e83bbc0d3ed74384d70fbde5c9cabede8102c8c8de06b20a59c9a53ea88385634140ea6a6f9b75fa0ca2073bcb92f408de04b39fc9a53ea50d74afcd70af8384677502f0142a2ead53d02b3932a40e8a65a948b2bb9311153c2d3db13b931ab736dca214e107dda941672693fa4ef2e49a5eb3a33f6621599544433316723dd96efbde5c9aaab665ca658511039d590578ca8a5f0a797edcc700f40adcae155daa8ea42ef1ceb5387e41d55daa91946bddedd4e2abb931111fc37538ae16a7061126931cf585443acde9392c4292aaee4d95f749cb94f1327c51c5605643a8215299faf5deab02cf74813a0b2ee48854af9aa8e4e69ed9de0d2aabbcb2b1278bbe6aa69e8bc6e9,
0x5841b819c20440a17283e2d48906c1190bbd4aed4bb14201e24a9b2ef724530bfef3ad0207e5486007f2ef7964f1721ad71ab452be64f4ed10b004c4b093bf1cef14ef2e4c4454f0dc7f278b8ae173ab9342f153d96a0ef49a7d753b20d6338ff71d28e23d53911162523fa0da41e4eb39d0efa95dad3f4fef2e48ef291408ba94e1522952bb53facb2d76189c7c87ca68a7f232acdc5f0de16afe8d103751191d11f0df2243a910b0a45f9111d51140b24242a85d8ee10e2390efafa08203c85de9163b72351648487911c904087053bcb928193c5f1329140895daaeaa80548b59fdbfb0ce245765aa45ac3b894aed69f40ee4b7c14e62778bf504d3f49de52edf79be3eda5b2ad8b7cc019729d4ec08294c04abefcf79f7bcb93278b8b0554eba4f8751f71ab736dca214e107dda4d11942f2e39d55dc9888a9e1b05c570b53893c,
0x6e48ae16a88cb2281ceddeb9592355622fadd43fad746618cbda9e1b8fdc9a2ca2acbd3dab635665ca65851119565aafbf819ef1ef796b7e2fd7c26922d4694f0ca9a2a179f855a20e5196adcae0cbd8001dd03955ed4f27f4fd24bb9bd468c238c5748d9ecf7be11497737af73f662acc5545b5de574615ef795ae95f9ae15f0e7a6fd7a01d43d977adcd1aede2617b14201d0e94ea9b30af7b92388bdd8cc2a84575510529c5ef7952bb593c5cd49a295f1a21601610533f662acc555de3a84f8dcc29de52ee4f178d4520a67ebced8811bf240a2a8c2853bca3a90bfef278b9ed1b892a6f479b5d48a0ef9c42ef452dcc28403a1d53629dc915c2cbb40d269f0d4f67f7a08d76f2d445094881de5c994893c5cbbc494e1eea3397a07e82b66e68d49fdbf668f9b796a39e2282622764a460a57c7ce6fa8c66085807f42ea,
0x44456eabefe07f1a4ef2f17ebe193c5eb322da21a2997a7f88865aafbf3da3fef2b2e4f179fd662a94f0750eb3c2218d66f296cd634136197bcb934965c9e2ea1c7b4f5d01acd73a5b27d730eb08b30cfaf765d92c37314e4fa32f7972597e194c9e2e5d94e4de0a67acd77a4ed2597a2b85b2cfeabefcf68ffbcb934993c5ca72521a9ed2871fe02f5c949599142e76dd7323522cbbfa9ff796a3e193c5cbb9bdfa2b327e53bca95dac9e2f59ae74b6b98b5d27796a786e4f173ac9d61765aae070a854d25919c7f9f40aafca3a9f5597b92cba7e338359f43f8557f17094851eab2f79726392a3278b9fca72c329dad666a4b9cb98cbde556693c5d6e16d8f6cb299614441381ef797264f1780065c4465472ac8ac48d9667693fa7d2bb5948352a4e9c8a0e0346cbdc9398544a6cceea149,
0x8735c5cde74be3a39e8a9e28d4c475073b93f1eee9f1ced7b7d0215262e6eaf1cec2e3a860131a7f727e3b5ede5a94098b2a4f8ef2e4d4f0dc7f278bd87a31522da2872d10813b62e65448b274e65bf5405ef7252a1ae266315dc9e89876a1a95d4c7a3bcbf1f0c9e2e5cc5f599c5aeb1c961de5c940c9e2e39f8b5d255ae0a70e6ae2c2d13b0a7c77247727e810a90a726e77b588e352722f8ef2c9e2e76c734c28c2c3bef2b053454a64f176086883a43b658a58c1cefa6172d640eca4ea0e9123dbfee71195d4cf1f364b529de593c5dad9aa9aa1e69b21881920b201b5cea0b122ce2e658b112cd23d1ff7972639a4f176866065ca57ad0a4cf675ccb3fab635665ca65851115baafbf81fc4f7bcb9337537cd78b1d37849eddcecef30436866466065ca57ab2c8d555f67b3ae659fd5b1ab32e532c2,
0x2c6e1dc9a40cde04fe14a0c3fba8d38779727c31c9278b94b6cced976b6f70aec1d71da1ab60703bcb278bcfd1762dc2fa2d862d6d97d96c97e8df17fb6ebfbbc940e297729e2793308377ef2b452be52049e2f3f46f89ab442c06dffbac253740ca78df977ef2d4f0dc7f278b9764fd2dc2d862f32b6cb654d96616e656e74294459aa18452b60295e295556fb17c4fd3ba4695c295bcbe18e458e29689f674dee48e55703c486b311cee48aca70b1caae07890d662bdef2e4af7278b8e56e2280508075b63b989811524e54e97edcd2fc6f9fb97d2d92d80e772472a89f190f462a458e779727c3278b8a7bb2cced0ee63814a94b1521a96ce2422e0d312781721de593c5cbe8b9958b16ac91c8714bad1e29d94e9e1123537ead5590be958be3a39f8f462a458e779727c3f193c5fbba7ce79b9a3527e8c1752a4,
0x9fd64ef86c50a24ba734cdcc3a939de5bbcbe1d4163aa733a9e351784b252db7885753bf79557dfc0e66b1c7bcc3c7f03ef2e4ce64f1767c86c50a24981269970180a075c406d718cf372862a434ce779726ef7502f8f7aac19ea72a434ce4efa8a9e4c4a514a7bcf40ab91aaad4e77964f175425d70ca78d4e7b6fc7d39311dfbca3993c5e7f595b88aa5b6bbdc257ade239d41fea409c896c16ca34a2f8df0d4a3f30ed4b257039dc970aae061ab87795c3278b8b0784b252d1f88575542dbe040bf0df1589591c3b921aed52a458b06f2f85638a5843b389cb3bcb92c14d15278bb043443854f3c252c21d9aeaa8476c99dbd511c3b8b9bba85dfbcb9353c7f278b97c1db2dc2d862dd2b6cb6452d17db328027c0d7aaa554270e8e4ae0b5bb87bf81b96df039d14abbe280508073b3028922dc25dc2a2d475816ce,
0xc6c82bdee4b001521a7e33129449e77d7b67e699510d19bf4a9aa7c747509b94da6fda9aa1a366d9fde5c9d9d362193c5d9f1801769755d8dbe699510d11df6ff6a9534c77f7263fa9cb2bdaa217337f99a305ef7261726e67cfe938a6d3fdafd4a90d19c8b369494600b27ce697bde53d64f173c449c5423ac5b8adadb17c2d87ad6ca9b8ff6f4d45299f8e8e67f5915c555dee12b9364624814082660e7472abefe06332b898e24ae9be0aff529a1cef2fc64f171cadc15c16173f4b6d5bba82575afee294b60b646f89aedce322608239d01e1b1428ac4939729d2752ff6a6f9cff1de5c91cc9e2f152a49568ba34a9d2f731296c4ed52aa55365d617ad5510b9be347a8b0a473aa792b49a521f8af7a778b9b9754577263fa9ec3d18aa48116a6c7731409524ab45d2a21a5279bf1ceaf63967c5be600cb96140f39,
0x67eb0ee4c720e4750a594bf12a433ba825797b0ef2ce64fa49e2e4fc5d1d91617c7727d65f312b41cef2e48e4174b278b9d64feb22b92cbbca594a210d74bbca03c372dc9e2f4fd67378e7794164f173acd2f7f0390626098e9779414cf0b58eadd77acc1779724731c8549a5b8ce64fa2e745c2e60b01a94c76a575a5dc93bc5cde2a5692051fd8473bcaacd391cb3e2df30014fe33facb3ebd80f0d8a12624490ea4d34e757bbbd7bde555f7f0319c0e938b84bf5c033467f797264f173bd6e16c16d96c97b49030a4e45c2fe3a8df8cfd54a45ef7c2592968fc426f8988a85b75f8ea44f1281057bde5f880f0d8a140f1589272e60453a6026e618ff3f0fc7796ef9568ba53af8aae073cc67eb4fe3bcbf193c5cae0b3f4b70959763e22db56ab60b64bdedd4b8df0df895a031ff1cb26a9f1d8984cc,
0x751b915cdc99401134a15ad3bc5cde04855363804452b726233a4d3996268cba5bde557e58058eacd6097bd2840ac5c2fe43210baa61911f7681b0ee4ce4a10a099e158b85fe5e549e81f922332e119cef2b0534549e2ec10d1159e977964f17bbe54a73eb2f846e440eca73a3a852d160a795397c65d320a084638273bcb93278bb433233032e52bd6867275ccbd2af6b7c533acb0ddf3fac8ea4b6abefe0b02abf28f55209280ce67de5c993c5cef296590cba9442b24a6c99095a6219e3fa9d283aa414c9ea9384a44a00bdb9cd5049fb13b29545c2a7f775c018a5941da3343241701721c0710a945e15a9090e3850e25bdc941e41419e90e91e0ae10e21821923c0aa3876661d71f8a7f7965b93c5eb357e4aabe1172f7bcb278bb5b30933e5de7596155f7f0316a1c9ed5663a91fd4eafc5f0af99739a8ba616928614b4d87,
0x2d39fcb7b7f5ea80579dc98a5bde593c5ce925b6166f861467c61d9fa5bd53c3d63f96c5737f34087e1fee4c46bfdb9271424c67e2b9b793e7483b9cf064cb01b8e65291370ae19dc99401115a14aa8c721934fc2a509b5ef2e4c9e2e75cdfc2a87592a53955f7eff8e4568f687523f88ce9106bf61634234a82c614dca4f717eb59a9b6d7918ec0c870f39d7d4796daf7964f179cf878bf51c8ad5664595f0ea6d739de5c95ce93c5d46a235cc5908ff4f9385e8285ca5923a434a25021b0b41dad1849851291ac9878ca6aec8df39650761ab06f8b590c190b6d1b36bdc99c8a50b57acbc72f40a6116111a6c69f6b4a43a483ce7724750a5a238b0d39a51a11ad291288afb9ebce905ab45aa63619cce7797264f176121d42963ac108ad446bfdb9424fc5736f27c779cc39e80952664ae9b82d5bcb93460a80b1c54876457eefaf38c,
0x2b72b614e396570cef2e4e5494a778b9bddecf88e2d47a4cdacb48c446f90158fa1be1bc75e75a1375222c1ac46240422099ef28a549e2f3361e233bbbd9e2d1935f994f2a430941f39dc08b06b0ffb27a811d4a9e62a782b9bcb93278bc46a3593d3afe3fa9c940ea0ed9873d4329952523e73b81161ff2010d74cf79433dfaae0781ccc66b841fc575842abf2899a2974a04dc33b058798b81315be2bab0ef28664f175d62b89ffdf6f58c58a3a439a4ce6f8e6e4c55998ac6b93b0ed52a7e852116019dc932634a6282cb131793158779432778b9bc56ef67c470372051fd8736e45a3f49d4446c2c835fb0a4861281eaf9d2da554aeb4fe8b2c358f9080837c378f98f03a9231067796829f496398722c75dfd2033a95b9363302140e96f7265483fdae230ce4f4ebf96fd65f312764a44a083884e90a423520219de52968b039c15c,
0x366595902d576a3f6945926b05d83988d5a61ab8d31a69ab2041bf1651a710210107c852b7254a08bccf1cdb8de36e295bcb93278b9da776295e1e2fd5d26922c5a23694a0d2a3f8b4d1c4e76d144751933d4c9ef28a549e2ef40b70b618bf5adb2d91de222b49a9663f14ad8a237edb9dfa2945a9de2e6f77b3da8a238bdc8ab72ba309a928f66c52b794b593c5d93947a235b830aff6eb6c718b64b605f45f332ba3a431a6523446502d779724464f1715a9403b45447dcbcb252cbb51fecd761b98d10c31207c91b50134c2d7794528ef17378addecf88e6a28fdc88bdbe0aeab7309a919566f461588ce9094237185a5b61414ade593c5d93b6b5b888d6db6ebf38c5b25b02fa2f9994b1d208594a3f65051a3095d1a218d0a56ee60e94533de5c90cc9e2fe1e2fd5d26915c22d4694da3fa9e273b63d451899c0f0319f7e2d0ae85806948453f,
0x117d1d4f5ac5575952d1ef2c9e2e5aab22b117c17d16a4061795f2bb6cee2acf8fe238bc1c8b326a45b9a354e3a861677861437889c2aaa07aaa92aa3ff21e22021f0a968f797264f172909522d575998be5b66aca51b3b6f7963fccc9e2e5989c8b58c61458a6183a861ad1edcdc0ce20186f18710985f3795de24f173566c0614d9b5f30c116750c35a7d199c1c0664db20186f187109adbd37e38cdb96bb9222a885e57f5fbbad6648bc1803d7df5ceeef67c234471a966fd7de5c993c5e54a500eb9755b8f5d6d9353985b27165b0f5f79727d7ccc9e2e5989c8b34a58ce3b422c51b81ba34133f6dd2367c26af5f54d852947a2395252afcef17378addecf27c8086a206e3fa9dc88ca8bd659b41f215020f9db052b72445510ae5e2947777b3e11a238d4b36295bcb278bca04a914b2ea29553f76730295bcb1cc295278bf6ecf280759e1,
0x17217016e45c0cef2e4b43684354a02b41caa02c74de3cf569f5909f42f618c1885922a459417018a17216e45c3def2e4c9e2e7f3db493092c42eb19e72acc196fe01e1b1423b481e2b125b54aca914818d4a04554c67e605a3f0ba54a09e6acef05733ec1f678135625ddea8a8afa3dc952822dbfd3a511be1ae0fadcd1aa8d6df0299453e4f4339355f7f073fe07198ad7765aab22b116a17d6565e5788d7e93868d3f31a72dbe033aabefe067737bbc9b67c1f72695dae8fc2e93491691faf07952529de2e6f15bbd9ed451d0e2caf8fea780c7605962dc7c817043c44043e152c9ef2c9e2e6ad13b4b34a7afbcb93278ba9b446a3ca34bfdbe9e5494b1fd4e99913c750a88778b9bb3ced8f520f0185a9230ebcb2d1f4f90ee0eb437c3784583588c480844107dc911e3aa22941942801971795f330732a5b44f24691ef28a57af27,
0x5547fe659854dbd30b9e11d32f46dd7b0d697c15211f95290b9531f7997bcb278b98b27c32e2cd2a411e32d2cf2a520804ea98b44fbc2e485ccbde5c9d2b2e4f173ac3ae3de2eef6795a0aea25387bde53dc9e2e91eeff99d926213e01ace027bdc9eecb5d1c06e25482b4c8a32fdfd3b78c45403c60ceee2175cc812807e20ab77de593c5eb327f47a3dc91cd66a254891ee4aa068e810a90565ec1975de587bb47b924f86a940568f34f97b064a93e3a3de5c9b1b5d406e2d70549593dfe67a07c0989993def2e4c9e2eb30ae88447b109e346a2ce7a5668e6a666208332a521ef7254f0f61aa5047ffbab61cd2b720ccd0f7bcb93278bd664f9d91ec43408548a9ccc42bacaeea80ab0bcc191379675c8b07b9008c487e1972c6a9064ccb4a94cccaa078ca9922aa4ab8bd0fbcaa8ab4bd8ffcbe085c8fd63de518818c18a58e590592594,
0x5390bd0216f664f7bcbddd6d638ec8a7d2d7e253facbe1e452a108e23e3b93a72804a472214adc96ffe294151f8eccd5036ffdce90a7dc96fe774a432635fc76381324beb43303684927b6b9ef7c3f5490aef7972673278bb512a21da2dc2d8776b6cb645aa6483d53fd8932b6225364c430d7663862c0b6ba39a6b89ce9b01ad6dcffde59cc9e2efd1fbede4fa6244f9958c58a3a439a372e3ce77977715d6673fbede4fa56988990ab019cce8e102a3713d055c80aad0eedf9cef2e49163ae80448571de5c993c5cbd8ec95016e033dda36b6cebad82d916ba365886a2d74afd016b857c3c88d4f49cd30b02d85129282ad243445864c81c3c539dc94904a030f5527347b931745487aeefbcb93278baa73310ad6e11b2f65b65b05e60cad93fa3aed948054143f02ccd80b189411c0948d7cb1421a8da45b32666655091552,
0x34a99566544564152152de5c9f8ab32b20a92a2104ff3165967c87ca16e1707f4164156ccd1e7142adb0144d82e4878ea42c9bcaa805ec0b17234c74a7524446c06be16639244223a23e4701a6192164476460156156d20a216150456166de5f4c2f14dfbc9e2e7fa656f67905eca91b75e654a5e854c5ec7de5f077e47e1cc74a438152de5c993c5cebab395af4c2ed10bbc7e78c994f60724d18bcc19dba7d30b3472f409bcb2a430a2f60fa0cb0cf2a52f82022a623f3480cd3ef0b82312180bd7c74f6539ef639893a19cef2e49ee4f178e69206129ce2e6f77c559f1891d4d8d11d2451f86a970ff19b3a8616dcb0a44e7a886430c79f3a5b3def2edf278bce4b55665645622fa2f8f8bcaea29508539de5c94cc7071e4f175444a45d62e36f84295adb997326e9b7ef2e4c9e2e75c7584bfc673b927b57ad0925849622738b9bddf156797d4624750ac354ca,
0x2a2ffee4ede4d894875065eaef2e4c9e2e0f2ad6e1ace015d13e44839114e1790ad8e92b2f62ec638fcff76326347386ff4ce6d87d519661879962e739aed849ae0b6fcf7b54ac0d4d8afb17378ab5147546254f0ba651ef4f6d0cc0d036fdbfde5c993c5cf6ab0d52816f9e59f3ae3ac1cbff05815eaafca24ddfba7c1ef7940786c50a2a93122495b3f356e57005ef2e49ee4f17daa55a114d9243e3ddd4f5b8aaea924a5dde2e2b22b95ae9aa017b2a21d71660b6fd79832634698fe9ba91d11c2f52f41e42ce2cb2cd3e418b0b20b73a53a92211050a823c2300ca37fbf1c5cdcbea3aa312174caf8ef2a4939145c34113e33e14d9f8be17d158bd62a45aaa12fc297775f6d2fc7e3bcb922a4789278bafa1d67eebeca88bf099209fec48c4462cb2ce5cf902e02c82ad99a3ce2854b45c86f89b059350f080881912913074855b797254b512a4156,
0x1a2b371fb441d41db2c52c637fbcb933993c5ca76fe488a0928151256a3fea987171484f0e459b3a8616dcb0a44f5110c8618f3e74b7b9dc984bca523e2194e98c3bcb93278b9fd47398ea26c8c469261219bfe5e61daa554da1706924057d24475d8b84c562922781b7169028ff365e075199616dc96e1bc30a24f2a72a87af120aa5014aa8378aad0bdd09561737920511c5d8e458b49285e94ff1922920309877960b156b1c7589383319ef2e494ecfc9e2f8d9da1d72fc2fb2fa3894b738b47ea6c612ba49c67964c3bd78ea256a6ccfb3c550ae8c2cfe9645692705a8c2cfef2e49567ea1659c574b1c4f8959763917ef8b3ae49230fc7725ffdaa5606a6df19222be544c5fa41b7ff7241e5583490227c544722d39a97c779724a76fe4824895112822c0d61571ff57171490915427806f37e95963a85367c87ca616dc985850c722ba5b,
0x4622eb1780f0d8a12621ca1777acc68bf72773b54ac0d4d9243d65f2446b5442fdea97d3cd6ef177d0e1a614b6ccbf727aaa89d5df4c1a037ebf5ef2e4e9e4f1785d1b76eb7fb9731d766559853d5dc929f732445046b9dd28157b9de5c993c5cbe9e95ba841a2b144f1d72b22b31af498b8f3ba661c64ec3c24481acd2277de5dcf7efb4cf8534ad39bf392867eb4f73bcb93b993c5e9f3f495ba82667e7fbafa65675cbec598950bf19920a6bb9de5c9dcc9e2e1a94e546810eb1bf566fcff7cae2895112a083b9d2de4c4ccb7fb92c78b7c53bbcbe12b2a4f5fe706912052d33c634ef9a36e74db3fc2f79726bb85c9e2e6daa328e731d51884d8c24b10d719ee76a955364906fe488af9512292131590afde17f4b9147ebaa9d1b3296711520f21501529531f79df86006106f09de593c5da18ab20511ce449246a515,
0x83922d383caa1ad6e69cd81b36be3163a82083f796178a63665de5e09df7967784c9649440d9f2d3fcd9fa13b925495184a486d613bcb93278baea7595bfdd6e0be8b995116d96c33347e9d6c8e2a77de5c929e13278bfe7461fb9d73df1732dc2d86668f5b65b238a84ee9e7784ef2e4a9b37e95ac76d575790d4a72a2f3a7b849ef4becea326c9cc625770939ee40786c509310bba24bd66345fbcb93b95fc9e2e03daa5606a6c92092454057deb8e432c4803ceb8b252cb711fecd6d8ba8d58d396c132b651f9b9dc580cbb007b93b992210f552b55d3d28373bcb93ebfcdc5a4f173ae89e56256656410ee4b7e95d3e761282813abbcb93278b83caaff5b9f5fe6e2c75d95ab12b31691652b251f994d4e2b4fb9d26caee409311bf4ae3f4ec9fa01d36fb8a50b06e76120b84e9efb7ef26caee3a8e739,
0x4ac0cbc0b720e92547e06d373de5c993c5d4d8b7a00b6b451479da3d975ec3ac630a2c530c30d30e2fa150e415779727eab1ca6deb3ae3494d15077ed7de5c97993c5fd675cacd2acb70d75b6daa560692452ca55d6b53dd3dd412516c16c8abb732c4f69cd50d3366f3a4ac6f9c78fcd50b255dc95442e62faccd1eac4ac86f8715a73debd07e6ac595f76ac85985a4779ff9920a6ad7d4af832de536a7ed5e557dfce027233e14f32733da3cc79dc92962a4890796bd1851f9939e79dc9d3ca5291510cbd79d235f4a6cf8738c034677de7796d331a93c5faf94067e3a461d629630e7bca5ebb973aecf73939fbdaf8f26c8c47901e1b1424c42ee892fcd5b15c15bae7b92f2038483d57037da4a02ac913cef2e495244803f6a954904922bea0432956b7fb8a52a21a63606cdaf8c58ea0820fde5c9fcca7cae77544,
0x1b79be9391863d80af457592f66bef2c9e2ea3d13aeab1837ac51b90578e7246a569f7efbd56146d78e69cb432bd685f6a3dc95882bcddae5355e00a13e1e2a50117a791c6bef2e4f3ff9ac725606ba9525452808bd3c8e4274a7e1e2fd4aa53de5c92581ed52a54855a8d021f20deab8ab51ab7fdf5122e627ca7b9294045a674f11957725aeab99e00bc3c54a022e1134ed7de579c58e81aeaf267dc96bf878bf54a022f4e9988dafbca4a95dac9e2f03795d5ee7c837ac62ae2c52ad1b937e350a9a97be72474d7fb5f54b2a452d5979de5c993c5d873b43b258c27c6f58a3723a439ae392ef287e4f17aed5779c5d6072a4a5ac94b4ff797264f175364c4dac01665873b458c27d628dc8e90e6b8e1fd85dcc3e4b3f33f6fdf39c7b092c42eb4c4edaef203c3628512455f5fe6635b5,
0x6e4c8e2a225a13642fe9a9ece5ad67de7c470c08bd99e67d28415c012fd57df99c56779724cf278bcffc3c5b3a450ae15e110ed1512549ab138923a72e55dabe87fb7672bc46a5d01efeb3abc0114f164ccf606a59b9b93450233caa5ecd5edef2e48df278ba5616e71f57a1e5c7726627dec0ed0d49d6357de5c993c5e008a645955339b9fa34a268952cbc4eba9573a4a7be18e4f794f79726b3278bb1362c998a6f6037b7c7735227f6a76959de56b8ae6edf62862a29ef2e494e4f171bdbe6dc3b8549f2843b4aced4b245d677964f176bca044714808e5ce7056bacdde20a7bb75ff4d32aa72bee4a6737c732e89216dec2a74ca266
]

private def stream4 : List Nat :=
  (List.flatten [stream4_0, stream4_1]).map (decodeChunk 11 256)

private def exportData4 : List (Nat × Nat × Nat) := [
(1260,0x10000000000000000000000000000000a5008418001,0x5),
(630,0x8002000000004180,0x18),
(649,0x180000004280,0x18),
(655,0x100000000000000000000000000240030000411418d,0x2c1),
(774,0x100000000000000000740020000c010000,0x1a1),
(501,0x1000000000000000000000000000000000000000000000000000000000240070000c010000,0x129),
(504,0xc42444000000000,0x4),
(637,0x100000000000000000000000000000000000000d1020000c010000,0x131),
(252,0x440200000c200000,0x28),
(485,0x18100c200000,0x28),
(528,0x6000000000000000000000000000000000,0x1),
(605,0x5020000010420000,0x28),
(325,0x100800000680,0x18),
(396,0x8000000000210021,0xf),
(341,0x18020c008d28,0x500),
(624,0x280000a82c,0x0),
(658,0x101000008a10,0x20),
(752,0x401884110000,0xd),
(753,0x121888700000,0x116),
(814,0x10188c110000,0x95),
(444,0x1000000000000000000000000000000081808230607,0x21),
(623,0x9010000008010680,0x68),
(815,0x1208000008280000,0x30),
(302,0x2810684,0x10),
(848,0x9010000000008a10,0x20),
(255,0xc1000000000081c8,0x92),
(287,0x422000086006188,0x280),
(293,0x900010108a102028,0x400),
(427,0x880000000c000d08,0x80),
(414,0x2680000086002400,0x10),
(607,0xa800000000000184,0x38),
(645,0x6010400000000184,0x0),
(599,0x30000010000005a4,0x20),
(270,0xb40000100e802c28,0x2020),
(484,0x20008a008a00,0x40),
(393,0x2402000084800000,0x5),
(461,0x400288200000,0x18),
(765,0x4000000000000000000000000000000000000000000009008103040190000,0x6a1),
(847,0xa0080000600a0000,0x40),
(176,0x10000804012d412000014,0xc0f),
(430,0x100020000000002010007,0x5f),
(250,0x10000804412c412800000,0x707),
(245,0x100008040105010100000,0x63),
(522,0x80000000000000000000000000000080000000000000000000000000440a4010c001000f,0x687f),
(574,0x2000000000000000000000000000000000080000000000000009,0xf),
(231,0xa0020000a48a0000,0x124),
(364,0x204000008204,0x18),
(432,0x3008700008010c01,0x209),
(481,0x300070000c010c01,0x209),
(486,0xa0080000c0880000,0x4a),
(59,0xa0080000840101c0,0x139),
(75,0x1000180000000ec0,0xe1),
(93,0x30401008010c8210,0x0),
(40,0x3040100000008204,0x0),
(389,0x2020120011400000,0x8),
(64,0xa0000000000085c2,0xa2),
(291,0x900a000001281100,0x128),
(88,0x200000000000000000000000000003000100008819204,0x430),
(259,0x20000000000000000000000000000000000000000000000000000000002000103000010585,0x161),
(310,0x8400000041004100,0x30),
(12,0x20000000000000000000000000000000000000000000000000000000000000000000000000000080101c1,0x53),
(15,0x200080105c1,0xb1),
(20,0x10000200080105c1,0x1a1),
(24,0x10001200080104c1,0x51),
(46,0x10081a28080104c1,0x511),
(60,0x2000000000000000000000000000000000000000000000000000000000000000000000000000008010181,0x29),
(115,0x90107c3,0x91),
(179,0x100000000000000004238000081410203,0x259),
(209,0xc80a480200090101,0x8ef),
(257,0x1000000000000000000100d0009000000000,0x43),
(303,0x4010202800002464,0x4),
(174,0x1030000000004210,0x30),
(233,0x8100000000002402,0x18),
(282,0x8828000000000860,0x2),
(334,0x880806000d010600,0x404),
(352,0x1030000000000360,0x67),
(358,0x320000008060,0x1e),
(275,0x82010686,0xa0),
(91,0x3020220000000000,0x1),
(276,0x122008210480,0xc4),
(338,0x1200182106a0,0x3b0),
(181,0x10282a2800000284,0x20),
(145,0x110000000002420,0x18),
(121,0x10000000000000000000000000000001a500c410041,0x407),
(113,0x10800004d0d0000,0x11),
(117,0x210188c202b,0x281),
(85,0x200000000000000000002000000000000000000000000000000000000001000100000410000,0x33),
(133,0x808000000000200a,0x18),
(123,0x8040000000006008,0x18),
(130,0x200000000000000000010000200090103c1,0x52b),
(161,0x10000200090103c1,0x12b),
(68,0x90000200090106c1,0x123),
(192,0x6000020410a46000,0x38),
(41,0x2000000000200000000020000000002000000000200000000000000000010000000090107c3,0xf895),
(45,0x20000000002000000000000000000020000000002000000000200000000000000000010080200090107c3,0x3f095),
(50,0x20000000002000000000000000000000000000000000000000200000000000000000010180200090107c3,0x1f495),
(79,0x300000a424,0x20),
(139,0x8100202000000702,0xc2),
(143,0x2000000000000000000000000000000000000000000000000020000000000000000000900004009010000,0xc9),
(65,0x40000000000000000000000000000000000000000000000000000000000000000000000000000008000000,0x0),
(39,0x18000000010003,0x4),
(102,0x40408024,0x18),
(105,0xc288000001c18024,0x818),
(107,0x8300000000000602,0x28),
(114,0x400000000000000000000000000000000000000001c0004001410000,0x81),
(99,0xb10000084a0,0x72),
(163,0x40801a0000003006,0x30),
(165,0x24000002028,0x18),
(94,0x40000000000000000000000000000020601a4041013006,0x6310),
(166,0x5010000000005280,0x25),
(171,0x40801a0000003002,0x18),
(175,0xa0009408820,0x40),
(122,0x1028121000000000,0x27),
(131,0x818000000001080,0x3),
(31,0x8010021000008060,0x56),
(108,0x81000002080,0x3),
(134,0x1000010203030a0000030,0x30f),
(140,0x8202060aa418000000000000,0xa14),
(144,0x880400000000083400000030,0x3),
(87,0x200000000000000000002000000000000000000000000000000000000000010001000410000,0x33),
(132,0x40000000000000000000010001000000000,0x4),
(172,0x82048001442,0x20),
(119,0x502048011443,0x4a1),
(146,0x8100202000000602,0x60),
(151,0x10000108072a400a20828,0x5238),
(129,0x200000000000000000000000000000007c300c010481,0x144b),
(173,0x9100080008000682,0x1c2),
(96,0x300000903000,0xc),
(185,0x4218000040110000,0x1),
(153,0x4000000000000000000000000000000000000000000000000000000000004000418041010000,0x81),
(55,0x4000000000000000000000000000002d28134049013606,0x181040),
(49,0x10000000000000000000f,0x1f),
(48,0x10000000000000000000000000000000000000001000000000000d0187070484198c3,0xe9048f),
(71,0x50100000b0c0,0x8b),
(47,0x4000000000000000010000000000000000000000000000010040000001000000000000f23870706901bf47,0x7e521c80f),
(52,0x4018500009019d04,0x440),
(66,0x81049008d00,0xc0),
(86,0x10010000b020302000000000,0x178),
(95,0x21a000000130000,0x1),
(118,0x220009000900,0x30),
(126,0x402048400000,0x15),
(164,0x4210100008489820,0x30),
(149,0x1200202009000900,0xc0),
(83,0x1008020008010181,0xa9),
(178,0x8014280488000000000,0xc7),
(170,0xcc23c0230c0000000,0x1f),
(177,0x90000000009010901,0xc9),
(74,0x5008200009010d01,0x611),
(100,0x401012000c000c00,0x30),
(98,0x828010008608832a,0x2055),
(32,0x18000000010001,0x2),
(72,0x210800000900090c,0x100),
(61,0x501800008a01878b,0x41c9),
(22,0x811800000000008a,0x64),
(78,0x4108100089000d0c,0x8),
(37,0x4018000000001488,0xe),
(2,0x1000000000000000000000000000000000000040000000000000000000410000200121306b,0x6189),
(23,0x10000000000000000a218000008018205,0x211),
(0,0x40000000000000000000000000000000000000000000000000000000000000000000001018020009010000,0xc9),
(1,0x4000000000000000000041a0020009010900,0x424),
(3,0x4000000000000000000040b0020009011906,0x2322),
(8,0x4000000000000000000041b0202001010000,0x211),
(10,0x702000001006,0x4a),
(25,0x4108094009008800,0x0),
(4,0x54b802000901080b,0x2295),
(5,0x4000000000000000000045b0714001010000,0x2081),
(11,0x600800000000004c,0x5),
(14,0x24a0120009400850,0x40),
(17,0x14a8100448410e18,0x8160),
(18,0x1400000008090e00,0x98),
(7,0x400000000000000000004000000000000000000055b802000901088b,0x68529),
(9,0x4000000000000000000075b8020009011cc7,0x252915),
(13,0x24a0020009410c50,0x110),
(16,0x6118000000003408,0x64),
(6,0x7108000009488c0b,0x1881)
]
private def exports4 : List (Nat × (Nat × Nat)) :=
  exportData4.map fun (i, bits, signs) => (i, decodeClause 343 bits signs)

private def stream5_0 : List Nat := [
0x3001fd04ec04ccd5b66a7c866e9b018c46c6d18110f05f2920754b6154154d49e49a18c18cda6ac8e2da919c1974a143b7679f2c8f70e3f7fc7b4e2ee53b3ef0699197476d3b09b8b889ca3e9721c9fa3f44af16b26a16d7558d0cb8f6c6476aadc70cbecac16515f21b9fd2bb62e35a62a8ca3da52a78a7c81a019c78ec8f66da9c327093c67fc556dc38fdff1e5d14f8c73b5569264ba74e3a962c559ca71189f8b292dd1f4b95773f87e85aca0cf14f90340338f1c5d1b4fd24db4f509a745802a280bfa4db2ab6e1dff1f5005d0974e9674eca3e9263f42e8dc38f977504b00a2c4dd3f2f7405732dd9cbe5b27f8cea830b3017556cb9747566d0ff3ee2e8d864a82da785804ba742ba68c24ca2a0370e02b95ee38a8b4fa9fa53c6e1c7ce6dc94dd4f14f8c73ba7aa7e3fa5f1e9d14b16293f1650ac22325bfa8e65cabb7f48008903685063fa78a6e87c86e6c8c6706811d323,
0x1bf2803fa0dc6e1c7eff8f3e45e25e02de936988c6d369925295e896953675723da465865dc40a5699063370cf75ac422c63427d462bb7ef96e5228b8b4e638f7b115498a5969dcecf977726827ec18adc38fe477fc7acb2fd36f5ce8fa919a71771274c0fbbf441a1fa2e331a4a7a3d54ecd2b190aa44e1371703147395e2de2d64d432e3daab065f7c73ca57c59462eaed8a8e79f720014a9e29f20680671e38f7b1fa7452c58a96e00327a782a50059488ca7caede28fe9f20680671e3862b70e3fef9151cdd3ba9d0b78be1fd057460a167633a55259082c5c01882685c499e88427c15438a9529438c55370c552ff8f2b048ce20f18dba7bbe440d446bc7b8d48ccc4388db352ff2fc3372fe4024d81a90f00ef5242553c80d911726225b0ca0de2600aa6e18c50bd0c42f722e0c46be40fb3c72353530f0237b871f2eeff8f670acfbd5499c8d4908909b9eb30bf8370378f759c,
0x3341ff23c8f62da919c1974a143b73e4371b86c880b0bc8fb710ca50370bf9be073d26921f894f452b45d91ee1c7eff8f05fd2f08604d1d22d20ccc81839a081f8d8a433a682b4c6e370e3f7fc7ac32560d01781e43e93187ca3d6f7c8b681873333673642063650e682323d8fe47dbf7d233b30c642df732832e856b4c0732d224b2878c918c66e46fbc1a0dc45b5233832e94284f9647b871fbfe3d77016164b0f46740bccb4a48bba30dd1094085d12d9c55fe711b859452832e96c4b9045803ee7be5e21bc4925e04943dc1f81b8d8fa7716d3fa086418df8ba370cb497bbaa7e845da31991c5b3832e94284f9647b86bb80b0bc8d03f5819c52b70da4b6b8d291b822e25cce87d970171323d2209145283f9176d3d2d42088370eff8f32832e58667e2abad48234e2b91f72071b6378f7cd7a4a2491e30fc0fb692011523e23f0cb0de6c7caf0b45bc21986,
0xaad7fc78e7eb41937a0aa0650a602be165257d5c49f72ab6ccf667186d1f9a7a942be6a624a7a29538c374a4fe5998b757252852a917c2a7a8634955b63e5e45ed10457814a064c0999c61b47e69ea50989b871f5ee3de3e2cca606e1f29740dc62cec5655c669994228802a26bc6c04b61cfd6240b31726e50486b35c3a86aa6ac422dc3bfe3d03a881725b8c6bc0bc496db87e96b4798f5c2dab9ac903873f58902cc5f8e8c024031b93d10bf0c00be4120dd0e71ae0eb2e44c50bc845a6e06e89540ed8fd1f2c313657095916663703721c9c6ff2ae528500dc95768c60dc2c313695913706661b8d9bd0544050cba370f97236c04ab5e1ba152333488dc6c7d392233709d67f06662de45f0b23d1cd060c66e1d2f176cf8a6ff8f6783dfedcc8bf0f7b867b9f87c946306e2b585c42342646fb8fc7be158ca2658f7b3b93a132c3f1b8719772,
0x2f637062a62e29edc36c0e8a56ff8f6bc18d59978a7e9780b71ced8f97b2e015686b8896cf1ee18dc5ff1ea3b3d1f2c33b3137138953da6bf27a736e2c8fb86e97298031ccf32b15110f986b5268d69017f8d9aa2946e370c6e185aff8f6144b3fd3a3081ed76df09afc9d1f2c31b6953ee8b21ba7cc5ccc150526052045a484636371b86cd4371dbf7936371a370c5df9b153c729e8a55300e315f293f958a2dd5ca21a60a9f558d229e078dc6a620e7eb40895cde8193015f1e3d1b82e81b8dc3bfe3ce6d50334a3b3d1f2c31371711389558a3da99e9d300f81723758ba142c2528cd69621724d32e02e20dd6e1dff1f4e8620b94cd4845328b89f9ae02ab0af1677340c01991cfd62417e180a01201a6e2f84d8c00cd745f915195f066b5e89e31ba1cee0c6692d09889ba8e87597497222a43819ad8fa8047d74eaa5bb016c7cbd8bba53d157c2fa600dc3,
0x370e3e5857fc7b0a259fd840f69afc9e9cdb8b2594500ccb1c63a0629d0ccc8b0b70e3f7fc7936a44cd4be1ef9151cdd7c9998a787258858434d3aafa5180bd52540816f2854b912e585af44584585b871fbfe3d2b882999f01f1297325894f35c348fcd7ea005bd54b1363e564a51a3fca7f2801e7246589b1f5c0795c45269ce3721b878ddf71a801616e1dff1eb146e11053335c3e093a20852ea6864870364f1ee1c7d6517b9df3e258a998dc6e1c7eff8f19a1b83bc5bc6a3b3c25619d989b89c8e64a9ed45927e35f9350036ca67dc5b1a519adc38fb0b4e74d0186664739e36144b3fd3a3081ed35727a78b250078f70e3f7fc7b35161137db78c72588c5cc545b1a58823ee58a5e27585e05f96ef1ee1c7eff8f2e88802de8b49d69728823ee7bc58a5e2a7af01d41626e1dff1f379166629e1cfd62d0fba08b12bf100900d0bd474585b1f,
0x8f9534477fa5a6c7d702759712882232ddf0b83d8fba666871db4adbf275a96a882232ddf090e35d9962a8b01b1729331552681b1b438dc3bfe3cf8130256972b8081cb88865b871f378bfe3d2cfe7b4a50d7e4df0bb66da802c31f7405023746f1a6f0865db40ac31bc6c7cde3b6eccb0c844b89f9ae05034504a644128027f6377fa196e1ca1516bdc7c133422d2c2378a069f44c0378d5c0cbceb2e219a25b664de370e3f7fc7bb32c54844411f016f2acb0b70eff8ff7b0835715d851ac8dd10392a8162e62aa028a04acf81f255db871fbfe3c66ae693522586a3e4a96162cab92cfec287b4c20d7e4f4e6dc5927e2801581f71ad4ba535a2e436c29c095122730cd6bd753a38b4af1ccb9370e3ecd44dfbe45473766633229e791c9571620ae9e5bca152e44b9576c7cae0aba26293f996ea006baa9bc1ad294abb63eb14a505651052145bc2b2c4,
0xf448584e077ec7d277326d3f22722e34e7b4371b871fbfe3cc42cf170b15333e2a149d03bf63fef6ae51cdcaf4e8d6462039d731cfd7774eefccef2ded2c411bb2c538f77da303bfa2d805f0d78a12b2866a7ac91af694efd8f9b93d11bc1de444b29a993f4b91b121d1041dfb871f4adff1fbbe2ccc8f57927cb125c8fd29e5b0a535c159a47e728d1a4bf3dcaaeefb1fdde8c0b7b4b2e51044fa56370f2b25bbec7cde1e8b77fcd3f940088b77dc38fb8b07cdc8889650d193989fa5c8d8b77a7d8de32b0ddf70e3e8548604dc6f1a53c6e8951ced19a6b82cfc961631855c6f0956c0e89c52c335e76c7390e10c92cfea50335b49fca952b903e4110e34a58a9832865b1f1ce9facc96eb28f8439db871f378bfe3d0c92cfe7b4a50f8403edc46a54b0cc5d1f4870c554247c46f1a864870b0c6e9dbe0e02b977e38a4b4fcfe6a509ad4f432d,
0x18d9dfbbb9def1eefb871f1cfd5e3bfe3cd19277326e2722e0f68e71afc9d54db4ee5943ee63e674a5c8319b614c670109cd448f1e9a376ece62068db871fbfe3c9b89c8b83da39c6bf27555e036d3b9790fb98ebcca5d298629d1b614e020d18e72b4a7031e657759453e3b346dc38fd84b12ff8f88c0558a3ee5948c67c9dd1250345d4161370e43b14132f424b1a36f5e4fe64c48c2a12589b871f4adff1ef1a4ee64dc4e45c1ed1ce35f55c99b6a007dcc7d29721b614e04939a891e3dc38fbc77fc7b2276ce64dc4e45c1ed1ce35f55646c99b6f98c907dd63168a5d2b1e828a66d85b0a74fbd2b51847704133a08c6f44a7c8984e0f1ee1c7eff8f310b3c5c2c54ccf8a743330930e78f46e0ef4ecedd9cc40efdc38fa55037fc79debe1db5f289c8b83da39c6beaac8c6da7e447164c907dc033b5fd8cc10dd2eafbcb935afa50463590,
0x6e1cdcafef6106ae51b0a3593c77319a3101ce1c8c67d624b175de64d188b6bcb90dbe8bb50cd696e79d6922f63e560a00fe868daf187c73a8fa98072fd5d14a9722777e678d4f719af1bb695e3dc38fb5f7fc79b67dc31a9732b295548c8b2e4da7b8cd793c34a55da3354c039d3fc39a0c9a0c5bc7b0b18c2ae19adc3e563055eff8f5ca994dddcc9ca98b1849ac1af98b9851ac9b0136377ddddd6a7121426fa6f377dc38fdff1ed38bb8c8833443dde16d725059f9881821860c676fdeb5cecc77bc65c8b287c4afc035b225d6c0f08fe9b4e595553c3ef77d8f93f992e495694b15446c5c5c9b1f4ee2da952fcc43119171726be11ed1fd36a02b94ee2f838ad1cbd219155e3d8fa052a7780de388ff362e29c62a94ca064fe4c00cbd063677ee1c7df0a5eaff8f3d0cc9f148463745d034cb3c7b1f422fcd8b98aa53281a2813f940220aff,
0x1877fc7fefb74191245febcccff1511a33fa117556bfa66da94fb8d1b70e3f4c17fc7c4e45c136fd47b593d3f452ad7af02771c62601b6bc8c770a3ee18d7994b29da5708ccc151b63834632ca4041da4e0b1640721ef10b08190f10e8e60353885c3328041d21d83c23c2da7429836a383a4f1441c78517504cbd092c875a4a0bf10083043b4938785b871f78eff8f1b8edac659e9d137202b94c03c23b5d68a017efce29c290ea828ba01ff997d2be2ebb868757fc78c6bc47faf011712e871f9a49ee21d6e1b845ff1ee0c5f52087dcbc47faf01fa2ee871f9abe21d69e31d253d0e370eff8f5d7bf38a43875cc67dce78e71d58502cc2ca2e8fcd5f175dc35e23fd780b77dd24ea0ba09722e438dc38fdff1e9f8980784c41450c3c668c319761a880a0e8983c2dc35d52a715692ddaf7c236e24a63cc9e16e1c7eff8f1b405e80332baed1f5302763f5255e3,
0x332bc00d92c2c3f3f0518c346310edfbdcb3bf63e0daebef51cdcaf733109fe3462dc8b1cb8d4001bda3ea607ea5d75d6a71291a1422f26f066b70da717706681b258587e7e0a318baf6dd98ef98e53d14ee2da4c038afce209c292d0f1b875e05e23bf70e3f7fc7bab02ebc5995e03c63da3d0fccc7b8662068d294af44e29301c29753c298ff357ca4fe6261628f729f4546d0215d770d2d2ff8f98c635e23fcdb5e022e6a23c643825da90f325ea0f12d9a9917263d1861e04864b6dc3708bfe3dc1a410fb9788ff5e022e4385dd2d363e668b2997e3a194c7b210eccb14785b875de655b9132635e23fd7808b90e0975d770e3f7fc782f5de650e86d0d1b70e3f7fc7aea39fa9e159ee7db310a743462e844cfcc173e2892e8abe036a5c49f7037b875de650eaff8fa4fe4f71af36dda863e8a266e1dff1e79d400d7f44db3e443ad,
0x70f294af453113009415af0b9fef7db06d39bd34f4da7cfea5a4f898938818d4286f3bf70e3e977fc79412bf1c55554286f18d468db6a26a46a645c46022c7cd169f3d1864b697822c51ad50c438fca856a941e47e7467189cdb1f6106ae2b98830a3592ca19016f6d66e837bdb695df3764dad5864ee2f87a02da68e109696f7ef7663c8950d18921ed3e26f7a7845a4b14fd4d5dd54b71b591bb6f7ab19f54c4b9d9fb60d99c7a72f12466d32ca34573cc7f47c238c43898a8da4c4dc34b4bfe3d489fabde735c68b889c26cf20f6b4eb88d7e4d700db4ee38c7cc18d8f491241bd4693c0cf0eb8d6a5d29da4e30b7b85c53882c7b278a8041c81da1dc42c20643c49a2504c4dc388a52c8b84b919bb3533327717c1571552d370e3f31dff1e0bfa41be1c967e1f766310f7f0fb47ca44fd5c3edcecfdb31006f70e3f7fc79dec64c6931bab02f4f4b5e2,
0x9047cb1cda0a89fd3d7b871f7fc6e1471f73f4eaa932fc17fae852011650a8a018780602ffb4bfa4161ad1ee1b413e1341310ec0ef3e5248b28671c19221c208b08e06322a7b449e4b8a9c9407544e162f5ecee2a965df25446d0fe8a4db1f3a82de0777dc6b286d85ea38a39b86a50b1471fc9e51e33ef03b5f4d86dbe500913370e3f99bfe3c635e25e07cee60dcff2261174005ba1c1e338df6d59039b63554b90ae3543e7b871fbfe3d6313f17c0ecaebe4674a38eb1973fdf50a893137b27c25243015c5f42021e01d82444aa4882cc57370eff8f3f45527ca8e6e1c7eff8f4485f026820a5f24301fc5f41ac1e01d84502444ac4881702cd2ab7bd244240492244d1d01c645044e27c4c4d5864eca3e26df7919bcb933317c16d1af0ae9eb207a0197cf70e3f7fc782ebadcecfdb06e7f8d1a993ea77ee1dff1fbb9dffb7322fcddf70c66aff8f69c5dc3beb5,
0x7dfaf70e3f7fc7a8ecf1709d947d4c04dc4e3ee7b47e8d7e9f2729c6dac80c67799594a9f70e9d19a9f3f5dcd3b28fa9809b1627de469f2e4ccc6bdebdc3bfe3cc43d7f5a3e38a58c37470aa9dd6ccd4f73c9115c6bcdb3ee18dce2140bea411f2c73682a27f4f5ee1bc6fb9283920868505707e057370e3e3355abff4f0a9521d21c539112865dc81f50bb9c1a629c205706315cdfdf6cd90da0ff7f4a144e033acb9286e1dff1e7505bab52b712ecc4efb8f7536865c15c65a78f70eff8f52c52858afc9c4f18f29af7dc9736d008fb9f353efade3162a792853628e696a736855a7f481ca8b179733af5ee1bef7fc79fa4b91af1b43593fa35715129362c943575a6026d2afbcde5ca988b69e3d5dc52844c2f38c2b23c67f4a9ca8a2732e2c5b22576662e4a9f747f938c2fdc378eff8f37458c38a6b270a44c6aea7fadaf36ddb8637087062fa,
0x26d488ebb26fb9c62c806457363eb18adcafcd785cee3e17bea7dc3f5dff1f0b6b8292cfc632a75c6e8ca52a714e142c4bc4bc05ad3d2d4299a8dd20766622e9176675806fb6674b8169ae23413433450ae3e75dfaf4f68f1bf25aee1dff1e7dc31c823843830b16e1c7cff36eff8f0fb513523c63c03b04f830030c488b28afc6fc9102b82c4598e824913111525d16a4a42b9a2c84c48a04c5ab7cc31ee0fe1011001de4f9b871fbfe3d5a8b756e3fcdb77dc6d446fca00d482c42b83a0f18f00ec0c00c31222441669244545a8fe1294c225d0b23e7a5aa280b20b925016bb86d18d4cbdc8b8f1e8f00ec0ef2551dfb864f84d17fc7a222f80b916abe4848be84043b03c09584885aee1c7f7b1b027c430162dc38fc827553117e20120190c10989a0573663346a7a5836620e5fbea7d3bfa3294ad4febedfbce69d94c04dc4e45c3ee7b52e59395e4d438c52a,
0x5a440069c6022124e50c7af70cf77fc7b0b35a5857b8ab366ee29d5ff6e645f9abee1b0b5ff1e334d38bb9ebad7875c6e8b1a4a52ac6553d3d2df315cfaeae4ad70585cfcc40b4bd3894da18dd606f50c2f3a6438aaeafb8711c31bfe3d2d19a9702d3d5daf5e006d711a08db5e4f49e63430c6bcd5577da286f1702446661e0917587c217c23e7dca08b34924761f4d5f5221210670a0b70da317a17b917091346005f11c87d11d91c0b323ededfbce6eccf9ee1dff1f11c968b800dae221c46d0de31e257e20107806290c92032831d23e18a490c74dd8d7b4a2e1b871fbfe3cdd16315b8e297c1ac9af0b9fbeebe4d5c504e5837dbaec7e15faab7f9d22c80de319ff30c3f8be84043583603c03b096c89c48859a562550b80ae6e1dff1e790c5c5ec547b4d79b6318920df53fd457095ae0b3f4e68b431aed80d3c13bb3753e99e19c1da4cafdb7c2,
0x2850f795127432390b1f2f13c7d17b4b61d26e1c8a8caeb107f66a29e666346d256b82c2e7eb10594572e4a2f1bfc9726e1c7e671057fc7ac420a2091ef1fe15a433cd13cb64af5111726c7d088b73f31058d9656c7d633d67f5883dc519673341415cf5ed178dd24b3dc38faf71ef1f04869013a25b1a25ec2b9bebedfbc9bf5ee1c7eff8f4f899c4120a50a2091ef14f2189e9013a0debd665d2d8558a0f5ee1c7e6c2352ff8f5199e6e5ed318b10a889f85b8b80c3cb5cb7ae23112d82656d3d6b70e302f5354fc135cb7c6acb78e388c8e35ebd292b1facd83d7b86c48bdcfc0be0be8be499d1de17cf58c635b774cc36598463789d4d349af5ec8029e0c74a7ddea74cc5f65d47180b0c7b409202c40c4800d349c4cebe03f013c1370e02610c757e3a700d35d53ec7c93895894912b77d3dc9d4ea69a4d1ef48889e92b0f7b1fa16,
0x36077ed787c07c47f833da94ebf07bc5bc0240321212b5c167e598f58e0c8ed7d90aeb428f80fc065c8496726e1d3e344a2b23980e57a7ea571093692bf35644ad39caf2226ac42a244e1fd8fdbb995243374d7e849bef8662b2a4afcd5975dc38ffaeff8f73a1baea2b945b173151d31d712b5c1616b11f93fafac0201544870ac840f48828aa00374d137af70ce928b62efcd8a8e98eb895ae0b0b9fac42ebf93fafa0110e159e911406e94ad75d3ce2ddc223e9c1900b63e5b8a00aa0ef52129c8b5d763eb185ec5e4933bed9cc0665865c4325cc08ebb7de572f28a085ce52b3a6dc38fcce20aff8f3e03e229cb7a403ce7388502e4edfbce72bc658749bfb92e2ba0f9726fac5728bc6cb3fc9ee7af70e66ab5ee3e015cdc38f9725ff1feb66e3463a4b3c4e1ee1673341415cf5ee1c7eff8f5883fc4e33576ee69f133414,
0x17a1c2788844bbf70daf7fc7a1236035e23812cfc3e0b0b5883fddff938a1b8cd7d04900a48188086c3c6086184bb0c30ec34d7dc3bfe3d1c8e28dd066840a9c825515b2920484a5c2b80c1e52c54d638f251061d9c09767230267621b3d37eef67c45845acd6efd1da1de1807f2474476bbeefd9093e79c909a86471f795a2396c7d3b2cfdb5882b24f8fcc4115d1c50cd5381ea12dc470dc38fa125ff1e3744e259f87c1616b107f374450fcafa0110ca730430c4145505ae5b22bad818430e4ba126c7e8b79c4116e2a016d15e628a086452c54d6361cec8972e496c450dcbf06f348a1b869d9eb5feddcece5749f0898b10e0d3ad1047f7088a03ce2b83c86f4889db1f4e458888e75b2e7f7f030c89c86899b871fbfe3ce2bd64a1f5889dff311ce45a56ca273e229d09370e3e9d973b3ac47e6234e49c8cbad92a27af70e3f7fc7fac5b,
0x7af5130967e1f0585ac41fcdd1141b0066d787148e4899b87ca9d973b3f6d130ac9b01af113370e3f77d9d464a4dc4e2c669f26af09f900453a4cec1e03d98ae2ca84e4f889836a40491062e99b3a12eb20524c5501093cf7118977ee1c061714263ca13d0e62141074363c42632530f124f6c7e202236bc6c02cadc38fdff1eb10b947f994bbf47f94865c45c049e9f87c1616594692d84042bbe10ea4bc655f8a7bbf4c225b0871f5138ebb871fc6cb297b957332b8c69d47c52196c2cad45858c49edc38fed7bf16c66bdc7c489453c4e90db1f2f62b9d7137105db4042ba25e5b116363baef9f87c1616849209dfbd638323ddfb1f42288caef84849ab19779591527beefdc38ff2dff1ed78d81459b84473388248eaa7c5428a8880853b1f2eb544bbca136b513650c8b21ef2bc9cae28d8a4a2eb44c9d460b48ca1274698bf043449804428906,
0xb7926969b871f6bc62a45068d9ca6a38e62b889c57829e008ca9e52d10810495d978a481f6bc04b9d42286e1c7fc3a58b036a8b43dc6e86e46bdb98db4044b4d5883f8ea8a0840a9c8258979999672286e1c7e2ba1394a8a17fc7b5e6da022d52d425a52048d44e4b94ea2caa122c67450dc38f97415d2c44eb156270cc8cf8ba365505a290c29e6e16909736235c48eab364b20524698bf0e9a3024c0249d1a90bf0bd10d12b3c446b2140fd1370e125425a6f6fdf1383aee1c7f4be152dff1e8b08a122148128113ccca73e2450dc38ff15d2a5bfe3d010d80f88ff151182abb63e5d821451818ae5bc8b1b871f4505965fa6de49dcde4b71540ae2828e737053a423640acf39641b31b2a8d28c91436a4e65d05745a42b450dc38fb5daf36d082ef44c62e62af592cfc3e0b0b5883ffe4e2866692d84042b8eaf844bc655f8a76beac627623859fd6b108b07f,
0xaf0808dd053c0148637312eb0cdc89685b05a8c7499dcb64123ce46115c14940f2fc1bc4063a6010731e48b1a9287610a0819e223589b92a068881b70d620f72cebfa4044a2b855873a85021b9c1e72736fe4753f95d42826d59d471389b5b871f4b889d7e894698e74dd0e7079cd79b6808dccdc85b152934dadc39f87c1616bdc9687ddc5cae24b4935370e3e8a17fc7b6035e15976fde7389a1d52d15d8fb904b13dfc904842c313e6b0af0b7a286a5a2626e1c7d142ff8f4c42b2edfbce71343aac325a2bb10ca73ee578c4adeab08a1b877fc7ef67f1d5310fb904b8b95c4c9026a59d47138989a9705d0a9cb0cf2558682d28924d4d52f8531131363eb10d1b3a8e3996195e0a7def4fe3aa6259d464da626a5c17444eb0d739d6a224c4d8f90ca755053c49a5c6c7d140acbb7ef39c4d0ea968840824aed8992099d291ac14eb7abc2286c7f4be18b4,
0x222240222d34e7549a486d3787e07c022216c4ac222d6b93e9e96f9a6d26a055219df4e6420412c4c9025c1d13b912ed7d8fe97c26d89cdb871f4e64da0aac62102092432f14903bebc04ba7e1d415d26432ca5045fa6d6c7c94167e1f48628477d7e5411195db00a59af139b63e1558c48677d3f0ae932ca62e5fb153ac28246953710c973a24dadc38fdff1f3c07644329d9d1140f899c99c121b42a97675193615d3d4c311436521c19a398e974a142712e767edcf81036e1b4e2ee35d3511418bbf362a2064204125e2c4c902f02432c41ee59d7e6b0ab13321ac335f7f27f1d5210ae983b3a8c9b486d8faa72a803d83dc38ff854ba5bfe3c8186690c894b107b9cf6751b5e4d9b7a740418cda95e1828a7608586606efd2d0ff17e201201a071f018325a1d2442206d3f97a432436a6d2c459d464d9031ce2692d081b70e3e9ccd7e9cdb36a,
0x1a7b871f55dff1febfcd130ac8ba266d79428828a88d819788c9b2b9a351b3373724d84eb139d910e8a09f249fe2cb29748d2cd58cae9660d36c8f5ee1da56f2ba6c846434daf48cdb52e4049889d770e3f65bfe3cd80d88f412117c1b3332be4d9520d35cea146069ceabe8beca0c2f83bcfa5bba4d4601a7b1f222fcb1715d3157ae8513c0db13f0df81e5749d8cab0a217febdc399abe5ff1ebb88e1eb1baf12272f07af63e8294289705edd54ac3fc89c869e1a0f2ba4e799f08f412e3467d544a4acdc38fa265ff1e5645d1336bc414a145446c05aecb9b84464d9a315d9ba8da6c1b9088a273b221ad81fe49c2da0c92dc3c82dd0ef11169035a4b916f6c846434c2222193e73d2714783d08cc8fc448445a444f28445b86dd0dcc808bc4bc07a0d99216ca52e37ab1a326e1dff1e40d459a61d14c4297246459b03663654c630f3112645f0779e4230064919377486a16,
0xef17428584648a5a19fe2fc16c4024030ccf79f01f807487208110f888b5620ffeb8582cfc3e558444620a9882443d9c9046550097f5ee1c7eff8fedfbdbf0ac4379a3e23083025ae5b225d6c1872acd8f98854ac510df313c65500b70af8972bf565b288088b70e3e3adff1ea58b1510469c277ad4a444b65332acfcd5f3f26d0372ba7285f7067267083d06bcdb404722720a92dc49faf70e3fca5d0564988d7872cdc8d805594806c4574dd13acdccb0c7ec432acd89cec886b60620b5cf266472db695bcae8ab3ad39cb0cb5c435b03962acd8fa0a2a21fe62d8ebf15da6240240344edc83bcf2032490048c559f9d257e5744450a0445b871fe56395926235e65c5f1b0292961a4e89f89594b8ab0d89ba1b990111bb8b0bbd13eb10f156693f12ef44809c527ed48e859160ab370cd30d59ba1ce9b99ce1010f40db6bc88b70e3f7fc7aa71f049012e810a810c4a1,
0x49c160d5ec3781d01c643c4a24a6160160dc38fa262c637312edc85b857c77d552ec8df08e2af84595d39d42839c647b871f408404ccaf1116bc0899bf99521654eb65dfc0a88b7249de6e1c7d301051510679963e2fd6a54b43fc606aed7e2012018de09f94b8e279cd7a466da023053041b11b67e7ebdc38f9a313637167cbcff17b2727e7f951e3ce4b86bcdb0df8dbb1a022974c47af6940819a71771afeba7a5be64f1e825059f87d530c42208869ac2b8f355e6bee1856ff8f54c8821e83e030cccda07a370e3eabbfe3cda0db266efa0a1d944e439fe27cff01b59664e3bc59a65016d4b170b3068d1766e6589b08169384661e81e8dc38ffaecea32526e270f695d1afd3c411b6af06d4808840dd0ab6e66e4396a5689aa542de49faf70e430a24b9114844cd8e9d8b0ca521d2a2ac2cb24d660ac1672c613a9756e0b8e5b70e3f7fc7fed46ac16352e,
0x7306bb7d6a59ebd94875a8509c43bcdc38fdff1ed38bb9ebb3a8e2709b3da6bf4e6d9b52bc2021f7374664976e6558c6dc833c8d26773a0a5cb0c6b99ab07af63e5bc5b053c8f70e3f4e97fc7a943357acf80fba481788975e040848427cb73a87dfaf70e3eabbfe3fd733c8d4a7788988ace50437263103f649b9116e3907af70e3ea5bfe3d619ca2e6e4c57ce40e44810809995e25e03d02ddf68adb1f368fccd88ac9b01af113370e3e7797fc7b7439422639310cc40fd926e445b8e40779aa544c5866e6b9b7215f22669af1b42943597e6d5c5491393ad97b9836fe0544432dc92779b871fbfe3cdd13b01b666620b990e45878ef0da1ba3232ca4fc57cfc8dc66574bee0cd1c0f708859ce3d06986706186bd7819c9868db5e46764045e667a6e644e6e41de2be79016019e192ddd20b23dc367c69a4565ee44ed1da1de7905ea19248024622423c1601fe200,
0x5f4496d4c9b353d192bd4c2b5e407792623f08f353d5e819e1de482bd75f08718b77387f08501e4dc38faf71f1664718dfa69ac7f952e9881d4d7c222c71b5359cbfcfb60da6910f83184dc3f5dff1f4f4b7cc2acd54dac41f0186666bc6d0ccdf9ee646200a8a2732f4deaad6229b999af1b43337e7b9918802a289ccbd37b871f4c0bfe3d510f88678bccd366d86c5f9d37b4dbbf17015b9cff3e116f4dec8a8cd199996214a6b86907f9f9aa90cf3a9bdc38ffaeff8f1d5623b7ef399ed136d7e9d780db57836a5e43ee404ccc762f30c72bc33c8ced2635c6f1a98e60ea537337a05866390cc29f787186617a3d7b1fd39de15cdf2798d74d9eb29145813ea694dee192e5124b6c1de15d4d0cb9b59b4977279a902636d42b84281c61985e81e61e41da1827de18448021baa11e1ea4051375364489948697ad37aec0f20330331b1f1ae1fe43e442,
0x2e236026c35f70e3f7fc79de34e2ee3225371042c083cb10a98bc47fedfbce6f98eabc0e5c2c143e3087c0a9d2400355048427df65bd37a6995cd2a607e44381a2cb4baa309b871fa6c581079531788e6bc05b82a00354ea6f6cea3250aaba44e0b06e1c7eff8f58854c3ff6fde737cc752dc050fa6a00caf8aabaa59d20516373d090a5f708706150dc38fdff1f4d92c2c167e1f4d45882be2dc5403f95c540f82480c3337a025c1b56e21d37b871f55f56ff8f184a78a876e578b69e80aa8f8a903327a0848f85f9afcdf8a52c62a1b877fc798810c75266784adc4ba971c6c6714e74371e45f9a6fcd009af6465e036d921792c5798541479a381f0b39cd30ce0ce4ceccf489c3bc2c0f21bb9850a86ea7991f2b19fcaebd06157aaf50ef0ed1430a80ec0e81000ff0fe24e0a86e19bc4062f60e821421e1371042570e86e1dff1ef20be03bc3d8be541,
0x1211b21b30f6d94e31460315005bcd59c714ae346f47316318ee1c7eff8f3a225cf6e314603136c22e1916f6962ba34c69468e71c52f55a41c68d18f9a418e619ba4026c29bdc38ffe77fc79591db35e1c5b00ae8f38f99b21b338ad9511c834d70c770e3e7fbfe3e0fc54fc22e191fc16f6cc6c82926ca98c90661e6224c8ef0bf0be46a0c4f67bdc322e5ee3e683ee1d4f9929dff83c60754f9a2832eab9ed619218902359f81f024e85a85b06fa119308b27bd8f92b12950d2240db2afb86238abf2b185ff1eb95328d7b0ba107f4a0e8ce9040ce954214d8e859c942a2c0b18a58739084b44126beac41fe32c390c7407552ca7ee47a07436173f0f9881560e86e1c7e9bbfe3ecea3250aa8b29144e14eee07c51052106cc810c0cc10c154dee1c7eff8f5883fc65872194ece88a07c4ce4ce14dee1b5d7bbfe3d859ad19b29b73272a6126b05c26be6146b2,
0x29d0215401725cae9396c90418ee1c7eff8f89c7506236cc64c680bd201f215d16456a887b3dec7e9eefb8cdb075370e3e31bfe3d8c98d2900f39210ae9b30f99b229bb8ad945738a98c4fc37a8a03db0f2dee30311460c44fc135c996263561de62871c46871a3dec7d45a325729d54074370e3e36d7fc7b030c4f91013aa3360a18d820d93bf3e25443fc29d7e2278048069a836c34c5bc63b1f5402dc25cae772d8a30574711b6dc38f966ff8f3e25441894f59c989db186d8ac8edb2f220b0cdf2b83ce2bb643661edb297e9c628c0743aa7f8bfcbf86ac6a535c31dc38fdff1e7ccfc0f81c54fc34637a5bd9bbe33569b071c90071a1d0d48425ce81f636db1f3fe674dbf514f4ccaa0932cee1c7d61a275eeb9d331f302f4809094dee1c7eff8f5443e2ac94f138c6e7978662b2fcbd52fd2b12129bba65752c500c770e3eb0cdf2bd36fb2ba3ce
]

private def stream5_1 : List Nat := [
0x47e9bf8eff8facb5e6d9f27546659c31afd5cd27138aa146c53d182c33e077e4f0fc07f82d4bfc8a4858bf8438b59ab0b56d054de864ddccb394bd52f2f8f70e3f59bfe3f4b15c6927d3cbebe329d5401749f54b3ab3b1f3a289c9777d400af2d9f1ee1c7f6be184e5ee05cf90a7a8c4e9b8ef95d3f29bdac8db53c9e9ad59dc38fd66ff8f6064043e460aea8cd820b38633645fab9a4fbf89c55054487d184d42ff1a62fe56770e3f59bfe3cf89540173fd274cd59dc329e271d44f8e2e269b2082ceefc66dbca887f8f7acf3d3e8d50e359dc3a405ee4843e6208dc38fc415ff1e69aacb2316bd780db5e43e44045e6ea8cc975aa18d6a07f8b70af92631dc38fdff1eb44b483d1f993cac8edad338b4115d34353734515c9115426b201a8c17e14f07fb63e6d8699551e8da0a639742a27e7f9999b453cae86d94259dc38f9eeff8f,
0x470305b9a9941dc26908ae08837aa33dab45e4b3335dc329eff8f3e45e25e02dc8229038a908571428650d118ee1dff1eb107f18c2e7e1f054d4679f02a71f74902d92f1604ff36c5a9781a8a208881a90975dced233f929dfa95a29736ef8cd4c8b9b7d1de186e8edc1effc9152919a8cf24a6df70e3f7fc7fc66400b95c06440b00a1062c9f569ccb58da08ec9a19a2a4f87787691d91d067888355009761ced3f34d64feb18b56e1c7d9f7fc790e4412ac5a8b0233d529c1767ee1c7fb7ef5ee51429cf8817550daf564119e57c5a42167ee1c7eff8f2ceea82e7c853af144e368bc144079cd90d98d958dbbe4fa7cd31422fc87370e3f104abbfe3caf9500b73aa4b95e5b01732e29e57a27a2216adc38f8eb7fc78e80c45a8f81538fba481788db25d781a8be36a455005cae932cec4a7c11041b35322e23111666a8b431d27d212453e3dc3,
0x20122733a17e1de1d45c0cbbc82972e22c30c91e346a23c0f924411c0c16e1dff1e7c8bc46daf0351436bdb522f7bf193e4bc661bdc38fdff1ea333a3e65c0e2af69f878c8710dc6e0ef93dde163a8a2bb18846d7bdc35e25c4bfe3d7717817217324c05f8779e406489011e11f09187ba1b46c2debb5ef70e3ebddff1f4a040cd38bb9b7b3a8c942a4dc4e0c11f02bb1f74902f12f00ee2bc02f1ccb7f7ed14ec326c492e6b0811105b7d29d210ca9f64bd663b9b1f22c558c10ee2bc19347334460b70e3e4597fc7abc02fc7d3f54666a87b8b79166e194f00431bfe3c9b58616c67b5efcd60ff0f7b9f217b90411036f31daafc8459b09689941046e194f7fc79f20c5788ff5e02082dc63b871f88255dff1e3047c48112393325cae37b849940ee6e194f0057fc7ac34cc622d8ccff0f797e24300900c4403b8304f80531d21c88d42783284cc19c47c47e,
0x2940819a71770b36751928545809b89c8823da6bf4e6d9b52bc2101f22023740cf6ab8cdcc31b72484820ae2440f29711700ca0ef165bc648d5222efd61abb82e39e78a6aee1c7eff8f5883f964f8817550eff56932b9d8f71f72a74903067f80d53220902245a7e0a2d459d19f54bd4487727e0a5805a4211eed19ed47589c2e82cccb954cc877370cb37fc79f01f74902f1436bc059d2cc2e7e1f4d498aa676fdedf8562cec7e209565b8a8057cb1057eac2b44f196f8ea52012f312e496c98e8eaa99104ab5ee2714581bb9966bb89c7506d8770672082b50d374f312f40122859dc3bfe3e888f929b978a1b5e01dcd8f95e6e5b8bd8c14cfaa332f3b41dc27e424bab348a2f7b877fc79db1c4e309e78cd7af01b6bc880831af32d50ff2d40ee6e1dff1e7c8bc47faf01f3436305b1f2ecc58c12f6bdee1ae3754677fc79fe1ef2fc57721,
0x6e1edeff8f6ab36165abb87fb7325ee2fc1dcdc38fdff1e778d38bb8591ee05cf8962154357df8ee1fcae7dca9d240c1af11b6035e06a254c6a488240825d777b6340a7cfc153513595fbf37f42963beb4d469a09e368668a2ce8cfaa3b83b9b1fb3a8c962e22709b5783dad38f76c7d620bd540fe932b9d8ee4fc14af8b48423b9a3b85483b9b8799bfe3cb27c07dd819205e227d780b73ce2d5f31d488254c1602cee18f75ff1e59b3a8c2b139319ed0cdaf18cdb2cee1ac41fcb2cd459dc3bfe3e161f051eeda8cfaa31a601691fe3ddb318b53e73a03dda3aaa64412acb3139739fe16aea8ce803f23b854859dc3bfe3cf91789780b73cea4016adc3bfe3e45998b23318d30178bbf5e035e2fa79e316770e63756bfe3e9ebc46bc6b8bc133fca422a21e71f362e7fabb33a5c01885c45c85cc9301de1e046a2cee1c7eff8f,
0x1f3dbec54ce0c9bdff1ee1c7eff8f3e4f8e173f0fa6a20b2063cdf25bc57856dbc676fab18969c539bf52963b97c7b871fbfe3c173e2eff563e87dcbc47faf01fa00f37ab91e9117493cc1f4dea8cc7d2173f0f9601690847d370c7f96319a0ffa54b46061f401fe322c70ae38b129824c7d34e30e2326459b86bc46d9ff7fc7af03515333522fd5cd265f06794dd69ccb48b413333431fd3452ff3c6bf82f8695074c10c15f1ee1f54677fc7a915ce298b32999f4117a748ff45cb4d5a87d24d87d3667945a658ae6783fdb871f29eff8f7728c9fcb27c07dcbc47faf01fa16f2148422e92fb36a88219084a5864d4efd590b3bdbb3a790c86edc67d5da966173f0f9694821603830851cb3b87d5bfe3d489632e714c9885994cc2b50f146390cf347e0464708f48b832059dc38fdff1e0b9f20b52f1485780f98b73ff8aac4b18ac92051fdb7,
0x9963e2efe77edfbd618ca0079df70e3f7fc799d00f255379e94655b961962a77e3bdd6cd3d8afb1231ca23e30cf22e4efb871f124f49235ff1e7c831aeb0cc23edfbdf38565147ca3d66ff1d3d13d80648dbb7fa6740c38f4974975023dc336c91aff8f6bda89f36a43d67f86a646078c1ea246dc3bfe3cc38c4a741c19a3974a1424a8f4a334392a93ecba8f05394bb0bb448db87f1dff1eb1969b411f271691062bb6471b871f2ceff8f05e6587b9541053bfd5ac415ff3a33264ee9ff6cc595325f3674f3682cf70fd25906d4896307d3de731d5f3a5457439c64e9086523fc6502cf70fd7bfe3e93223a211b1b8ad79927c8d803e9a4a1f9fac41881827e5f397c2ceac67853114a733fc3fe90c99a5cbf30fb7dc36adff1f2dc54819a717728407d0b3108d09b73e03ee5e23fd780fd0074842de92d5ddbb41756d3f8c967e1f4d42be8822ce57a,
0xdec91b4741620fe48daa4519b39fd62277dc38fdff1e3b8d5f5eb59dd9b22a778d38bb848c0a4a1f9fc2c94962023f49fd05154357df95ef5edbe6034ee9902aacdb5770e3f7fc7aa66ccaf9023aa37bdb53c750da373a33be3c429651a7c2b4d3568236da19a89a29a91e3bd74b2620790f99296e1c7eff8f05e63f4be662011ee1c7eff8f58c24605d0507bb57dfaa82c415cfe3ac4e2a64452966cf2f4f2a23687f4246dc3124f4dff1ed380da911664fae31234dd8f1391706607b47acd1cd7b493481b6319236e1c7c91aff8ff79cc757cd7c09b4c45889543da5745f27de68ed3c842fa1981be3e730c31230d31130f1236e1ac61a04452963833472e03462e12e9eb88a9922cd4ccc471438a887f877d8b16dfd0d78a71c92e2e40b20e446b438246deff666bc471b86fd4bddc53e42cf70e3f7fc790344250834e3421664704a1f9fc2c91817,
0x15d650cdb8eb5c710574b60e750a077ce702fdb87ddb2fe3bfe3e2117018aad36845c462e6825c86323e65cc636b88bf59d461520891e89c2b839d252d0e5197b1f11c23e951459274e85b87317edc38f91fef2ba9616e53cd91d25d98b9d0a3093a2764285d06385ce17e47c47a54c8fd52277252ced88e6e188e14febb5548a32ee54bf7773b3b341fce4a5c8d99ba1972b06118b65ec7e44aeccc5b91a0dc9336e640065ee1c7eff8fdb9287e7f0b5883fc65873b4658eef1fcccb20a02eaa1abefcae71862c650339884d5d617fb7d9e49d0f78efb871f29fd71df47f941405f57df9c60cd3560e3e997b873bac61234423426de658c98ce3dfb7deee9706f6ecb5190444e15c1ca5276fb877fc7ceeb10d8c7f89c1d74792c3a964ff19c2a632de5af0a71539b028c062ae26c93384c27628042e65ee1c7ca71dc918f8817b3a8fbf89c326,
0x12414e43338cdbea1cb20cebab259dde87e933b2ba8a2c0585e61feb2e973c6d5c9066d2b03fd81d210ea1f737ee1ba311728c1944b64fc3a20ee7172f38cfa9048544f606b250b0ec7d965d85a9e362d211710ce970297d8fbbee34fc500cab2f70e3f7fc7d32714ffa141b43ce48469633a6946ac7115d2745ce9ee377e734406d9258abdbeb473484c615e5b1abb871fbfe3daed50fec2e854a0e8ce9040ce95421b7659287e7f0ba5c173e2eff5737faf10932dddf6fdeb0c65003b5f7bb33a01fbbd9bc5fbb6b0c5b4038860f37ef76039941975a6559369047f04d45fb5dc95ba329687f4d4a416f5f9e6777b1ff795d650b722084259c45dd501e6f4d4f4ad337ec7e97eee79077f795ddc8c4a750b73d7882a5f70e3f7fc7ac632c171fe3e2eff56967f5b239217e3227dcb4f2f32d26cf410951cc7914ddebb2f70e3fef,
0xcfaa80857d03d3719d19716650cbf70d7897836f61dbee1c7e077dcd08771540ea10e1020aecbd32ccb862ccb561d33ab099750f6fb871f2fbfe3ecea30a8b0137139000d7e9f266d9f21f72e33e5563340436c18d82a076082086062b80cc372e22e019462f6f335862d6aece79e29f20670681e38bf7aa58d151025b7dc3bfe3d620fe3aaa66dcf90fb867d5dabe4634049087f336b82f6b686e91038c3887f448ca88ac0ae5fb877fc7c542f81002f93ec2fa0fe0d34033e907fb866ddff1ed7b516de1b6a4aee7f81b5965fa6de499361fae37af33d59ffb39204ec19f545536fb871fb287cbb16d15416bb16c75b033aa5d700621e54d1649710e233ea9e31bd237c53faf5f70e3e59af15ff1ebb80b8c11f317b27e1772f00c443230c4c615c30d39d4281b739c3b23af1e82462300f007fb865bc37b75c60fe6ec75142a2970b9bfa3d8776ae1b3,
0xe2d100da354f39a51a5a97dc38f97dff1ed68cd94b82e3dcaa0b10933b2b9fc7589c54c0fcfb9f2abeaa0415f30540ec0c674c11977b02c817e2fdc35e25e019c33a996cb9e33d81514b853dfd03f368d987fb1f81df73425504384083a82dd26f9a7bd5306339a67532d973c67b02a22c8eee9efe9d5839b4306fa81fee1e66ff8fa5cf90fb86319d2fb866ddff1ed7b510c53520569ef9a5ac42a633507eb8d4bccdae303b36b617ea5f4f40b518ad2383686b27f46ae2a217ed8fd2e4ddcd0f3a038c79c5bfe4e25acdefb719522c865e5c0bb0db24a1f501f4bec7e6e57db97652f89caf17165b9695764fcee0c40aa52fb877fc7ac819d1c5702d33d05c468268668a78c7807791a855343fa647ea0ff78a7fedc6e2852740f386d03fd8fc895d998bb0db986186b6fb871f2fbfe3c171ee550588499d95cfe3ac4e2c02a63cf6e7dcf9,
0xdf9699e334153dc6eb0eccd0d9768a7b09321a678cda08b878077868042f99cc942494c21c63f112011510b1342442180cb0b20b925f0b26bcf2b26434da4004043f83b03c03bc954341b9b8fa60d2b36a2fdb877fc7ac0586a267465d07b4e6586f1a08f19a19a29e31e01de492b0ee18bf664680ef5e25e018a7ce740e262071dc35ee3ee18c6677ee1c7cdb6ba61cbfe3cd09af6a25b66782f18a2dcf388b6a44d4a7b8e6fa49c4a80a10a70ce96432f699fe590f60d046fdd53746862eaa8b451b63c7391e01de1d83bc8007f08092a8e3b871f9847e25ac9a08290c0ef2563bf70e637567cd78a741782990f3b8a368341b861fdff1f3fc2fca9913ae30d01f73e7aa57c2fdb866ddff1ed7b514ded48674b8169ae23411e334353dc6efb451503c6571e01de58032e492a88de41c68370eff8f69c3e436e976bc5fb7b7ef8565140ff70e742ff8f86e27182a64,
0x58c55054ccbd3e659ec0a88f3372f84efa1c0b846d3cc1e6d12502e5b1f2f9fa6a02d6aafddb7cc06f8478c5542fd5aee1c7e671ae9872ff8f54c6785b696cbcfb98354e4d45e236d5f9781a88670591a90ce8fd2480f1ab56fcb4d6d24d1d61d9a72d0551cbb433d83451c53c64f95ae8fc47d16e2c9b86bc57fc7c8c2a03d615f2ee40f895e033a92037456eb4e65aa2d0478cd0ceb0d14f18d03f113413312c22056bbd57c95f4b7a71f4cb60da8c949b38e9291880eb2de9792cfe160a7138ee1c7e5bad6ff8f3bc69c5dc2f250fcfe160ab107f3882eaa057b0f6df301b96554a9cfbea8ce570afac3a620a9961420eabe4afac3b871f36dff3bc6bda89350671a90ceac2df969ccb0b23411e321c3433ac3b334565de37b09321a61e01de1a018022e4923fc8a8900b21223aaa9cfc432c4d04cc4b08608803ad39ffc98ac3b871f8dc19c7fd350b733a17e,
0x1974386827b081c6f6864d5a28db1a66a26a478c7812d86806192408d0651612ff9865903feffdc38fdff1e790f6cd2c3f1a3fcccb0ded282fc674811b36fc1f1f451d6579c7a1bb30d3d830c02f70d7f7fc780c953a97c153272be40b4fe2d22001fc5f41ac1b016c7607786006195bb129ad951d12488a2cbb871f19e1f267df771448cd7fb71047671237c2261dafdc46ca9907449544e04e44c088c9742d95ba575975f89fd89a817b86d98c392517fc7b0c2f830d2f90de1733ccb486593f85b38c56e6cac4b6426a51cbc0f140b5e45f45e66fd7a07b1171bfd1de6fc6186010788007f06b06c0168e89244500bd19219e4a44761c02264544c827205ee1c7c16dfb7945f4a53fb6ae43c4d488c84c4a96da522550c90a523a37fb719c9bd0de6afe3aba6d1c2db481c60cb6e1c857e54922727e161974a1401e4babbd877e2dcfb15535d8617ec38c346a42fdb1f1d49b52c338,
0x6c032ca5a2a9c770e3f7fc7c432c54e82fdbf6bf4e6da7b1f24b67dc9e8f080f6ff63e5bfa4490c48f3a07e398127b15dbfd8ad94472ffd8c80f65aec3f0b0fcc48e3bf1ac65a659b4159770eff8f3bc69c5dcb2ac459d464a3dc152f1249a2f49ed1e41eb3ef35ebc06daf22f32f422e2300f517ee1c7cff7fc7d943e93b98ea4da9619c17ac629139628e9e3103e8fb966e5ca98aa0b8ceb8925764705d8c30de98b61a6f638b7c0c6df4339621e01de46ab2ee1af1714dbbfe3d780551a89a90e3b871f38dff1e3dcaa00b95ceeb51722529f82d97b6f980caa9cb3c8cdd263e97f2f87acd90510810d98d2cd956395c6942866761966706729de1bcca97320f3cecbb871fbfe3d5325b05d3dd99d62ff1f8d1fe66597e7a467437b4b2041d434a6cdf0acaafcf38f4b89ad37acbabb857edaa637e0fb2d9770eff8f3cc2967c277dbf2d3,
0x14902f70d1628b37a3a473a05ee1dff1ec40824c44718ee8ae2b26bc6c0a402ba689556215106d98f976066e458e32c5862f91a3093abfc974844045e05e22fdc38f93d5ff1f0a18b63aaa5fed7924db55c3e4404666e5630bbd8299a94ac10cdc7f8bf06c53604ad008b790d46b0bd1a921411e0fd39d0e10df25339c2510a92475ffb8679c8b0574d98d90d946f535d7fed3ddf71a7326d1c770e13a2b8acad3682a402ba68a84cc98f9758e32c586912f25d211011781788bf70e3f7fc79f818a17b743732022f171578223a2d6f3a429273ab19bd17ee1c7dffa2236235c6c85bd998a499a92366e3ce4589b06cc55e359b28de93335d538be24311217ee1eaf7fc7b5d9e16d9ae987052cf9763b9612f8a90344234e2ee3421c6ff9969fc2dbf81cca0cebdfabe98d18b15dbfdc3bfce37fc79287e7f0b054b3fb6337f93dbf7c2b18c40e650610df8d79e9,
0x6de53bcbceca438336434731d2e94284dd76ee7679ee05eb4e2ee3c9cfb7ef7ce94a0089b2f8eea5695ee3bbd4ae3cea0949017edfe5f13e2ce2564d78d800bb9bcbcb19928de74ac9c6e682b86292e2ba97290e05ec7d2cfe564b10e6969d9d47118d16828e652433e8e288f27219723dc90ebff70e27389795930f35e02db0127737932c5869151cdccc95394923ba2ba9028d8ae981a8c2ff25e1b4045e05e22fdc5b1d551d32757fdffa0b7182f69e713a241292025ce3b877fc79595a6d04e326ecf975885443321b62a8862ba188fd1c7aa39b95e50904953a480ab0c4e3d5a260672005b8c2a7184234c17a56569b41625452cf9733250d0e1a0160bdc351cdc170c52125e1b2acb035ea9c6936d01313b860bbfe3cf8248017b871f1d05888ee8aea405541b6a225099930c65d869619d20b6bcdb40460a60836248d6f,
0x1d5f326ddc1e763f8b3b594334b3a8e131cd8bd8ceedfbc757ce3a09bb0e94fd7edff9d76974f7ce780e3b5ee1c7eff8faecfeb116751ac32921964558f4b05f1b1b5c274573a4b7e7b0b5fa7ea8ccdb36c3fc5f83de8048067c07e01c81d220443eaef70e948979082d689c80f51a7210a928085b9b6d7c5770e3f7fc7aee59d608f8063b5c2745772b181ee35e6bd39b66d880977b7412edcca58d86e43fc5f8786804806499dcb652540742614915d16346b0e612b0ec3b40d121421b1070b725458749593192987886fda4bfe7a921daf60e0be27a4bffdbf7d2c292577b09c574b1d1b09593796ca6e7867ff70e3f7fc7b433c9f11f9187578171fc76b40810e252c2aaa0932b9861521379779d8fc6a7006b48d6515e0ae7f2a42a226f2f89dc38fdff1e7c8841e18ee4e488c2aefaa824cae76f851705be5e9f2198638f7af,
0x1ab1cc06648dc12c49370ca7ebf6fbfe3df712401eb54ba7cf03be7444bed67e129124d2b2a4ea7e7023f2ab44d12b5da3eb9d9e71a7a807d84b4e09269cfb7ef7ce94a8fa9f7df70e13ca967f2b2a4e6bc6c067e9f9092e29c99ea1d62c73ee87118a5509dc3a7d7ba027e14fec7e0681fa9c5447c767f5210b73a87d8a770d0417ba3b8fc29fd81a07eb4d115d89e134f27bbe7444bed69594ab842763e6c511cb96d7b87cb49d7fc795937e35e37f36038022612b004dae6e767cb9f6199484aa7e125df584ee1d275ff1ea39bc26e7973322ac315114971f81f771613b8749d7fc7b1551f2922a51f831712f2186286cc78e8a581af24ad132d0ad979726dad232e2ae2072d45062d651870617a5d0122d02dc3654942f48dcdd92125242770e3f7fc782da71771e58b98ab6b4143f2c598703abb0a107c5021dfbb7ef,
0x11d4819cc18ee1f55a18528d11bf1af17018a9cd2d32ac3e3410e6030fc249b1f4d40585f552c4929f25e4229960d3f4623eaee1c0d037fc7b3f2c0714c7ce14c782c4c747fc821f00926e1c7d03aff8f5cc065818fa42aa88138a70a8e063c88d8e858a410ff3e0eaee1ac402cfebb89a80b0b89c3f38f5737f97aa83858e3d46c82f55b66636d9471dc36861242b447218f55080bd789211783abb31ea96775763e9c511cc5232f48418eda6d0545d104c4aaa9c249b871f79124bfe3d8b98a8627e47c5a1d58e4c3ef2f279debca7dbff314a188c761c974a1427127a2ce295b875adff1ed38bb9fbc1c12f21149d64b01ea35ebc0195d6e8ae6260db5e45d47803ee5e65d284834a0012123a0f32f424042e30047867d37d0971294d6a0225d203a03083928863b871b0bddef3f0d0fefa818aab815f435aee1c7c492ff8f3f23e2,
0x11f67e9f909e94b034971da422368e4d433e3307df2e564fbeac44ee4a71dc38fbcdff1e4b3f0f9c4fc8f88c381d5fbe39808c665aef14a00f6e1da712141e76175bbbf087df29977ec7cb60b50af5becc91b8258c763eb10a90aa07f5dc644858295e3c108135157f9ccb7e7df2198a18212fefee1dff1e7a8a48be0d99db5f277e4ad011d24bab51c52991ad919781b29921791b22c579a390624003f8358be836030c3b03bc301efa2921f12e7bfb1f1cc21844225a25c4c84aa23a23cf7d2812005985592bbdfd12480c21026c18a2921f12e0c763e398431415ec4421d81de5ea25c4944aa15a23c24cf7d2092a08c859928063b871f42a4281cc124d8fe0664a23a7bac3b33bf552963602df2e217ec55ee1ede53f5f7fc79c5728492653f35c45c014a69c0585a922c776e530118a59fe288a417e5bb5e6b36e1a8fba42ab89e96038ec4eabcbf,
0x34b34a354ae0aebb78bdc38fbc9c6ff8f3e23f230e07578b1cc05630633f996bbc528bc3b70ed3890a0f3b877fc782d88156c3d32cfbe2c864b3f0f82c2d620c30c50c13f2c30bb9df30d62f63f8bb0a0a21051e810efddbf7be63a936ee18bd7dc941616b11a3fca9209f6dc295a6a3a55b9f7db0a9121059dc2b107a5f97df63efb90ca7259f87c15541620c18ae7fa3d569a8abd8fe2dc6b1947a045c712157cd5416212b2ba4e2732efd853ee1c7df7f0a1051f95b85020f4a582e2d24d20d1c5392cfc3e608fbee2d488cc3b7974aca7dc38f8c664a2358c75d2e9eee44b3f0fc2dcb9cb1f095675147befbb794fd7bb9464fe717de5295e8ab82b74b07e7f590d3e71dc38fbee294df8d78b80e6969ae233f4fc84f4a581a4b8ed2111b470e61f1f7da107dff362e52458e62aedd27404733f40abbdf7dc3,
0x7d8d7ae4db3ee34a94fe16797e1672010cf00d3785e9748801c433ee193f214b469c5dc58e16a24e4d8c2330c4b006e51f8acce91c24b48ac1ae9659ad9661ae0d38cfb871f81dff1f11b5fa736e2737091477d72319c5485034fd3fa293a82dc82fba7e068138a81ec7c16bb8fbb1731514e0fa8e54b88bd8aefbe9c5081010bcb4a53ee1aeed0d7f9d148a53e3b8ac8ae9a25554e7df79ff2faf39f6fde63147ee1c7d788877fc7af01d416e29a7e6df67e0b1c7a9c59b97b50a4f324c1e037aa07ee1c7d77b492cfc3e9a80ab11278a8511aacffdb38be6279145e254e7f05e0078a6631de977dc321dff1efdc7dc808abd2aefb867faf15ff1e7e0bc02921ec7e23a2d2ddf89d57b8769bfe3cfb9010e3a5a2d2e9e74569dc38faf15ff1ebc0293f0e2e2e23b4ea102023e4e3b8629bfe3cea0b722e9f69,
0x34ee1af1716ff8f5e03f014a9770e3e9f05dc9c14287149d8d788a497817e5b90770da1a124b3f4d485ac42a01fe452273a220dfe56884163cdcc9544dba13b2b869bff70d788877fc78de2f01f80a737b7f9591d153e13b871f33dff1e4b3f0fae518e4ca34e2ee02a6a4269f07ae22c72872e0406efa7d6f9b3fc561482fcf71afaa9b66fc7dd01c697e018ccfaaf83855e98040e6f737a33dc89f260fd5885403fc8a44e7444184e8e3ea0e163a6025c9de8433bd09d5de3b90832b5137084ec7df733b173150a52ee42473a12f62b99f70e137fc783fea7dc7e0a5d2c84527f07d8bf0b9804ade0185f217a5d05a08485b893a0e1638eb20fb4f3763c3042e2850a90949488e8763cc56109d8f97b17915ced26fdd08140d0a4f187484e99c733b14fb4e19f4ce295380ba50a0d19e89ba33ee1dff1ed394ffd4fc24229,
0x1d65d95e083a5d904ae98ec198f59c83b1f2f62e22bae770e3f7fc7ae59b1c64b3f0fc2d541620ae7fe8b606af6ad787dc54c52d51b19b738f63e6e111d45e6f847005bbbfd1dc38fb8eff8f6c0d5ed5af16d0fb9789780ea29e565dbf78eb2ecaf0e3d8f976e388d390d1a5c12b9763f46490e6e3d8fd3c2b170750aa1733b7c24aea7c3ccdc0ffc75882ba68f4770e3f7fc7ae5021b0357b560e6bca143ee60c5e25e03a82de9ec10c0ddf95915a1287ec6c1bf81bf2e77b7ef318eff63f11aade66e07fd3ac45676751ad218c3a92e770fc3955ee3eed2ec7d3915711bccdc0fe97c75882ba68c2768fdbfaf33b6035e4265295e8ab820320e03e432e50338ac9c8a19f70eff8f05aee4241e7594f34ed756840bc5955e01496efb5f9e734b34a354ae8a303f09dc3bfe3d5c163bbf63829054a7dc809a5,
0x1d1dc9dccb38f2b89b9d9cc11621689c8347085b9d8f937138ad9a7578c4ef1d3e0bc92e9e158b8d59d41d65cd0f3c4e3d39f6cee4f25c18e77a617997026e35b30c1fd83c7d39e771f5c7e1cadc4ee201af1b0126974f8b83accbee4a8b73b89799852693d8ff6c7526d5b15e34e77b10093b394da267c93d8fc962a81da4cb9a160aa93d259f87cc13a3b1f5195d54303b1fc0b8db01af3a3100a32baa838f63fef1d4a915b15e34fd1d8fc475179d16154aaa815f03a6e041d39e754770e3ebc551c0cfc2f02da6ae79c7500b20d3c33429b56c06bc2b4edfbc7597657871ec7cdc223e390770eff8fd2b8e658824b3f0f82c2d620c78ffa3fcf6d43a9ebfbfcfb97fb86bc551c09b72f058cb72925faff70e3f61bfe3cfb902178aa38160e5e05cada30616e750c10fba7b03107b7ef,
0x3a5f2d7e9e852578db88e798ef79d258802ca794b3fe9cf69e749bcbd9ca88cc9512867fba56395a892f3b871fbfe3d46579bac42a644134427e2c71fcb79a19b9095a086769cb01596649e4bb871fbfe3cbd8d19af19b19ba4689f13cd815d284566653ae5e8e09770e3f7fc7fedcd9cc9c79f99779709af94d8bf9711b017898f9c21aaf031e18014d00e9e56d3fdc38fbcdff1ec39cff96675b63f2dcca602392a92cfc3fd131c320cada7016165793cedadf32d29977d03204e28dd293f975c8742dd431e2d7c043be1b62481fd8f9b844631d3ccd16eb7adfa5541c5940a26e69e659482763b655dc3f7b0828c079ec9d89c29969da616870614878b9ce320f70e3f7fc782eb999688c624140e41d468516d19f8ee70b4b1f734a5c5f68b9b2e558e62aefbd46572ba99868e5ae6905b0874b8ee1c7d02016b4cbb9815fb872b,
0xe5d1c1139450ea0ad4bae7b871fbfe3d6336e5d9f166acbb3615944eef99f70e3f7fc7ac33a6850bbb6ec30cd4c34cd920d1c1138dddea3897c751c19c214b8f412379dc32579508dc19ce7db7cfbf1d4c789b574cc9ed31dfb9afc9d0f1b67a8715d47fa5d225dc363033b1759c5802ac544dc4e3f71ed50f50a35f939a436e42713d47845d45d233eac42a668dfb96395118e67d51cdd62163b46a1dc325ca3f1fccbcfc16395c1d33763d0a2a20dc59ca61516089c7c9ed4d23e12224144f33b60ccf522c1e770e3ef24a73edfbdf31d4c789b5861b85743da63bf735fa736e23388b7e953a25d252ca88050937171139a73da25dcbd9d511531fb943b877fc7a8e6ea98b1cfdc4ae1f49ef0367f8620c8467cb34b2cc80c74b30c7873479c4925dc34123892af10a57809770e3e4b947e25e7e0f273edfbdf31d49b5865743da,
0x8d839d9f70e3e5181fe2d387e073588b38b00553b09b999ed64f4f428d7ac71be27e1b653359f74d23e65a807995343d43be2a947b1fd1fe4753fc4e2c72b81ea59d8ee9ccbc95117750a28c4b658df50db0e7b877fc7dcce6d79b680883c715a67cecdc3e9a1418c1b9cfbd62146371244f847587a8594f98fb0cb16e7b867fbfe3c9b51cdf6e63ccd4b44cd8b48745efdc38ff2dff1e7514f3da1d4feb14564fdcd78d81119b83783771cc6e09bb3e5c1bcac52f273dc38fdff1ebb8dd4a32bcdd42dd85d969cbb84f38cf8fb1a49a39a40e7b871f81ca3f13f0b99cfb7ef7cc7526cf69afd39b74ad11e64efb9edce200b286e056b116768c735cf4ff13967cbbc9511fee957056a248af63e872ec7c21c62df32fe12d8f3b871fe563072c5195e6eb1cb104a9f8656ba79b999c42d707fba4b71ad95a8dd09291d55d7,
0x370d8c075d1fe58b8f518a9c321
]

private def stream5 : List Nat :=
  (List.flatten [stream5_0, stream5_1]).map (decodeChunk 11 256)

private def exportData5 : List (Nat × Nat × Nat) := [
(1344,0x6008000080480000,0x6),
(174,0x20000000000000000000000000000000000000002668a440826010000,0x807f),
(195,0x200a00000000000a3,0x4f),
(217,0x4000000000000000000041a0082009410000,0x403),
(250,0x67a823200121300a,0x690),
(251,0x110000000212403,0xf1),
(197,0x40800a0000003002,0x18),
(518,0xa0809280000,0x20),
(607,0x18005000000000,0x4),
(220,0x200000000000000000000060288801200b,0x411),
(334,0x20000000000000000000000000000000082808098801,0x9),
(352,0x441000000001950c,0x40),
(528,0x401009200c209006,0x100),
(536,0x68202c,0x40),
(230,0x200000000000000000000000000000000a0809098801,0x109),
(443,0x800100001020102000000000,0xc),
(219,0x68008000901088b,0x2b),
(353,0x811a000000000612,0x1a4),
(342,0x90815094100,0x264),
(423,0x41c0000081800000,0x4),
(539,0x4a4000000a10000,0x1),
(540,0x400000000000000000000000000000000000000001e0020001410000,0x109),
(480,0x40000100001150c,0x60),
(523,0x4000000000000000000006a8002004010000,0x109),
(204,0x1680020008010081,0x115),
(359,0x602000000000101,0x3),
(524,0x400000000000000000004ea8022009010001,0x3063),
(228,0x2008000000000000000000000000000000000000100a0000000000000,0x18),
(176,0x40000000000000000000000000000000000000000000000000000000000408000e000011003,0x19),
(185,0x6a0000004c00000,0x1),
(183,0x908410c0000,0x40),
(247,0x4010401,0xf),
(286,0x183a4022080800105,0x207f),
(289,0x8000000000000000020000000000000000000100a0000000000000,0x18),
(320,0x42024a0000000002080,0x3),
(52,0x200008822082000000000,0x7c),
(158,0x18042105200121002,0xf08),
(73,0x4000000000000000000000000018040005000000000,0x2c),
(418,0x10000000200000000000000000000000000002000a2008010889,0x17),
(173,0x4010150000000000,0x7),
(369,0x8204c4004c0,0x42),
(466,0xc60000000a9,0x2b),
(470,0x40280c20080008a9,0x409),
(479,0x10424c000829,0x43),
(545,0x100400004401,0x7),
(548,0x104250200000,0x5),
(568,0x6682025,0xc1),
(577,0xa080000001c00000,0x30),
(356,0x2000000000000000000000000000000000000000000000000000080088210c09,0x11),
(590,0x10000e5086db000f288a8,0x9363f4),
(599,0xa010c01,0x1b),
(601,0x480000001084,0x1a),
(609,0x480000001084,0x1a),
(617,0x4080080000000881,0xf),
(313,0xc200420000000240,0x1),
(551,0xc212000000000210,0x0),
(42,0xc010a01,0x1b),
(626,0x480090040000,0x18),
(578,0x3000e000000000000000d,0x47),
(597,0x502050200000,0x2d),
(603,0x848000008440a0c0,0x24b),
(318,0x80010000baa01a2400000000,0x2f28),
(272,0xe618529406050784,0x20406a),
(458,0xc63c56848f050f8d,0x11340329),
(550,0x10040000000000000000000000000000000000010050000000000000,0x18),
(549,0x200000000000000000000000000000000000000000000000421011048d050c01,0x9),
(198,0x102400008204,0x2),
(477,0x680020008010081,0x5),
(214,0x100000000028400058281,0x23f),
(203,0x4c100804680440000000641,0x3f),
(22,0x20080000400010000000200000004000000000000000000056b806040d010881,0x25160b),
(226,0x41c000008100200a,0x10),
(241,0x400000000000000000000000000000000000000000000000000000000000000000000418000008101240a,0x50),
(167,0x4680460409810281,0x40b),
(175,0x600060008010201,0x7),
(193,0x1844840e003002,0x6c8),
(142,0x200008802083400000034,0x787),
(62,0x6020300000003002,0x0),
(218,0x4a0802040e080e84,0x2042),
(233,0x100444010000,0x7),
(23,0x4fb856040b891e81,0x1814443),
(243,0x100610840000,0x2),
(163,0x44a8500009080c80,0x8c1),
(13,0x4eb856000b891e81,0x608443),
(269,0x4000000000000000000044b84e0009091607,0x142041),
(29,0x4000000000000000000046b84a0009093287,0x282089),
(209,0x402000005220,0x3b),
(271,0x6238502009085b88,0x14ca),
(259,0x2028000000000248,0x6),
(162,0xe088000009880000,0x140),
(192,0x40000000000000000000c0a8003009090000,0xc11),
(132,0x4000000000000000000040000000000000000000c6b856040b090e89,0x380a247),
(34,0xc2184e0009092286,0x21424),
(180,0x4000000000000000000041e0402009010000,0x411),
(246,0x8680020009010201,0x7),
(237,0xa0000000000001,0x0),
(199,0x60006000101,0x3),
(254,0x9a28000008090881,0x50b),
(277,0x11c001480000,0x1),
(261,0x1e20000000000821,0x91),
(171,0x4602020008210801,0x20f),
(282,0x1a0082000000000,0x12),
(53,0xb08020009010801,0x5),
(114,0x8180000000002003,0x39),
(141,0xd08000009010801,0x5),
(130,0x8000000000800000000000000000ada02aa409810aa9,0x1c6c04f),
(11,0x40000000000000000000000000000000000000000000000000000000000000000000001010020009010000,0x61),
(36,0x40000000000010000000000000000000000000060080a10084100c1,0xf),
(47,0x804c009800,0x68),
(143,0xa190000041800000,0xcc),
(147,0x2420023000001712,0xa4),
(153,0x2000000000000000000000022000000000000000066aa06b00a818683,0x2005947),
(43,0x8000000010000000000000000000000000000000a1008090289,0x17),
(196,0x6e0000004800000,0x0),
(205,0xe6b0060001810600,0x10c4),
(117,0x100000040000000000000000000c0b802a009893483,0x189045),
(146,0x8008000001082403,0x85),
(186,0x40c000a000000000,0x1),
(207,0x100010000000006030000,0x3f),
(151,0x462000000206,0x68),
(177,0x4090000001a13443,0x4c1),
(184,0xcea002200b092a0b,0x40a41),
(221,0x201408500000,0x28),
(41,0x200000000000000000000000000000000000001fa0000008010801,0x4c5),
(72,0x802c0000000000a4,0x4),
(9,0x40000000000000000000000000000000000000000000000000000000000000000000001000000009010000,0x19),
(35,0x6290420000000000,0x0),
(74,0x1000020009010081,0x5),
(112,0x700840005c600ca0,0x612),
(124,0x84c004408002000000820000,0x20f),
(118,0x4000000000000000000000000000000000000000df9802001d2108a1,0x330035),
(119,0x6000002088240000,0x0),
(131,0x4108220009008800,0x30),
(135,0xe184000001800000,0xa0),
(136,0x222009280000,0x61),
(155,0x51082200190008a0,0xc2),
(157,0x7000220000000821,0x9),
(164,0x10080200090100a1,0x49),
(78,0xd998020009210883,0x1211d),
(145,0x210000000000a000008080,0x3),
(161,0x183808210000,0x91),
(165,0x2c000000a4,0x4),
(166,0x1238000008a5,0x359),
(21,0x100000000000000000000000000c18c0a1089810881,0x1008b),
(68,0x4284068000000000,0x4),
(110,0x41080c2009210000,0x1),
(123,0x100000040000000000000000000d79c122009210081,0xc8807),
(125,0x8410000000000401,0x1f),
(149,0x428402a000000c20,0x0),
(104,0xd18c0a0009a00000,0x1010),
(30,0x4388000011200000,0x5),
(67,0x40000000000000000000d184108409510000,0x6061),
(69,0x40040c400000,0x18),
(80,0x40000000000000000000d184188001010000,0xc0d),
(84,0x40000000000000000000d38412201d250480,0xc021d),
(28,0x43081a2009210c00,0x204),
(87,0x4080180000000000,0x3),
(92,0x10c000000000405,0x5),
(101,0x838402008d010889,0x155),
(88,0x828000008a0,0x2),
(44,0x200000000000000000002000000040020040000000000000d794120409010081,0x822a7),
(51,0x82808600000,0x2),
(89,0x1c0082889200000,0x8),
(94,0x8200020000000089,0x7),
(99,0x206000000000801,0x3),
(12,0xd36072a00d210c89,0x212025),
(54,0x1d01e0009010809,0x689),
(33,0x8690120009010c89,0x262d),
(75,0x11d41a0009010c29,0x1421),
(79,0x8280028009010908,0x8),
(58,0x91001a2809010889,0xa13),
(25,0x200000000002000000000000000091801a2809010801,0x285),
(46,0x1000000000000000000000000004180182809210607,0x1021),
(1,0x20000000004000000000200000000020000000000000000016a0000009010001,0x93),
(3,0x20000000000000000000000000000020000000000000000000a0000000010001,0x6),
(15,0x1200120000200089,0xf),
(8,0x2000000040000000000020000000400000000000000000009fb01a0009010881,0x16840b),
(10,0xe18002108100071a,0x4088),
(5,0x10000000000004000000000000011040a100b010981,0x53),
(0,0x2000000040000000000001000000400000000000000000009fb01a0009210881,0x2d0c0b),
(2,0xf1803a000b21088b,0x82169),
(4,0x9f941a000921088b,0x143069),
(6,0x91a01a000b21088b,0x22169)
]
private def exports5 : List (Nat × (Nat × Nat)) :=
  exportData5.map fun (i, bits, signs) => (i, decodeClause 343 bits signs)

private def stream6_0 : List Nat := [
0x3c0689d5d3fa73def579d7f765bbb41fc7052338874cc14d5510689abf6fcf7b9922a828812fd7aae55d1fa517397dc890d1357f3defef2baa91703e7667ed60895afa3393112f933a31256e1bd49422bc0689abd9a161227ebe5e8f49da1799791780d02293b69dcaa557919d45bee3346c8c27733476d54a338b195288fb1eae29d0ebeae99a355f2fc649d791f5752f563d458cd9a355fef2b9702a9467277689abf9ef75a4668aed9ff5e9d0fe13c9d2815450b642d9cb3185be3175351eb1e45fd3f5144ae47b47407fa626a2dcd8e72d7a9a4c715396d579cb27751613a8ca722472da271fd4d6df9ef7aacb51ea6d55f586a3a8a7508fd1033b2d732d4ef2d832e1cb1cc6eacc50ad1888ec3a072da26afe7bdedf989ae118c2df18ba9aae2ae2027b3d605532791504ccf68ca83a286a25a661cde18ad7e2d9a377b4098d99a6f1bdf3227e4ff0f0139506848890668,
0x5121fa4dfd7da5397bef2bc6929518c0546f72cb70cb97af1329ed3c744e9817f1727e937f5f618778a54e38a0d13dbe6f9ef7a605c9fa4dfddf5e7f161877881719c42975ff121a26f01cf7bd77ebd3a1fc51e3c0689abe40b9ef77805dc890a209b45d65d4a625f9ed20ccac58a02f780d135a42a04e85fca745caee7e9ddf5f66169565d4c5a26aff7b5915d4a98a490abbf4d1408d68d6d441aaf890edfbe9f9678a80f692a83a2e24354aa2417f121a27b7a9a8907126687105f902d13e7bde981727e937f77d79fc206ca0e20af16152d121a26afe7bdecea3aa63d68f0a80f68fe10665eed8ab4c7e85f09a24780da4e6dda9618f52a690337f77204cd1a72d3f0fcc494ec275a6dbe6d9a2bbf5cc70e5b44d8c99a0db6267803961bed98c7097668d1357bc044873defdb552a20a2ec49af8fd9ae97d0a7a998a417cb77a9437a942,
0x39ef76b22bcdf677352459e99a57eb6049be2a7e8680648bccbc0b75470bc879cd45076be635bed2dc56f1ff8fe0ea06822b1ad90f9ad0848da367a26ef055569eaed08aa8a51a5a9ca3e616a382b66046c6a943d055c6cce2b654ea302689abda89af98d8688f61852e35a4cb02689abf9ef73181bdde0aa94b1812d3f5b4225705db35c223cb817025096eab2b7856d45d27d260d68d6db3d1371854ef0b76b6ebda89ad1afb0e436354d2bbc689abf9ef72aa52cb4da118132e95c176ce66b84479702e01fc2972dd2de1fe6b964c99604d1357acf4cd2b604340720690a1d042aa1e8696531a89859af98d86a6998614bac9932c09a26af6cceef9ef752e98c3f8bfcb8b8a56c86cd8ca56ca6069d4842778604604d5a65869be2e665387aca75cd4a0dbc06bc255a4fa44f4f74f81cb69b6be072cf013f0fcc494ed699cbaefd731c72f44e241e3cf7bc503181c58b9cb,
0xd71d420f1fa3a8d8a347dd583c0689ecf9ef79f87e6354076c0937c5248c1f92f044f50c6cf78b892d6604d1357ecf9ef709ecea3ac0aa65242a059e999ed19506d44be562a4c6f0d7afb32742717b95f865221c7fc6042f0795715a68d4a22abb80ec3cc674101c7e939d2c242fd45cfe22b1ff91a0588572130899e3b67a27418bf87a87e4c091561e63e3ce74aa0cc09aa5161c86d1d8c09b1a8399155dc0761e633a03d4d2c243ff0fe0fd3c83e80c423923f10e10e689abf9ef73f6b40d2d5430d11ec307f1394c2c5e0f7bc2dc2b67ba7deb0e198e62fd42875f5b9001c07e48b81f222a4c41ccddbd4d6cecea33d767aaf552d9dbe527367aad32c31ea5cf17339bfbbebd2b98c3bc982ac87d4d9e89b6073deef00d11b329c3d5aeb2f4e8d7c53437fe60ea585bbbc3021fc48f71666afdb3d23ea50ebb8eef1a26a5cbf9bb9fc716e26b0c09a26af,
0x13be2f8e7eca51a552d481a92012d13744cdb98b29b90d3d135b6e7bdee7dba7478e6a26bcfb0fdb4aa56068428469908ac7ba9be2cd39742cc8caacb341013f829530e1534f4b58b2169bd7593290149f4341b63dd6a3654a1a12f22f03c7689f3deebe0a488d8b3cbe447afa1fb6954a804b6cc0cb6908508d321158f013734e5d23c8f539a952db6fd5698d00c90ca4050739d64d50b582ab5cb44b613334a780d7782dd1b344f67cf7bd76cffaf4e87f1c5b8a1a4c6b84b808d81f989d98e6cf44d1b39ef79be2a7e8f00c8813ac032128ea98a80f58cac7cb4cc798b33046cda9a3d4d094b26ee40d20b4d411f95d5e0344d5fcf7ba1b1fc295029d2f00a3aa62a03d4f6a738e80ca6c4be49e8b78bed8b77a5f878ea4c80eebe5f17e91b25e88b91b344db018caab3d7e7bdcdb5f0a6c2a06b6674ab8ebcfe1e6912c3a649e3b44c27dbd4d1eb87374ee5a65ba5bc356,
0x344dcbe7bdd9d1b93b76709d54b6e6179aad3a19c909ac11899cbd1357b7273dee7ecbe9815f2426a6e626629bd31215d88a629b93557b5ac0a8a09cf56e4deefaf72e5301b5c8b45d455aeb5a11a9689abdcbedd9d5482730bcd57b736641e4e80495d125ecdfce5e9a9293397695ab30da1397a27cf7bcdf171b93151e51347ec6a5a27694e5b5141ccad79b321a3cdcbd132ddc67b478d534d811656a8d74d7ce5e89abf9ef73963fa36d7c1919cbd9fd4fe3bbf5cfd179972c89d16423529f87ea80ee4636b3163d263c63ed9e899a7b5d3a292454d499a16d9b926e5411e47abc4e81878489908ac1681b043e352d135a6324329cca81466314713211582d041087cdc9ba552a0133469d71e7055790f69780f53409badb689afa6257c9008ebaa51de34a159dcdc8f6b6e6a5a2669f3deebe16751d531ea540a48b3c7b46523d875263d4b50,
0x36aa2ed817e833d0410d1359e89016fbf40a6264000f92aa0200689a922082054550016fae082751d7317253500f8b542b6a400d6e8aee630b5c62e890da8bcd0d1f7b6d59cb784ab49f494c0627a7b9f027c9cbd13e7bdcdb5f072ebb67fd7a747bc6e6a3c80ca4ff1ee9cbd9887cecc71ef368f2d717d7526b17597e6d4f75a276ad63cab434ac05f4c0d45549538275f2a28f7d3f54d62f6f57c1f598ac26e6d1372f9ef798cfc3e4a766a52980b733742eb2ea59d3c71fb2fa2f91e716fa372f44cd3cf7bd111f951f2fa16ebe4f1daafa2ed89ba37bbebe2d157685694a4ddb5585a240afcdb9b9b44d5fcf7b84fb73526e4674ebcfd99c97d2a3815f236636e05cf3a9b8b704b1368d1360945b7f1650b66a5aabdaaa921a76ea38136a36699c6e4d1357d862a9185e6ab4263665986262bb12256c446a5aaf35272e5301b5c5d45d6a2ed89cb,
0x26af632e7bdd0016794932a2dc566340a5b67ca5cc83a5ca09d59146192a037832ae429330e7a8b8d090594ffcf23f84b455cf20fa08fc310801bb73d6a6a6ea4d078b291a83ad9f87c94edef2d9a461500c60c5897a7e69096e59ad1359ae7bdd9ff5d0296c9fb9842c4e698399394754cca47a9501d04e74502b93056e58216a3d60f83a572d1357c304e46f8d8a2f09087c875a9c50689f3dee13aa754d7acc616b99696c1973756628568605a8bff72734735a27cf7bac01eb534a354e318f5ad732d2d832e6eacc50ad0c0b517f9cd1cf1ce7e5fbb44f9ef759e5245fe8ab004c6b6d717ca59a8a08b46029b9eb1e413bf75b6b35a64868073ac8acbb947470631169b320ffc4b5141a26b34814648a4c680b647383995c81a40a828a946734630b60b5cb35b37c59ea5411e45cca9cb34653a0a7b0f1a9091098ffcb35a800cffaef789e48202df7e815121aafb5c5d45d6,
0x4db018cb9ef75dc68a9b4b7ab78d9b965d937ed74e86883994c04e6a6e1002cca7d227a2f8cfb67b6b9310f92db33de18c12fef97aa24400db20ae6b6459a09cf5344db562ec94c04e6a6e1002cc9e127d227a2f8d11464b0a45d9a26afe7bded72633f253bb3cb3a18d5c99feda002006f3e8136e5fedd4a95cb44d5e5f85d4bf919cf92bcdcfc39f3fc32825f9fd1ccce29359e66cd99e2801aafa60a2d7fb7419ed1cd689abf9ef7ae6b207de55609d7c1e4ae5fb74e836e9f9d97631333edc9544aa87ec7f5f4c0af91b358a3125bb3113f11766abd0a2a33028685d9ae5cde37d3a1760e6530139a9f489e9ee33e72f50427e1fb66253b7bc91825cc60c5a9f9a425c8e6b44df7b9ef7b2089064659af0e550d0fc8c2bccae4d7cd74800cffae814b64c202dbf73071cd28ea99398bb0f53a09ce32b0530452541d1ce02a9f2312dcd205d9b4d93f5eb83ad,
0x2c8287abd6b29351415a5052c5213195e3c7a3ceba02b44d5fcf7ba9204ebfdb7a9a97e3446003bc2bcdd8aa4cfb77d232b6a1aaa0ce5da6a8fd0d32b1989a76902980a8e2a19fbb55ca633f0f929dd5004eb4db7b4a89cef2c31a29c6fdcae5a26af6e4e7bde276be6ba50ea922bc541705a71fb2fa2f92361e722ca14ed1ba3f7689f3dee7d8b395bcbe9975f254e626b0a6e4daa094aad4324b1e23da2b6bc95cae7dbb384fb73bc68a39a72d5cb5af9aea2c969961b16fc4d15a27cf7bd6f5141f62fa2f92363967dcc4d47d855a24dee19cbd59e57239a2ec572defdaf9ae8d102751d532b94201501ced1a9e7fa90a40862b4e572d8cab4ab24a3d87b52572d8b2400d72d099cbd13e7bdcfb2d438a479fc1cd6edea68f53bc9bc592931a2689f3def4b47d8568be8be479c8d8d307dcd2ce9afc62642672d475b45d9aaf09d0a153b6f5351fe2eb42b2a339cbd,
0x72e633f0f929dd5004eb4db789cef2c31a29c6590e5e89abf9ef76e47e62c83f65542ec5f4a1af97051b23363d285479bd1d46ee591b625d52d47e6d1357c7fcf7baf85492871c428cae339e22e03f69a45f446c5f22ecd1316fbf7e22c82d62d4622cbc6754931358c312164689f3def5e45d973edd9c27db9de2c03970147347ecfc5a57ee57ee1e6efcce5e89da87179ef723cfe202b649a4734a2be1ccca8f7eedcbe2e2c96996035cb5805a6586c5bf1397ae38b2cbbf12c01795ca6a0e8d8a293057f95b2c06abe9498a33e0aaa50d6035678bb0e685befdfb9470812fc540b008332bfe2d346a176689ac02362fe714fe160344d5fcf7b84f2fc688579ba56a4deb7eea58d5d552a7b4a339d63f4eee750fe38afdda26c085aca80bf87ed61d716068f019c214ea4233f7697677e2dbf728e1025f8a82028e768d4fa48862ad82ecdaa62aa2a08d4,
0xd36d7c2968bb0a3b44f9ef7b205f02c89f87e624a7613ede273bcb0c68a280d5ed4fd909aa2c4c8446ccfc4c48c44501a27cf7bb721f656f58ed2aa250051c6cdbb940689abcb239ef7edd9c27dbd671fb2fa606a2be40bacc31351e57b3e62964689abcb239ef759eeff6a7ec84cbe8c4d47da32f91d759f59516e15e3b14ad8af304591a27cf7b9f652d544ad2d70a74309d5536f53559c591a26afe7bdcfe8531fd6ae596407c94cc0d1acc97dae9751d6ad3a1c61397a266daf81dd502d31765a539252d257a2b094f1668be947af95a419869645cfb7673309f0a102c8d13e7bdcdb5f046cfacfe7767e94e4bccb9e8af21f65721cd5282f05a821119845565ccc344cbb39ef7a5ae8a54fd294961bbb2f2bcc15a54fe46519765d9e01800a5ca3f8746cda72eee7f21f2067105d9b478b3d49c955f088a9f489e2c8d13e7bdec80db5f0572e5c9,
0x35135e86c7d95c161dd7b97a78c5bb8ca0344d5ee5f3dee50161ad4fc253abdad9020e2142f83235b22df313385731728b232acbb392db8134689abf9ef755609d7f8bde596c00758bb9a34213013030b6afcfe962be4798c9cbed9ba4b292fc1ea45d7e90f91909a12b10f089997ac39d766dfd0eb0eb34700709229238618d1b4eb987a0683e5ca68cc344d5ecbdbf3def6cca806147f45402dadd7ef56afcb7911107a0629acbb2f4b227e1f253b91809e5896136fdb16df88b51889e6c486cc591aafb6c5a45dcb22cf6e07accc2c61646abd5582779db9852742dd7ede6b791109fd9bb5a3ac2c8d1357dab73dee5007e0c6d29d5ed58d2c810d90a28a17c2d917d2a347ae63857c9071728b73ae5bee3856d796f395deb24b203e4a13aaa1936dcff2b46ccbfbb9561406db615b46514ea88b2363f149404065251d664beba8c5d18cbc113c53a0e9ec280,
0x6b9471334ae75073344cff6be74b9ef76a43b46a65ccb022c8d13e7bdd5dabc1671af3fcdaa8a2963576a47505345546a68fd2b0e6689abf13cf7bd6028c96cf54cb3ca487a9504ccf69e2d44835f25266bcde17db17094363ecb40dcafc2aec388f3caebcca8cb28a1ff073313a13eddcbc4bef5ab27407e62766a589d1346ce7bdf12d44d7a1b21a1f60cdf3681d5b0e5c2ebd701440ef2e7dba742c66069fadd4214232c02de4ec3f11b062744d5fb7e7bdcb20b75a6586afe3bc59fc54d1503a6e76017000d9f6626e1a8bc4e89f3dee8d99b2c86a26bcfb2c3bafd0a874bf65d1b35699618ef17534a9caa53346cdcd940164689abf9ef7f795e6eaa4590e5985e76acb98b94959b32e32e4397a26afe7bdd69adf17f8a01801a89af436b403ec19f55f361c5c13b0c0547108c630c0c591a27cf7ba774674fdcb30aac1772f44f9ef75a6b7c280,
0x4261238effd1582b88dbf628317d1415710e3c84073c62fd1132322e755ea8013bcedcf54adaca6f6f8c44648b4cc48b75470b78ffc74d7ace941a2e771272d568f09011cca67d227a7ba7c9f0313a6daf862573ebc0f3f8f794e947989de8ae6ce4b49cb9d1cca4a3ba3ab934fbb4af45e2b3c861dbebd4a8ef1c6b9d13836e7bdcdb28e3eceef2a735f5aa0524a50516ed9e12c01a7a399dde89f3deeb4cb0c770f89540f7651c7e8bccb934d73a279be7bdca01a89af3f63ec19d87257bbebe7f22ebeb7f9c40e6689e279ef7f5e077bca741ccac051d531ea5407407b4f16a26bd0d8fb2d02c3867d555be6b3169a121fc86d86c10f115093313a2613edea68f5318552c36b22bcdc731f7ad59b98c33786ccc4cc44c48399a26afe7bdedf1698fe20d8731a89af4363ecb40b0e19be6760b828e073344d5f373c60ab8c731760b210dac3866f92e2,
0xd10b50d197f8c43013474043ff2320a90d00cf21f25513c0a968e123f7ee3888e5344311a269d0b486cd5d1ef51c541306c630898a65ae40a5b05b215cd1357f3dee7e87f0c8939eed9094754c7a9505833c5a8a739699af362849f64c6339a28aceec7ca34c790ddddeabc27dbd4d1eaaa4d64579bdbe1702d30ae77706d318ce41a2a2b92c8d071ce927b4cfbbd135f4e2af92d253845457344f9ef73ecaf05f45785f28ad38777a26af52459e8aae5f7bbb51d605531ea5413355d831d020de2d446f07a8a4cc3b5f8b84c244c65ccffcf954f1fc8ca1fa79047e7d01885ce89f3dee6daf804fb7a9a3d5548c60af37b6472e66ab9bc324526a38836956cdbff1b358328c0d00cf6557cad3a5843a98d7d9a11f297e1a211f9a3070aa03bbd1357f3deebe0a487e8bccb6cd44be4d7afb1f64c6868bf033efc5b5be9ca054863132e54754c7a9501d020de26f0b4c7a8c3eef8b,
0x4a7560bd90225d59c0313a26afe7bdf675d04d1893f03fad5ed65231bef5735902e62ab04ebe0c8d6c8b945ef3b75cf6d96aa47ed6acbe92b4be4bf610670cbd4e62a07e24a8b73f5c62c62cc5c8b89b32e744fb74e8aa4bbd8b11f3fccaa42df32d734bd360cbd659d6654d196121085b60665eeae52fd14352ac155cd8e1ea30f7fd249753029e94e23f5e74bd4007999777df88dc173b891bc07a745c91f3e913c67d3dd89d5f023fd77bc9fca3c23f44f9ef759e4ac3e1f62fa2f95830557e75c47c4f4ec47e89abf9ef7ab459a36d7c173ebf76fbc2a4a3ac0aa63d4c360c740d4539cbe4d79bc2fb1f61f96e57e0f29eda1816a06228a01e8f8904568285778ae23945573a468451504311a2795824a7ae7bdce814b0fb0fc9eda0391f17e889919057344f9ef709d7fb6e7ad4d30015d548c6156619bc6fef58ae19c656bc1752d3a583f25d85d6684860,
0xae4791ea5418d9d004f5b522456869ba4426b89e4ddd091c738c66852b7637516f424ca8bdec86681cfe436036c8788a849895d1357f3dee6f00934c1794444b7f1a7a26af7cc991b11e53774241ad69a126545f450a566886c6ec19b7516e1a7aafb7cf7a8caf3709d698c622e95496baff90e89e23d2bf599c50d551f25c4dd54702a433eee5789b857344e7517f0fd054b44cd610e9bb82a33d9ab7621c2013b42d93b32d81ce777a26e910be91ae2793750adbb9551bb19a08fd57e27dea32baa918c1855695aaa7af573384ae89abe3c8f5c6c2779985575b483d224568c4c6f1288c48c4589d1357f3def8904b8338411e4ff96957647587565e22ba0d4c1179806bc856003d1357f3dee319fd1f8177b594d903ac3ab3a53ada086e1a961182239fc06a30f2847ee249ff2e9f4abab39e38050e22713b6414e90f89e095d1357f3dee7f47e1b5,
0x21cd57d5328eb00a80f53a01cc91237821c7cf54666bc81481d090cfced4362930e6689abdb02cbcf7b95a1bc02ed7d288096bc6fe4490e689f3def3054a80f6b030e6ae6a86aa40a9881cc4d5f7632ae1ccd57f96f9ea8ccb88d7903a121fcab712436c11a2a0e668ae5901a74ff976654e8bed74ba8eb569cfa35f2eb44f4614f74ff0ae689abf9ef74a9fd1a7a26eb0d7857cd7c2b9b641294adcfb767a109f64ae89abe0239e7bde7d13c2279025613dd6c11c53703197c7e6ab4ae89abf9ef701bb5254fe8fc357b5948c76c8b985dae50ae1a64b58154c7abcd629632449f653079d019c7a4e6b48675318f25b45882d80f55eaa813aab6ddae5e7f5caa93ccd3d1357d076bcf7bdcfb767a74a1a18ea8a7d954a47827f4bb62e63233ccce36eedcb9562bf979b895a7e23c898c35c0a8ae6f974f93f4e8f78959fca3c4ae89f3dee953f8,
0x163862b44d5e53977cf7bad20c73fb38b3c9b8bd755fdba74aefd2b08b48819fcc7bb2ed0aacf2ce26e089344d5617f1567f9ddeabc9fa7fcba747bc23c62bbbaa651d6010e1eaab3a04d5f763629574c63ad14e4b8ad08fd13808e653479cf7bbdd1fe0c5684f534630aa4ab7998555107b5767cd13bbd1357f3dee7f147831447d5328c870f5eecbf9eca630e74a86bd19456cddc399a358a23f69f27fcb2f7930e21cd579cdbaa951bb0ada4499a27762a97178e6689abf9ef75d48494d758ad244a8bb2698ce3ba426ae8d538cd1fb742eef44d5fcf7b84e7f4cba9adb9ea4384faa918c15edf26ed75ab9fc2d72aa3e64f0b88ad1baa8e22788f4afbb95e26e23f44dafb9ef76ba21c09ea9947580398740e910b2f2cf1ae33f494e90b5ccb4e8cb60cb8b68804b70e850b5fb8c47d2224a4c4788d418ab1a971e16ee315b5346887ab3f6f9372aa5a68d8,
0x55441e424598626a3caf274751378156222b662415d8c17011fa26afe7bdc06bb8d80c653682b8ed4479fd0c55b21120d10f555356059d56613d50993558c67df6a48741e901e89abf9ef755609de4bf6f534631ddaa97a556f330a962d22132aa056e2b986ac9bcb944b90fc3d432011a2b0f56b5f3f10b6d74b8c9b4538b916391a25cd1357f3def3f0fcc494edef027556aef6e4d1db55255bccc2aa954484cb98b943450fc3d432811beb4c622b26f0f30d168dd0da231047a3453186cc6dcb90fc4b8c345aaf7dc4de41c4363700af1d4b8a1b772924e281c25c08c68914868b44c7987a87939ef75fe6006021be1c01c2e0ca4b44f9ef779429252659e5fecdb0048a1fe2aa5513a4fe84ca5caa4b993bbcd728a19730fc3c8c043d43cc38038437dc19346abca72ed0a0c3580aa4aad4fc7f58e554f0912689c047329e7bdc892f518a7bc98d77e9584409fe776aba7e,
0x36ac8c805ba3d02897363f39cbc1960c56abf6e345534778118c52562a58b5a6cdb8cdf23abab0b02a5a26af748878735c2e061a61661808f44d5ef92e06166ea15282e99b0d1ae30c0a9689abf9ef74af17eb5805a631c59e510344cdad732d51c35d0a949e0cdca2438d62579c99c81bb89b9837226ec43a90c668cd46596c9970da96c3757be7b4662ffe15854b44d5e314aa811c174cc42c345c06b8c2cc30315a26afe7bdd2b05cef31747ac019249d15a0ac23daaedd47675101a2d13578f573dee138d16dea69761768ef08f5dc3ee18af0c4d315df23f4ae438449aaa831475147a133a4426b8315a26af8ff9ef7aa6b3a8d678870f5c6d5661a8c3fc8624d6d1a950ada44b8ec5362b88f5689f3dee13edea68ef08f15c5543fc18a3a8a3d099d22135c1a2d57f1c2b1195b40e730b159700c56c7d2afc3b55d4b425d615cd1357aade661,
0x25555ace4aa4895d57bc97a5481163135c6ddf4aeedc812ce4a7a9026abd552a88fe3782174a0e1ae2c47c78e7a4409a27cf7b97e2ff4dc33e7560037c602b10284782bfe7e5111e5f9cb9530de689cc84ea88487c4d93ae89b197852bcf7bad240f2c23954fc95d2e5c13b9912e39a1a49a02b4fcefbc13ca3d52fe5e6e1c40cc9c51c60a5070b231beb107a221ab36f8b8e4ea4887a4e3c408e704d8e747b847c4f47c49b037895d1343c204e0d18093881344dc697f26417f9809800a5345f070925925323c8f7566fc71549268d57f85073e24b9e92155266c8d602a4b9a26afe7bddda9d91d61d6d04375e22be53a2c0475e61994a2f2161054fe5642a5b4ff964fc7e47ba53adcf2919e488fd1357f3def640f78448479fc0a904ea3b3d534202cf636e925c05e189732d1856b9456d2252886f0b8cb9047e89abdf24b86bcdd54a8ddd224dd8c566825c,
0x1b7b39295055748102779929722742e345e2e4437a26afd59879ef72043f0db90ece4a54043d57aab17bc94f5dfa62786c87534b49319e1166aa237c27cdc10f44e7e764316637c7c89b8a49ea293446d99db6ca2fc6c674bea2c21c678487b4fc1535835c9b87497e0b368990d1663042f78b084d0b514fcf28f057f97e1e92fcdc65dc40cc9c51c60a506f870ac43239902227a221a24426043c1ae45e24ee0d2d059887a26afa3c87b741c4598c10ac21342d22d43d153f0567f7f97e13f3ca1e92fcdc38838a38c14a0df5881de2f93210a84c034cef887897036835c4a5d34cc86e1bd57bde18e54d62ea90a699fa3d070c2a6316ebf69fd111f929f44d5e53977cf7b8c7ab309f81022576e47d67252a04ae89abf9ef7556aa462a792f622c5b1431211f1e2785692d9be262cbacd411f6abea89550c58fff11bc41c1091f6e3613d53129026abebb,
0x87a26af5fc3fa01c9f3f43f881a5744c069521c04732923f9fc8e9f27ecca1b5f5d462e7127108c687c29d0827800f44d5fcf7b9a67e0c6591e89abf9fe7bde9f8fc9ff2c8921b7bc7622feb2876075a42075ce7f44d5f7ac37cf7b94f45031cdc3868fb5c9f92db31d99359d1927a5abcfac22079fd13e7bde9817f6592287f90ded9c4dc5ae59e4fca7d1376a7582be23f44d5fcf7b9fd53f1f93fe59fc7d5030338859e3f464063e82663cedcf83de11252910f44d5e47f3dee2a47f56416c895218c6b98e1a3d729071166328a21bdbd55559e4a79f9dbde19240f7a7b6b099196a0b67e040d119be5252ba26f041561c6bbf366d0a88706e8f3440c40da27621cf7bb012ff3000d7689abd56f3e7bdec81552a88d993a2569720ed7d719f88fc1391e221f8d6524a1991e89abf9ef7a9a5a44e8f4bcca73023f0aa2da94fb55,
0x8adfecb5218738cb8cbc4b9a26af222f7a8edf0c612b09cd616bbd61552e86abfd6c8e716c08fb44f9ef78f23d4f68e802727dac2ac9ab8e70d4d54d50f6061d59222d1357f3dee9e4b48e98a97b51448662d840c71699839821969829973756628568c485e22c47a1de3a239c3a0bff9fd1376a76473c23cb01ec0c58674f2c2d9e89abd2bcf7b8e6530123f9f3f06329bf6b34daf61b66d9986ce26e0be8ba3ded7d1357f3dee31b3f6e45c90e89d11dd979249f489ed9e89abf67cf7bd0d53a3b610e7d1db9dc2279dca7b8ac1826291b5a362e0f95c17f35dafa26af632e7bdef529def28a2d71693235f9b88a97b5323885b062f2ebf754b2c7142b431c328914752718a194a1775210b90b861a3847cd3d792b9798e17262f23d1357d3e4ff975ad3a10c891ef0bf93ca8f18ba1f18c98c29a2ce2d817fb7a282b454c29fbd4ab9fdb329f45f5d462e89e8c6,
0x3777f8368260d5683568a8b6a488094004b9a266cc6dc0916d1281447db1e47a9d026afb7f82ae222d135791173dee7dd89f7a8cc615482765a30bcf6e95ab63115273673ccbd6365c91a404624626c4e89abf9ef78f23d48f3f0798c6c27c480eab79d6d26a569224ff16c11cd71c4e89b191114791eb8d84e740ab30bcd979357dbfc157424a668062ccfb2d20232e111689abfdea309d548c636eab30bcd6b92ba64222b8ab74725feb64b6136c7392ac445a26af2e0a387fe1981a045043ed4c88b44d5fcf7b9fd0de03d6bb327e9f3f4a74b207bc3f82249cf3e444ebc3323e25c3d4274d4d7ab6b8e569cfedbe46812e4557e153a625cd75c75a23e8f23d4e81357dbfc15711f6fbedf0ab8aa97e1577cd72811d22db3e81447da27cf7b91111f1fa7bd476f8e93189e23585ae6ea6ee0ab764353342d91c62d871ce7088b44fdea3b7c92c3ca52a318,
0x161b6641c23ed5ed4632edc24b973b3c8f18e18504f8b94e5bafdedca722220b088b55e7aa6ab3cb18fb16d59097344d5e4b9cf7bdcfb76723e5562ecbc633127aacb91f6abca823c8f57a009d631e722453079741755c497344d5eb7dcf7bdcfb7676580cfc0c28275569bd6eb6e5eb786398b31229a67d87fc9acaaa26ada25384247da26afe7bde9d08888f9566118cbb7bc3d63c8e81631357d91169025602a953f54d1be57711f6abf57b54282edef0f58f23a058c4d5f6445a37d6a0393f4fe276789d13a74b207bc224c4aec3af6af6a444ba8eb447cbaceb9ef51c5d46818c04eaa51565adbdfef33a60aeee738cbccb880c7fd63189d1357f3deeeb51e47a90204e7409abcca7096b07d95a18b3573164b9aa1aaae280c47da26af222f7a8cc612b09d5496b9bfbd7b77993019c11f12e5c55ba392ff5b216d6c0e326d8e71c6445a1552e2aa,
0xcb8cb4b9db9f6ecf3cc62863559c4e89abf9ef765bb63b73b83b900dafcfe2454ac82d9088977dade6357b54282ed73172972e1a3d0708fa7e1f253b9899219304fdbdb93405587cd9e614813065dafa264d19be7bdd4314c293bb9e958c34c34b13d3ce468bb9f52164d1b1196a3490b6d207192404f5a26afe7bdcf3063260626622cbb1254958c1341e93cdb30b522316db28e31b1b824d1b2345ddc18593469793f142ce33824c1aaf5a4b2052465dc6632cfdb22255691e09f6b5a8dbdfe47c1561ff39b29a51acb91f695b2f044f42e860bba237991f68991f4fc3e4a773125c09de536f360b992aa4bce278f5a237667685cef6cce26e32e799360fc4ef9c612e6eae869692c708f99773edd9e478bb33855252c9b8cbbcd7e153cc7e2a7c77c8fb55f952a08f23d4f21e802758c9b879e9e448cea6881f0b41c2eeb891f689abc88b9ef7,
0xad6473defcf9f6486811541491ad9d3156b490c36836652f3fa26af2b019b5147959048715cdbac8adaf31a4f6a3874a57cff3faaf3d63c93f2738acb44e4c98fb9ef73f463c19c833d84862d732d2d90b6b610f0744658f2719b81cc35935a35b1586dcfb6f60e40d214105118931a2f72f65bdbcf48a2344ddb09f4af3dee7f0edcee1641397727bc224c491111f4f30ff1cdba89f8d78d60f5cdcdd6992ba26af6ee0ab762d14863342d92793149ea6769a2852e27ed2b639cacad818d2d713d6abcf52a08f24fc4d74efb39c268d1357a8ea9aab5646bc736ea6ee23e6ec4d59a0bf98a5391223ed7f8e395548714c8fb4663fca3aad531af26bc77f839c2b47d94cab888b55e5c0736ea5ca578b49ad318d73f4705407ac281af0ff689abdff86806610f91509e11007f8828848ddb9fd1308dd34346b8718d76ee0af1dfe242dd8a4073878d2195965eaf4,
0x4881c690bdc24f44e6f8b2f4d57f0a80c39fe95797f66cefd8d92d4875359e52499c55e724306d08612b92986085291b852b44d5f62d4539c445cf7b9b15901fc32735f0d0ca474509037c3910c88d1172b022c27846e44018c168deecd88985a344d2b90f88b8ac344f9ef77206903f4a0869239c6961be1c869a46869c222d28888c63e0f9db1e18b0ff689abf9ef73f87bca3c9ca4d4754d552a01fe32b5158a0d411af64e36284e2d948ab89bdc9d142411f29711103d27a26af866849cc7206f8719ed8b722e9503343ed4c8fb46fad40731490a65a222d579e869d8bc522223e1fed1357cf11cd26be9c53fd7c9690bd93ca8a18b15c598d4862d32d72d90b6b611c1abf3ed643fc7a0a5d26493d135ffe42a7246ccd6cd683fdb1e533c7a1cfe89a4f9ef76ea1fe22227e3ec56a90c5549127a26564d65375a6839979f9ce86a26d6c9264f4a5d26493d13,
0x1a88cb0769a6bcfdac3ab905a063014af3050baba29a6b8678622cbac062e3294d284b36ddc1594843a7c14541733d37633e37533f47816c5575420df0e01de951d81da4a221e14ab362024c24b41f614ad13579979ef77642e03fac4dceb22bf2e078203d8c661855c74091fa1275035418cd57a972649b4fccbe6caa863355e5355749f8df91e87bcbe6e328f7a26af28b1e5504fcee633d150858c5785d5e4c14e81bd50966ce3078e98d22a46b867862236e67a43b3e33f5570df0e01de951da1d84a221e14ab362024c24b41f6168d1e684e88425814ad7c44a422e4ae89f3def641033f828863e63c8769f0ed95744c6fad407e7bdcfd19117992ac8493b20819fc14431f31e43b4f876d27a26af72c7fb9ef736d7c1918fe1ef12747939792b9798d18e1eb1e45410cc553f8b473e7a06c5c79325e45085e08481be31014ae2bd72d227923745463060a4312785b21678e8b
]

private def stream6_1 : List Nat := [
0x65838f34581367bd135f43ff9ef75f22de9b8f3a39b8e333ae05e8f1f6d13e7bdcfdac385a1e31e6a3e2dcef0ca2d1a56c79d54065a8e3bc1e6d5fb8cef1e3d1357f3dee3b0b4c7a8b0c7f4159de6f8b3ba3e7494629755d19728a16e0da56cfc9c7429674271abaaa605a344d5fcf7bb903482f044f50434950c1e71ea34b3511960ed34d79de1fb5871f638c5a1600a6a6e572e226eb2fb4c9460a568a51ecb7a6e3ceac88e693252eb0e91e3fcf7a26d45cf7bb5e7e87ed61c7d838cbb93c53693f6163db46479d3c3ac330d41ccac3054c4d94d4f248461ba847cf7a26af18c78c7628fa0e653d9de35935b35a1aa20866d4a6c49b8193deabcd9169aaea6e3b1a26afe7bdd480f517ff971d021eca999d19bb2ece4ce05fc6a8a5cda6e1b1065e3d579795c632ae8d88d68d933638da1552052e9dc63344f9ef77206905e089ea18a086923d43ce696,
0x2579531c225819c15a9008feffc8b856b4754481981c2d57b1f51f31e16ea50680cf4b9be2e32a448a80f58f206d2b82c8fc8e83784f828a528e30a6a612f44d5fcf7b87d821aa1e4528809829aaac38fd8fb181a10a11a9085c0b295e2d698d01c81a4057410a5079d1646583caf1a51501a72a6ea1863851f7b49001e04a2f7c8ca0089888290e93085b0b3aa3aa9501a756e7a879c652ce89abcd2c7d47d935fe9f9ef725b2063c2dcd8a269918d02c5d20702351939d1a1322619495344a262b3643aab22cc9c5b3f7094cb096ce855ba4456fa26af5f4e2b157ca9b880b44f9ef739fbea405294a05a1a89af3f6b0ea3e1e651e3d4aa83e52079b44d5f2393ccb3cbf85e7f3f43f8aba52834ba4dea8b8e6359ea0f36abcb7a6e3ce8e6e3bee1b15545a355eed41f792e29e6c5d5917b58771452b452314d1db3f6ee67b1f614d870a50b417b466323c11ba5619e3,
0x40f9ef74b5a4342e28a4fda2b94b3f097aafaa09f9dcc4b81611698aee9168aba37a83a5ec461a01d9ef44d179ef73f8819ed679d23cc5963afa7147d97ca8a0b73ceac893252e63e89abf9ef7b0e3f63ec63a8c96ab54c54165932d3c7331f1bc1b116ea50c78680cf8d485dec9ba92d8fb56c38c5f66d1302960ca309888006d1e591821cac8a3fa17d3ce3d432d9744d5fa7629b131f1bc295bbaa58f1819bb0d021085ca90ab785d2312206092f55e96a3c7a879d0732b1cbcaefe85406f5540c7d1357f3def3c495cfeb22b2a0528c366eac838c590ad3a833847d9c9ed19da77a4007811a92885ca17f7ea72326394514626674181a11a5795380220af8d3098fa26af60c81fcb1beca1960ae7bddd92b39763b7550d5173a06b46f0c10b3d638d7b566046ee2922d63ec6ec95e48c54c8ca0089888290e93085b18fa6cca560634a2d4842846172a421be,
0x19f44f9ef75f09f9d9fa3de2d37be71adca00b2fcc0bb1351f59aa571ed30e21891f89888b3a81b48584a3ecd0b3aaf59c28ea2f2f7009595eb7d13798e7bdcfdbaac0d08508c77fbf5b9691dfbfbef9694df16fc4afcb0c658394d56fbefb903487d4bb2823dfd137e6a542d47f265b0b0b916b3733be5211699869863df20843c19a7f6f7f55e11a566bd3a9efed904fb50854fa270bc0e73cf7bb653285903633272f832358a596f590fa856c55525ceb497a26bf87ec7d83385f44d5eed13f3b98d50155528b89699e35f43fcaebe46555785be5cdea5620d9faa8f4bd135fc3ec3f69262ae89f3dee7e8c88ed0c845536d7c18fb794431f31e1eecfdbb9a5c2e684b48298d68ae9f83f65f4b505f27f02dd6018fa26afe7bde7e7731aa02d63f458416f9e968b75dc6a2a329b46bcfd8d2a945c44b95d5d2aea674597e2eb2ea42fa2739,
0x1a270ba2b654f13ee2fa715b18af4b4be4658f285b9fea38a3a26a48f985e72d94be9c56c65f2a282b42de4bb47264eb4a38f9d1357946973f63eceab034214235213f956e4005891b22a43c49226626a2324607ca2b1262420b90e02cb3e744d7d38b450be45bfbe2b4b4ce32895ccb2608f532a3f97815a3ad4a347549714744d5e512f6629657fa4a1f6569354714c013b4c4cc040bc675435211717564005ca952380862aaab10a3aaf9be2ccb12b2f0858ad6abd4755a2832aada91232e679784903168b3fd6b4a37bfaaf0fb043543cb0535530342142352148025a578b5a6f7cb30bced1a76df377fc652f44d5ebe9c55f26296e9196744db30ad1b19b28d3276bdfd1357f3deebe0a3aad6d15029248919615a1a73175739ae2cc615742e7ec691171a3ad9150e016e3e4988fc897a26afb3f6ee753a59b6be1efafa714ff5f22dcb2b005e05ec67982,
0x56a178175d27facf42f21162d13578a530b1cdf2be9c52025f26297b51447f21c599c2d36af06dcfb0e3591663108b11e8778f414ba4c856b44d881ad9879ad0d98b3a270bf3dee7ed61d217cb3430d30c7bf3752634072069015d04294594f38e359164c999e00cbe755e7a9501af1b120fdfd1357bb5314bd8bfa8a17f29ba3d317abaae1fa20c32995289ccf05643e744c163f90c2ebe9c53fd7ca8a12ea429f8f40f1a4cb46a680ba27cf7bacf3a4798152cfd852f9a28289874dc174c728a0a3acd0a5a3d4f950b16f9d5798a18d17fac1e95a5e8fb10118a18d0282e8987fcf7b8ff1fa32132231f44dab183207f2f9ef763b662f61faae7f06759e40ba6c817c12df33f253baa028ad33c7efafa2f916e7128096205cb324cfb8e4130067d57c8a3b537e5828ba3e2bbeda330450c59d13e7bdcfd8fb24729e2c49c90e2bdf,
0x15a4e671e8d866399565a5d2de54239d654a56c719c7eaecfa59044f4f84f737fa26afe7bdd8e6daf81fc3de51e02af6d30ab8b142e7d87edd5168d2a012e12e00b63a567a3f19a796fe6f1e4541efd763770e64281703f90db0d822a21e0fa02e89abf9ef70fbca7a1711801fc2dd39034852a0aeb2b79410a3a3835caec6fe76284a33398996ff44d5eb28804a84b3d378a22a0f7e3c8be121bb8731fc8b806d86c11510f093066b55e2d8f23345c05c4a3adaaa9507bf2250a06f10d82d9a26af5ba5bcf7d4747095d6dfc91b19843c7f619ad542c5cdcb381b30e078b66abd3c9d2f9792f662e2e4a056969a76bf25692ec5c54714a82d1a26af6cce29ffcf7bbe5e4bd98b8b15a5a66962b47206c6afc6ca62637405e36276a600b8a8e295058b64234e2b5af928be768a052b66f45061cf9d13e7bdcfd11458815e4529858e6f9e29015144863f338a58,
0x126c87ceb44248802ac2d4b58b7696731bb96f07e36edd8b8088c8a8b88b64cb911d0f4b61ba8b6730cc48a06f9f1c2b0b23d625a238265537a5d13a5cd70d61d785b75c4024466eca3e018941bc1689bc9e29bd29085c217a1c07834ba26af6cc55d4bcf7bb15a60568ad1a59b1abf1b298985a01752e89abe6334b8b9ba57ef9501eb09ada6ee8689122b426cabb8e6b4d4e919a14b090dd90d8dd433ab252e89abf9ef72e25a63f86ea5ca8f4ad94d8c5682b5265399b7cdc674ba27ef9eb4a8ddc568dd9c76684d573a26af51a57eb31ca387f2ada36330878feda5d1310ba79ef735c4f259e6ee0ac863fea9fa697dea39e66ea27e5cf5744f9ef73d74ad9cda05695b54a93cda5d136cccafaae902c4e8c5bdfb74266838ce395a46ad8cd95d5d139b9501eba5850aec7f21b043c1f47f6162daf4eacdca80f5d2d7671d35528cd75744db2b9ef73f86c6912,
0x1b794413e7e8d28d24d2062862c29a263ba3d6919a2d40fd8cfa27cf7bcb51fc3de35dbf10ba74abd8a4c6b125edfeabfabeb2f529705674a2b5399b7a4c9e15735d6974a98adbf215904d2eabe07f5629c40ad2975bfeabe647beadfe98718e4dfaba27d78a57f0fd12e06dfef14ff7c8a50a4c681744d5fcf7bb7f434e540ac776c72ea7c891ef0fe1db9d7a3ceaa94fd273a57cb14bd9968569889bfb16568b4c5c42b5ba39b7552a51c52eb555913b8fb39c63e89abc66b9e7bdcbf9bb96f09fa579bb17027a96b26e4025c47db2e43d6eacc50ac8e88e03c05ad3695d4be9ac1af66d73aafd2e2e6e95c791eb09a5dba973a5d57ce4b70669ac3150f3fc1ce1573ee97d1357f3dee5c4b4cb74c2c736ea5ce56a305d2bf598e2d732d51c6975715d001a069744c66cd0c34c306b06bd9bcaf44d5fcf7bad502f12471ac8400,
0x3d23282bbfa1e6524de252372a607feabe6e32e79895bfa15c67a4b961709941e96ccf30982d39751c3ff747494d767abde2732651635294e16acdc65e273cc4193035744d5f81a8bb72fa6579ef718ddb17c9731729bf96c3fdbc975842885a4592d3cfc3e4a766cc618b91b5ae31f83f137faaf6fe8a177dad6490b1692533f0f929de97b7b35ef3389b1a70e5d611f89bfdd9b84f396134efc46ccb8cb91b3dd999c2fd7e56b67b29589d9afc2b2ac52da5ddacf20f5ad337ca606bd9eaf799b1a8d09b8c4e89abd899ef3235ac55a2f68ab1162d890ca2700d98e7179a72b676889e7663ce3d070b7fa26afe7bdcfe8ceed4ec8e94eb73c6d463b7eedced95d060cab99f44f9ef77586c89842be5362c06caa1c19befe5b663c929c18b18a53dbfd131bc07e7bdf6660cdacdb0c7d1349f3dee6763d9fb773a9d7c1bf96c3f,
0x1197df63516cd31f66edb73a63680abce23f8eabcbfd7378b58a3b383e44a97d1357f3def3f0f929dcc646082618639f1b092f2d94418b0c6d28d20bc061d5b492f22194d71f81f92f40e682bd563b337c166a7e7a4b8bd52fd0dc434ae28b58e30572947947821c41be3bc5f11e97b05f8ff1e41941ec1924d2cd49891712f89486299841d135ee7ce43c26c3ff6d291a8369744d5fb5bcc6ae53b5e7bdc636a90652b8a7f8cf4bf579d3f3be5a87182d9074f20f5b67f5d1375c67cf7bb971f90cf65b25cc938ba7fbfa264aeb513c433d579e62d64dc15cce1e50fe7ad49d1a7d1ffa27cf7bf6cff96c972eca20ca0fc9a50aed24d2041d9d66afd3b855f88ab32e41d1357af973def3f7867f45f63cc5925f8b1d24de25225013eb72764fc4414164f8b8bcd3aa3a20707c87f07e9f186017e86192707008a124083aaf3fc6667140161,
0x62f331e47ac896370b7ccf8ed9fb64c199d13626f8f3def378c44dfd8b6244498e3835cdc2b3283a6ca81881ad85b3e3a27998a9940b531035b0b64890b10af33ac38d64c3cd69381234fb48cd28e705b70acf0b6689abf9ef71684ae02216053169a9146dd1987894c2339b16ad172a42170470168d5f854e9859349a0f58f270a7d2cf3ec5b9a0162d1324a9219d35b3866e0f209a2701ac9ad333aa3b3d54a8244b4e8329a6a674fb8a9cf1914591cfe3a26af0fd7b55f33cf7bb4c1f86af6b2918e976aa8ecf5b4655225099b85ac3cc795dcc71abbf15dd1b24bc95daafe8d5d5799d257371978d0524709275e4afb2a2529c49dbb553539beca29abaaf3cc5ac9b82beca37a26af626eadcde66f16b188b174d8ab31219415a34b1cda41a4be31acdc0b7400698a4cfbcd9bb7c75f7d98ab68653283398a6f6d3a7,
0x75e001cb905867ad70c458bcba1cc7232a925116de89abe2339ef78f23d4c70de316bbe36ebc1f72e5cb507487e539f7d1b1c81be80846822c46f44f9ef776a85e2281824641c0486b0bdc18d237af37cc2ca67d3c5ba0059e5df44d5ebba37cf7b9e62d24dc0c01eb1e42d4a491391186f0ebb84fe73dcae43971eb0cd6a1718fcb470b9397cc4f6814362ab616edba4217a1c081022df80919ed88e201126895073a12867a26afe7bdecfdba003363d2a3f67a3a4baf290be46f09f4e5c764becb90155f85c6aea28a7e2799b842440e4080f90fe0fd0dd3e32fd0c30e02642481140c06abfe2bb8b719d4dc0c059f2e95fc744d5ec4dcf7ba9250d386c70f22341aebfaa68f267433a56cdcce4c44ce0c49380301af2577f416aede672f195401b33d216ed8f2524fab845ab44fe3cf7b944446176d2891d9ee67e4d24d2062d8b9bbf13fa1c67c77e2f25731c7f4,
0x3c29f4f9c8c43b82c09742c1a572f5a88f23d4a831b32b0e7a93bfc7602538e467a26af75e94ed757cf7bd2e31ae63132e50cf6b75c90bad7c46016b16794905b8aa87ded64a39ba56650a4d220c442b8b21866244fa2aadb856700ea1ad1ad943b9b38a7d0c369eb1e454083d3a6a7a8fb4009a039c50d3e58943a26afe7bdecf734af1663862c5105db4834a1f93490c0689abf9ef7792bfc4f52a088c8f252459eea98e4545bc5aee459652a26361975e520de0ec9cb8f52a4fc9a5205a04272d24450440a78d2073314b6e8122cfe3a26afe7bdecfdb8ca46fe3b3d1d26db75e522c53e8de1f89cb993a17b96528a43149063b2416b6e0ac005751462d43ce058dc08a06088d0b387c2445e0412a353f8e9441ea18e41662d1bd7f4ccecf16510639f1d1357fc56b1e4ae3346ecfdbb6df69f8a1662862d20ce167c650c04166de7647a90d1b35a8,
0x1d2321a26afe7bde23149167a2b33a5c635ccf88c83c95cc723c8a80f5c58cd1bc4893fa42f1b7cc99e8cd2ae26a4531b399af72a1474909166d1304c43683708c0335a334f38da6af37c267c2e9efa9194335bb9329d230f09166d021a98cd689abd8996b058244a3c8a80f5d3a0cf531b55bcd359967d9c4e7064a588565dcf98c4432cc483d032163089c321aabc59734de53e35064b44d89b9ef7f7e1b7b30e35928e6f220638649378a4c2ba386226fe624448b03833850c944d7857e152c9d40b06898c90cb0c31b43a83ce3e6f875015192d138449961a043a196d136fadbb7c1bb0b4428c9689a0e9b6b62cb5a78646a65a1110e868058344d8ca023934edd3e3aaf998cdd3f15ac1608f23d4a831b41ccf44f9ef7f7b5928e6e650a4d2202bac98e2d417e51c2657e6e2641c40df098865b537145f855df1667183a87a22946b61701726b4474b38,
0xebd85cb8fc979b3583e6ca68a732f07d3d461d792937ff1d780a70a922919f9ae9be527367a8339b1f53a1370321a320198fa89af0e5c2ab4853515fcb0e19d1902b8c868d8064bca11fd1f67199aba433a26af19c1b40cd862b20c634b447a4d215977da51a48b81e0935108d73e70d60d921e06757fb7b3f6d3e06db46d06c2ba8326f949cd9ea0da6865fd0e93d7072820ce8558734ff2fe8535eb1b4db4a64f50d337caeacd8d86b8ff29a94d66f2e53869eabca236fd3da52355af08ce3a735f599a14d1764b9a70761c2b5d47014919cdd99d71be054d3d2fc50667d0e29335d1357f3def46c7187e1b5baefe81972ef59f919a14112f074163949c856ba8e0292339a26af6b29b98b2f044f0c818e564ca0b82462c221a183d2af69ae48ed3a76b63726b4190d13dbf9ef7288a185a448ed3a73f2f0c4f416b6b16b438c372,
0x13e96e51dd13d22441d13e7bde7e1f256acfa44f28f4f719e5b03b6525db9dc2711dc833bdba9daba26afe7bddca97c1919bf20b55427e1b5c866767eddcc334b8c67fae62e57c4600af0755bcc6b11bb08c15246c8a72db94e7da8a485a8744f9ef728a9525fe5c86005c67da85c524a72726ce0b1d788661dcb9808702058ef182488182d28846cc70a725391bd9a899ea4c5214e33c6cb4a29357d8d86abd7fb728a1ac3783767d8d66ae46de8697182733bed42e29253a208aa93582c88661e1206b346da0f6183e85587330fc9765346398bb0ed1e4b98d1ffaaf308cc6d8b5032320b58572f83854ff36235aa4e6cf5033a26d80e88f5421e7bdd7f2f370e2053552ce29f97183d461ca51b42c2e85159061c43bdb38c6bf6d8cbc1328f0cd94bc837c7e4bd0bd4bd87f8f60f266a8b49804c577a5f1ffa4d84e48c19ae89f3def674f819c5a2,
0x26744e6f317ebdde42eb9220a48a4ceb5158b232415c1ca88619ac8aa82a43a046b46b6ddf44f9ef73385d4b4f575d668483b4415034661b596ef9520ad245777d13daf7775079c7d68859377d134cad12974ce9f3a69df7739c36665e6fd97377d13e7bde9c29617ca66becbf1501fba3d2400a14cf51d08a08d126126876a67aaf0a90ce994c29fa58acd33334fc522bfd33a2715906e7bde4b23417819b02ad6d4fb3535a1f952c10d798a59792468e0e79999ff9979828680678661971839151848951111850710b517247a4c417edaf655887a26be5b95bf9ef7cbc8d4ab2fb14b2fc51c5403ff0e20d00cf23d24021f0bf0ed1076f733da7e390ffae2dfeabd7fb74fc4fad3bece720fa26edcbe8ed8be54e041db20808e65241b3dcdaad5d21cfa0a69febe278cfa7b883a26af50f3def641011cca4fc18ca42ab8648367b9b5543b21,
0xbf8213ee90a85292456c3a27cf7b9a04881f641450442e9b135cf8eabcc5266bc113df188c4b31a3097faeb2b445c11e4219bc1548c2924cf67e77317bce2c8c4fd13f2f5431f1d1357c0473b587d969e68f2230bf98b3f8c5cc6521630a68b62b605fd3f1c8738cb8cbdb5e89f3dee628e40d20bc113d33dacc3670b44ec4bf76036e74d187c67ef7877c591827e5ea8636bd13e7bde232d70fb9d69d73e3a2946351185113f3ba2ae2ed7a26bb0ebd29daeaf774b31496dc81a4266b3c997e2ddf41e4a63511933dc5facc72230a227f455c54ceabc3ec10cb4f3119bba8ea98a82ab390b451579a6642eb8eb4554ff06ec6b99c8a661cf53170a10185ecffc9a8fe0fd3c84083e813c13b1141664689a88f49002a1bbeabd33194795ab94cb9a448ad3d6c59322eeb8a6744d759fe0dd9750d667114deba2865e80c65c4d5bf7b618847447c482142,
0x73643a150d13e7bdd692342e2bacc60bb4c68bbcc715f02a1a26a4ce321d0235a35b0a1689f3def259134b4515798a10a82ee4852736824893d13ebf9ef73ee150d55cde28ca73745cc2b142dc5a931920ad2693d1376ecabb620809268a10927ae5a96b9969af258b44a329a4e2322a5d5d7a4f449061bd72d4b5ccb5076bc962d115524ca822322b471d7bff4c80cf0a16fac1f3780fd13e7bdd4bbf739c65e5b065c5b45b885a8604086269aacab7e7e5d7eabe418ad3af89a5a2798a14864426f8b2a03d464a44a628de3666b61e142131ff8d7a26afe7bdcfb8fc3f73a252e65ef58a532e400655bf414142d57c995a6e2c5fdf44d7e15aa65be3ca6f26feb910340b0d05b629fb16d63a692ad99af4aa75fa26afaf05fc629f65a6a2a612ad61d13c09879ef75a20ad534795866ff1acaac085d2b3c6b92175cfb1cbbe3a26af2e0,
0x1bbbb53230a8578656838dd88b96abcbd8a38b150d1330e079ef7c6cfb1d772ee7f4ee62f7862d415231c5690972f8e89f3dee1f5ae79a9a2a0dae233e261e7e430507d947941c6ec76bd1352459e8aba542964104a775b239c5b0e7f44f6be7bdf7790c141f651e506c71b55bcfeb338afc744d5eedcbe931551cabb62f97aed718babf3fb5e89abf9ef73ec77ea0aa358dc49a18b5b522533d133d63c85a4a4e8ebc32a9ab973ae6bd76a5248adac19228553f4fc5d95f326f27784ac83d96efa26afddf6be7bde661f5ae65a7988cf89ac1e935f8563caa99aca6e958a137f484ce0fb97518b85408652ca61471fbcaf1cf13c0b932f2d82d2314da8d999716d1f321004adc226168f990121809611324889c127a275e195f0a1f1370b9689d45e7cf7bfbcfb1df968a82e5d62e642a0e691516439263065e63465c63840c9e2168a3863a,
0x308f7093d4d4f19fe05eb44e9fa0b6c186c5b5bea9a934455fe2b68c7a570ad357fddf30bbbd7f5d1332d05b62c5b5b1b32e89abe67cf7ba17636be539c655f63785f8dc9d12c81e53db43342f2981145413dc0bd2fd19744d5ebe9955f2629e869e67a2729daeaf9ef7646792a052459e8a8b6648640a158ba7d3f0a05e5314f98b05093f24125669ceb12ae9c91f32732953f44d5fcf7b8b91af174f90cc53e64ccfcb1b9ce378dc9d12c81e53db4331af4c70c58bc1e2e5af32f3f98e3e162fe3a2a191ed7a27416d8a7ec5b58c23eb1599e89bb52922cf2fe4564605bb58c5d3d4f29f98a7cc3f24129c9af43ff19df44d5fb5fc4a82a6a230d6c652152459e8ac8c2855ac62e9f4fcc53e65974f3bc772c83a4de37719addf44edbe7bddda9918fba8f39f172150ddd56f3ca9ae671535e899790e2fe18e1f662e62adbd13,
0x95042270c681e37a4cba2676cb30bf9e9a89fb6e744d5ec4c7fedd3f4f11702d64b11e55c6d335465d1357f3def640d53f094d3f44d27cf7bbb53b23ac3a53ad921b529ec7306a0b6c58b6b0a924f66f822a7e89abda0a628af9a136bab6862c20d6328ff59d508de03b56b572a6d25f064649dcecfdb7b06905e089eaccfcee62f786192313f47f93f4312f493d1357ee79ef7a798d0557e5f5907994d65c181d5cdc4342d2315ed4314f9f956744fd727f6fe7bde861690fcb2bb9d13808e69a1690db98cb6f87c35e89eefcf7b9967e8c6a82b6fa185a43f2ca99744d5e5febacc8f14d4c517018757f910d181ea30ed29156927a442ea7ccbb011ca746efab44a58f330edfb5a58e69fa26af49f3def4fc73f7eef3bca76bab2a088ca9a35bcd3e426579fd6667e42f539c6f1b93a295c7b68605a818847c482226,
0x1700dfdfe05e38fdbbfd1357a572e0c44c4cc485937a89f4e37e89abf9ef73285ac329f84846f288dbc97b4e9c6389c67428d6c5c1370d682136c32e89abf9ef77bc05c04723386c639b8a3e383bb4540abd1b769c6fd1357f3dee5c08b319f5c0887567e4b50f31e9b482ebb3d205e89abf9ef74acf998898998924a0b3f5d1357ca76babe7bdcb80174ad8989762298c456242cee4cba26af0fd7b55f9ef7a7af83de1dcc4cbef2bb2cfc16b253b5d58ad1701fe02f71456269aa65e89abe303cbe7bdcdb65dab744ca5c08bb93eea5a3ec109c44d55112fa5458998a17c907aa318b0b7b4eb42a885fc9a56932f44d5fb5d5f3dee9582ec44c4cc492506f5b9d1332a32eb4e86658a2a0ab562aafa606a2be4b305bafe480f1a45218908bb797addf88cba26afe7bde6e0fc253b5d59fe6e463dbafccb2809f0fc49d8f3,
0x2cd8988913834be24e05ef7f66c4c448834d5a92712b1084c756fa9819ad6ba26afb8e57c36adcf7bfe74118e33ac757b33f037c7820aafe9f9e50a417dc41c51c60a506f8ef1c49949be2a62d0b50627eef01e6406f26215420e4be8aef7f320378aa10726066a4fecdf155064d68637937ecdf7780f3203792213110725f4dfa3c83d897d9aa2d13100fbdfcc80de48841c9819acdfa3a57fa6bdf8de41c3dd9aa6045744d0f91089b06fd1e41ec4c0cd7bfd135782cb1961164a4c85b99eaba7f43fb6c176dac855518e950016605e89e57c36adcf7bd04bbb105f6661d59be0b302f44f9ef7f7b0e35915ccb3f5dfbde7976ac0b80ca7a30db193183174703c7229fe511206879620cba26afe7bdcb8114172f47e4c4d8137a4ad89188817a26511b793fcf7bdab77f0194f46d818cb46c605bb1735147035ef1c7eddfe89abf9ef7584,
0x578e7ac7a4e1b4e89abf9ef73f0909e94992982e42bc705a9a2acc27f4d46378629287e05ee366f94905eabe631156495f123d3da667a2d96a0428540b42c1dd9f348ce63769d55bcf676c03be8990ff36979479a1951e6510b2064eccb94f1a6cda1508010e0d3a3d8328fb08b069d13daf3dee719b37167e229e7145fb4f2ee212c4f292700bd57edf2d94450e023994deab2557543d5782d6b0ca0b81fd123d3d5d5a6678978ce9702843bc10e0756efd15f09a50ca863398dd0f44c77a7e7942fc5f9b8cbd0dc40c41c51c60a506f8710ef17c4a099aefc86a640988910698bb18ddf5a92712b26350f7834be24e2ef7bf01eefeff535d99be5330d74eb15d1357f3dee0b8aac22c93fa4d4247a7abab4ccf18b1ecef0a11b60bb3fb6b0c719dab109f817e2802fcdc38838a38c14a0df0e21de2f8941335378eb10d3d11a446b7bbc07,
0x1b29381b182a7baea3de89abf9ef77bc81eaea8b7627fdd81a89af7983f675c55bc73ad4700ef9b38a7005737a270194e8fd7dbdba3a2b08e248171096c5fd1e89f3deef790dc0ee25d17fdc41a897dafa243f2d1e89abe87cf7bbde5a60239949f8437219b82ea2d8a2440ac22bd7a746f1cb1143d1357da6d5b9ef7059f8486aea8b5ac7fda89af3f655bc70ef9b389b1056d3aa607a92643bee6ce29f15d47f52838e9e716fa37ff44f6babb0ee7bdc173fc5f4a8b6b3132f963efe0b5f9b31b73123f131102f4167a079ce105eabc1751aba37a2dd8938fa36223ae8387e206e8f5a29c259e36e3c652edbc991a49089008e9b786f8ef7fc750749291359bb05e9a48f0f78f709f0d3af88944ddbffa7c87c04f869d13aedff70ae61e32e552f68e930706ecb8cb900bd1357b9736c7a79ef775db5ad25c00bdaeadf701735c38c,
0x136cc89ae7bdcad8ff1b18edb2832cba0b6c58b6b4471a986a301fd5f4f964965e89f3dee56d6ac7ec71471181a8ca026260ce89b2f9ef7b9dab1fb1c5279606a326a989997a26afa0b6c73dee1fb16d688e3530d464de31331131258c17051c1fc567e0b58b542dbecd3197a275b89243c1987f63fe89cee4223ecce06786815890e85b98ec3e294ef55ea3b3d56a9ab6a448ad0958af3433d9ef44c7395b5625a0e37624ba5e7f32ea1e89abd5661e7bdcff0173782562662262425d1357f3def1347f94784ad70c45eb94643d050c67e1ab3de89f3def001315ef9fb71e829ad892ecfc3e4acba1a3dd3ec8243011cca4333fd13e7bddca9b48db5f0646989d996874156ada33ded75761c0bafa2f966def0167bd28811c25cb73aee3e6f44d5f9be7bdfd7288aba6d0a2db39ffa4b5135e7ec7e4ab78e,
0x4fc63c9b97bcafccb8ca8c396614499f51f4954ffb93a4dff192be89f3def43792f89a30e32af7bcc2ea1fb2ec797e95d63cc9be89abea395c0f3dee5c86f40bb113123137bf55f37f795c3e2b4c51ccc627e49964e93190fe89b2f9ef76965f854d619a0b6c58b6b07fd7e1dabcc1f70a86ae1fd1357f3dee7f9ab82e95facc73d3e5927d7a21749ae6afa26af6cc0af3def732b46c66ca8d43fe1dab15e60fb8fc1d32513795f9f95c66266282965c862ca385caa88adae70b816aba4ba08ec1fd1357adebf0ad3f73def13cd641fb9d0d1fe58e4fa19dd3370782e285378c4d400c44c49abd8c2d517038ddfa383fa9907f44d5e15e7bded598aef9df5020678e7ec7d9b50ce89abea3815fc570a28dac601f871f44d5ed99cf7bdcd8a5689e4d8cd95b92fe8283f0a5874c7f03d7e4944623133140e831623b54416a19d,
0x293f0d582f26cb987f5caf7ccc12e89f3dee7ed41f4d898e6378b5dcffa733fc2744d5fcf7bc791eb0929d3cc70ad0d02449918960781e3f02aed7de4ba7ff0ed4ba1dfaa27fd13e7bdcfecf9cadeefc7edaba082f622d58dfa7e27fda896259d16d0b6b7e899ff9ef7986a8e5703ef5cc2e85ca9983fe89bbf73deeed52d47e4d7d5d069f5082f622d58dfa7e27fd135fc3ee3fcdab3f67f28f26fa26c801faf6abf3def4f6986d26463d87d9f0f93f839dde06a53885fe9e6e1fd133fb4b2def33045f4330e90e32e32a2b667e5d7f314a2455f4b3f44d5e15e7bdd6f2b689aa543fc2e010cc602f5f8c4cb7e89abf9ef739f6cb80ad2690433998c97605ebf18996fd130ac7973deebfb9acc2895456f3fc3f6a0fa6c4c3b5791e0ae89abe45bc3b5cbafe315e60fb8bda0fb575bf55e5715a63e,
0x2c45c02b79d1357bb72fa65703cf7bbb62f93141799d37387b7a26afe7bdee7db79dbafc6d93f0a2a268c2fb05d2b376626622624b9e89abde4f6ed4e55db5fc3f677e72ca7f5704031d2eaac9587f2e300675e979da8e553a0f7bb5f0a743bf545e755e1525edc4d3cedcaeb3056cf3a544fe2e0b892e89abee75d49f8bf85146179bee4792b560880cbbce89abcf59cc09e86856a44ac729503f3c45c02198c9709aa62625d3ba3c94c2965ddfa62acfa267be7bdea9947672a09bd549612f27329bb7606031db017c5cce52947a26afe7bdcfd9dfa834feaec56b06316a4d74f225e97d9ce14e8f32229eabfc322cc529c8942744f9ef789a6bbcc463b765703ef67bb60a502f22440453a0079d1357f3dee7ecefd41a7f5762b58318b526afb48e44bd273c5340079d1357f3deef25e4b0989a338,
0x344d5fcf7bb951fb3975053ae7e1ab05ce64b67dbdff4929e3cc94ef48b91cf4891da9caa5a8ad9cb216d77da50e5d6a9002800f509745b8983d38b31cb3e9450d826b633cc8caf4ca718e1cf55f6725b99eb1e45409f883d3c893cda744d1701cee7a26afededf9ef7c6cfd9df8c29582ec44c4cb982d4c48b95e9b18
]

private def stream6 : List Nat :=
  (List.flatten [stream6_0, stream6_1]).map (decodeChunk 11 256)

private def exportData6 : List (Nat × Nat × Nat) := [
(59,0x680000012080000,0x5),
(955,0xa980000041800000,0xe4),
(769,0x188000003002,0x18),
(959,0x200001020000015441b2e00811101,0xc0e19),
(819,0x1006580000000000,0x5),
(966,0x400000000000000000004000000000000000000041c0402409010000,0xc29),
(989,0x3002000000000881,0x7),
(1006,0x680120800000000,0x5),
(519,0x20000000000000000004c0082808010881,0xb),
(511,0x58000c20,0x30),
(269,0x8080000000008088,0x1e),
(147,0x6400300000002400,0x4),
(328,0x100000000000002070000,0x1f),
(173,0x2000000000000000004108500009010c01,0xc9),
(244,0xe488128009810a81,0x13417),
(273,0x8080000000008080,0xf),
(208,0x108000002010201,0xf),
(196,0xc408100400000509,0x289),
(329,0x8000000000000000000000000000000000000000000000000000000001000020a000000000,0x10),
(257,0x20006800a810001,0x3),
(178,0x800004b405812001,0xa5),
(45,0xa010209,0x1d),
(130,0xa000000001,0x0),
(149,0x80001a3808010081,0x2a7),
(162,0x60001a2809210000,0x141),
(37,0x5280008009810000,0x21),
(198,0x3002081800008880,0x5),
(303,0x42b081808612,0x290),
(11,0x40000000000000000000000000000000000000000000000000000000000000000000001200000009010000,0x21),
(316,0x2000000000000244200000c410c05,0x13),
(323,0x2240000009400000,0x30),
(101,0x18041c0404000000101,0xf),
(197,0x2440000000052440,0x18),
(226,0x65c01224010184c2,0x34),
(235,0x51c0100411042082,0x2),
(228,0x4108000015010000,0xd),
(24,0xc400100400000509,0x149),
(256,0x4000000000000000000041c0208009018800,0x864),
(41,0x11c0000001480000,0x1),
(25,0x40a0008000001042,0x0),
(156,0x40a000c000000000,0x1),
(158,0x1000000009010783,0x49),
(40,0x2442021000000482,0x2),
(113,0x3002081000001082,0x2),
(171,0x4000000000000000000040000000000000000000000000008081008110000,0xe1),
(164,0x81000002080,0x3),
(85,0x300a081000000082,0x2),
(172,0x6008000080400000,0x3),
(116,0x20000000000000000000000010025ac410810000,0x1295),
(88,0x2a410840000,0x4),
(31,0xb002208000000482,0x11a),
(78,0x300a000000002082,0x2),
(20,0x40000000000000000000000000000000000000000000000000d0000000000100c1,0xe8),
(16,0x40000000000000000000000000000000000000000000000000000000000000000000001200100009010000,0x51),
(79,0xce60000008010085,0x4cd),
(81,0x428000e00000,0x3),
(106,0x3210000000001104,0x58),
(87,0x600080406000,0xc),
(138,0x2028000080600000,0x6),
(163,0x200a000080800000,0x3),
(170,0x2028428080c00000,0x5),
(177,0x2c000004210000,0x5),
(179,0x1000e000009010907,0x827),
(181,0x8000000000000000000080000000000000000000000000052103089110109,0x168b),
(128,0x42b081808113,0x299),
(180,0x870428009810908,0x408),
(191,0x125202900901a181,0x5027),
(100,0x8000123008010081,0xd7),
(202,0x10000023042b0c0000090,0xe0f),
(175,0x333612b08901a989,0x2c8487),
(200,0x141808219889,0x1855),
(211,0x42801c880908,0xa2),
(218,0x60000090101,0xf),
(199,0x8000500288010c01,0x1c9),
(205,0x114004a007800000,0x4),
(95,0x16000000002402,0x30),
(215,0x428086800602,0x40),
(174,0x1342421009482a8a,0x10004),
(15,0x4000000000000000000000000000000000000000000000000000000000000000000000d200100009010001,0x2b3),
(36,0x9000100009010081,0xa5),
(51,0x40000000000000000000000000000000000000000000000000400000000000000000000424008000210000,0xc5),
(62,0x44242000009c200,0x18),
(72,0x8086080a00000000,0x64),
(73,0x200000000000000000002000000000000000000000000000000000000001242001009010193,0x682d),
(129,0x31a010300c48b800,0x2460),
(157,0x220028408800,0x54),
(133,0x100000000000000000001000000000000b44636180c01ac03,0xe07043),
(30,0x10100000a8c0,0x4b),
(145,0x4000000000000000000000000000000000000000000000000000200000000000000000044010a808010881,0x118b),
(160,0x400000000000000000000000000000000000000000000110010100d0d1100,0x1244),
(137,0x4000000000000000000000000000000000000000000000000000000000000020123006010000,0x149),
(167,0x3002081000008882,0x2),
(187,0xb02210200000888a,0x854),
(53,0xd24200000c01098d,0x6869),
(119,0x3002081800000882,0x2),
(127,0x300214000000848a,0x7c),
(184,0x3042101000001882,0x22),
(96,0x4000000000000000000004c010800c098800,0x8cc),
(52,0x120008080808,0x30),
(61,0x200120009098801,0x389),
(13,0x1000080108b9,0x140),
(12,0x40000000000000000000000000000000000000000000000000000000000000000000005200100009010000,0xd9),
(38,0x1020100009010081,0x25),
(109,0x40000000000000000000400000000000000000000000060400a5088018201,0x6029),
(124,0x400100002080608000000000,0x18),
(150,0x2402228066a044030000,0x1c0f),
(92,0x1044222a026a004030000,0xaf07),
(139,0x20206060404000000000000,0x3),
(84,0x80000000000220040406a40000,0x1e0),
(112,0x41c0000001a00000,0x1),
(114,0x3140020411003000,0x0),
(3,0x5200100009010801,0x67),
(27,0x6008000000008488,0xe),
(33,0x6028220009008800,0x30),
(34,0x80000000000000000000000000000080000000000000000000010000602a4198c009249f,0x1808d3f),
(9,0x209001840000,0x28),
(22,0x70a8428009859a83,0x20085),
(5,0x4000508088010809,0xc9),
(18,0x2028000002400000,0x3),
(1,0x5240100009010801,0xe5),
(17,0x3020020009000900,0x10),
(29,0x6020300000000000,0x1),
(46,0x1084000001ae,0x190),
(39,0x400000000000000000000000000000781052b00701218a,0x11a424),
(28,0x500009008b08,0x184),
(4,0x40000000000000000000000000000000000000004000000000400000000000000000007060100009010a81,0xe097),
(23,0x108008080808,0x30),
(7,0x4000000000000000000000000000000000000000000000000040000000000000000000404050800d098800,0x318c),
(0,0x40000000000000000000000000000000000000004000000000400000000000000000007060300009018a89,0x70645),
(6,0x30f042b08981ae83,0x245185),
(2,0x706052800d01af8b,0x10619)
]
private def exports6 : List (Nat × (Nat × Nat)) :=
  exportData6.map fun (i, bits, signs) => (i, decodeClause 343 bits signs)

private def stream7_0 : List Nat := [
0xb68b443284edb53abad22667f47f639cda9e0e862203f7331e4a48fe90ec86cb93377fab640c8ad2eddd13377d6ce46cd5ef5899b6a50e815ddffc78e0e85279038dd1d51d41d4823da943f9761a2ea9eccf0743684bf494ccb5feaf520234a2c6e40bfe8dbefa7d6186e5aa17d5a6973c12312640d2c1bcf15fa2263891455905871677a9337c6b1cae850859ed4a1e5be7e0a2f02d0b2f04dac59059d06e5aa095bba4043febf4b202d8bd53c14c02308f6a50faf9c1d0b5cbf42806bfc2ea8465ec16a32563b95ed3b825368b6b12506bf2311ce68f67e33e8fc03dc1467ce7348bdf39cd48247ec14c14da943f97c1d097a535ed69d6373efa15b5287e0e8407add7f54e863db00958ee57b4ee094de149ed72d0a01ed4c753923ffacd49e0e86399c8927920308bdfd80da943f074203d82d804acf4ded25300f6a63a9ffd66b60e0e86e71cc93d8c5ebbd6d82,
0xd8dac08da1768e00f6a50fc1d0dcf24f3a8429155d508d1d48e7ae7ad832909cb7c2620e2186771971f1128d7aed865379f67eba0f2bd6469b5287e0e86e75d0cf8ca25347f11a1332fd40cd7afd28993e93c0939081a3bea329b52328468e90feda10329a87d02266c7c329af2255db11a6d4a1eeb9b417ea5b819336b41af04755d7e944c9f4328239efe94729fe329b53a4d981c1d0a85b49e11129b1b3508d34c1b6260b1e328dbc9ed3c13cc329b53f57a0e0e85b1914473df7aad06e5454bb89849a428e08f6a50e815ddffd7ae0e85030dd127a16214a15bbfda943b2d7fc1d0c3f046959a91101105ac46e493cea055754752ddf591fda5b7f46d0ba0ddf6a50e739bbf0742da5736d05f441e5fd367de5bd6881fbf7ac4cd55cba8804e11dfdfa1fee1489944c9f48d1a08dac4698f9826de2de2da9e0a4e29a28e2761945b44f6284ddf46507798a329bf54be9e2908276,
0xc7ce54043fe75b441bbd43c0f4792fa90854bf549194da943f0743938958bf59c1844e419bc86d48188da943e66b02c3e5f0742d90bf50c0e10c186470a8ca868c94abc8ce86c1165aff5785d1a48ba91838f4190c8179c87e7d872076ea84f598b1b93be9088bddfeb10cc87104e44ee06bd100e4c27bba703942bd7b4f02ce86e51a530f8c6d8640b02f52becd8b7e21a5ae5ac16eeff5cb9de06d9cb33617bda9cc45ec6dbbf7728e67708ec3fe8f091cb0a1946ec6b0620b594c3bfd52e52a1ec1acda90ffbb5ec559731b15119a095dc1a525b23886176ae0a50f646b5ca65e27b46a16b47a1612974791225ea92c5405d8b88b84b8c358329b5287add7bc2eb9e732446582543b71af66c3b86eeef8448434276c8af2ce77a53051a244bd4b016b16b85bbbfd6ec73a8689594a14c0b3b77da943ea76b770743040e40eddaec03f7c253a23ce3f931f2e59eefdfa563b93b80ca7872b4a68fe,
0x383a1c4c51d9f5d33218c39783218c40ca24f47333f90d1d51d91dc85c861f532b682fd4b76c597c8112e86b330336a199767265ab448444aa1ecc472903450e7599976a7bfe0e87831881948e6c868ea8ec8ee52b2d7fac493d73cea8ea05568ba9377abba043046c8aa8a88a4a74d16f5ead11a29750eda0bf52ddb166e6ad377a8752b682fa2fd4b7cfadf8890346c35e83e6efc301573d00c5568d206ad2976a50fa39c1d0b6853e256657f548433849eb9e6bacf2d9e5b4383e36996864214306954204325fa683434513436278437377b52876ed4bc1d096795fd527ae7b071d51d40aad181ba96ad1af2076791ce0fa73085480905081eb67f448c794ba85da3859ed4a1fc3c1d0c0524f5cf4033aa3a8155a2ea4469ab46bc7332ca4052a182976a6472068198f95c11559f8218a831c8a4234da95be93c1d0a182172411972b67d27ae79d51d40aad1752d0c39e3f2,
0x707420371080c76014ab9432a9783eff21a081db9ae5ec765a566316b300f6a50eee5051c1d0e5c3b84130ca32dbb5bd0c10bb2b4a0234a18d20806b9ab08c4280ad42b6267e9f120997b5287e0e854767c4cbdabdecd26301d63999fa2ed248ea8ec39e9128ee67d3377f96d9f8908469a63d67234f0c0537700d9f8634dded4a1f83a1cb82cf3432bfab76940bb59f96c54b15cc7fdeb302359b221850965d11a6d4b2d7f509899c1d0eb168b37693c8bd9f953e8f52c33f610d91ab56c4cbd482d2267dbbdede1762231821733fa80329b47c0e3925fd2d3485599dd5eff6a50f61f2f33c1d0def295b2334b21807040edcd72f63b8877f7298c484ce14e106f1db4b63231eeae712976a5dca0a19ff2f300e79dc2099a259e1762677e69ddfed172176220c46ccf326165e1718b1bc68d3be0f484b70eff73239bdeccec8275e75cc8c378bfaeda976a50ea5,
0x35359c1b6da9438ad0ae0a81e71e53af094a691558ca6d4d6e319c1d0cfc3e4b4bcc15efa7f9f89d2f0f302867c18c66d4a1f83a1efdb2127bdea375894633cc97566be5fe26515ac0ab283c2638bf415ba86a92fe3a92396a64d09fc319b1961e9f6f6bf86f8eff43373edd9e5194bb536c57bceb80f83f890d013250c14767359ae1cf03aab8cbb52cbe0e8631a0231c2033299c420286ecbdfdc9fc0465ed4c1747247447547633947700f6a783a1c82cd2cf8d4cf5c7146c46345b45144940900f52a836538a81686e051918d03c3ebda9f2f83a18d864695886e52c9003da943eae70743ad403cd615c164a206c8b9f6ece4baef61c9cce6772a9c569db9dc127b3f3c395a5368c166bfd623fe65c4d31f45a96117a183d71310c92d5b30d10990286c6cecc42041b6f8edb3553558602d93548b38630971633d7a876d03c410957d6bd4cbda9,
0x47637d3ac4773ab0c60db1023647c6768c38c39edd40caea42b56514c17f08e494d4978c6ed1c1e2ba328537a661cc56604f08f10e713984103658042bd428cc6a5dbbda943f0743ef51e499e4c97c6fa18f7782b565181494d5547942bbf4a5f575fcd529fa636d4fe3d9f87c9582b2697a43b9fbfea5fdeabc08a2c792b8b0290a301ae088136a50e36dc1d0cfc3e4b4bdef1e415ab2815c4a689d57654b4d49426d042ebfee2cc50a0bda9236db5287baa75f57b02383360198f26b640db1da465877083d8ae5925b17c4866b880886073c0e35d570db6d4a1f83a1f7b763ce28dd618ea518cf1d59e11f91af97194bbeb62f890eeb8d810110c3409ef07d7e9084670dc9081020676e6916ea46e828f131c9d41e91bb9d49e81bc11c1bca05a0506d92d1e21e29e3a7715186d1bd06db6a5fa243b83a149e4ac7e63f67389cc2081b055027856222822a1b64fa1e42b41e85861b6d23c268,
0xc65fa10207e8b86baae5099d75750752448a7e476b1df0825117e0ba2ca06336a481383a16c875874bab1fe1fd65b0efabaeb22ea14fba95fc1026d4a1ea3650e3464a3e5fe7a4bf6d4c8fa689e8156a4c4b0409b8155c4bece93fa71d46fe0c51ce0d73993a47e947d4bdfb0c6692cfc3e6005e1ef17eadf24790633d717ed48ac287227201e4d17ec918cf5f0a1229c81c885fb6a6ffb83a1720989de253912464e01ad27a508a28594bf16f91088dba135ac319b531f8b17074231893c3c82a02b8ddc4f654bae2204bfe7d872098bed39117b3ef0db3f03f12a129c29f0bf0bf6925c68e0ddea1fe35cc5f472074d45c888108136f42ce28c3e3da9e0e85f6262fb45ecfbc36d497e042c9187e2696538972204d1bc20a2085681b6da9438c4ca15b1f07434b9c1da6a48a23794d07ab8207bbae1ed6aad86335571423a232ed4a1c9f156fde39b83a149e8ea,
0x1755d2f45e6bb52fff07437bdebe0d170d6671460a133d0ef1a720eca902ca1a2bf99aed4f07439763fbde7146eb16dca364bab3dde41fb20f9f92fd3350fd171e58d6dc8f28670dcc676ea5d6829d41d49121fa1f99ce06327311b9961b4474c0218cda96c874e6a8dccb5941e52ae973fcb9a9fa9a2468d4c8f8b71e91499e8335da9438c622e3f84defdc79c31a84cfb391dac774005f8a8e6bb53084f2c6b84079433833c8ed63ba611fa7146335ff942c0a5f6160152749fd545c6628890ddb9c07f39841436840caa56ded4d6f0bf074291491893ceb0df451756e0c633bf0fd170d65a9ceab8ce76513ba853eea57f05aed4a1f83a13a2a7d1bbf838cb286f8b4bc235dbd9b43029948eca96b574243fa32cb3a788b1e78a78e9dc9fe26e27a2785485462d46e2db2185421cca0058057e4fccd4b5df8eff88136a783a1f7bce28dd60c0325d5aff9c81af9772248c,
0x36a596a5e0e8456958e482fc5afaf1f8f224562e3913900af6a50e409c1d0bec3903ed3913ef16afc03182c4d90e91bf8315015c8c9e77bd4657cbb1d0c527b357ec33c8b672ac773fa6eea2e35fe470d9d3e22b3f73f816bb5c47f4ddd44c5335da9e0e8522a701231279be8a3c18c666a5991a60407f5c47408b993d0c0f786b46e659efacd2ca156f847f4f88e9c2a36a42c206244e2e48c66a1c6e286abcab54593d52ead8d7915122691a4651b234d2182340ff201170d6671439463ac6b967b52877fec7c1d0b641da5f40eb88ce9708942b243fab28234dba61603a20fc8636a783a17bb9e3c81cdfb335946c96b90c07e8b8f2c6b6e47943386e633b7532f44f39141542932cc71804500c1aad66bb5287e0e85b22bc98761c3b475874a5331c3a815757756b707524484707389be7306c88230088636a50f9af0742e84fe01ffedfb9b22fa2bc8ed1d294d43,
0x62551e43af649e75423401d2a8f41201c69c51c608d350fabd774be970d9dc469b522b82a02c9c1d0a5524338d38c38a1e81e71de6bb5287b42f7a8f2ec775c06600cd8a50fb1d0b270775d519b863ce7df72aa563311468f37218cdf8ef428c2f22f305fb6a783a17202d52b056a5bcc0e7f83cb244e46edb9c817e39e0750419c57a1b7d5d2e2ad2c1816ae5ae866d0a7a2d62fe0564319da598ad4a9601e2fdaa3cbe4b3151f6ded4c75392707431cce449149188dede5adb713cfce6678c99c754d74b08b80f0fc47198b83c84a3cb5da91688ea820b429e8b583a289dd782428c737073787f7d1193d06626ca0fe2542d57b3c1eb6f6a50fc1d0fbd46c7cbb3136518064ed74787e7c0548f40b54aa8707c6bf450dec3e551f4d13e76a65d0fa09e83389d90b83bafc545c66510b4f590a4f5d0acf648e0f6c1fe2c22e1050da4d216bb5287b02360b486fab6cb5,
0x1fd545c664d0b48e10a50ac59ed4bae93c31b02bf433d1f3676a73449d859859ed48de5175db2127a7e7631b02234da9e0e87832029f9dd9333124f10c80b48d22720239da94f40cc80b6a50e405c1d0a4f4f43aa60750455767720e3a95a5c6ea14b12fd00cc107eaf5d95c8d94605a3bea4301bc80b6a4a24319f07429cc994cc4e65981cf88e03da2e689a99647d5a4ca29267088d02102d028404e6c360410a98a9c4fc405b532d83ec4049f4405b5287e0e87dea3cbb1d988c02eba8f21c451b924f3a84293aa5933a91f970f12176d11c469b5287cd783a118ce0c8d0b38ea724288df1cce457d493cdfcdf8488c795171a0f0c66d4a1f83a12443980e9549009581ed4adc1b39020d6489a873bcd5ec3c5fa3744ad7037b37c1226d4a1f83a14ac96f3039f450a8b8d7e8ca2d8be2d1360ae639e0719c167b53c1d092cfc3f965313b300e7df76ca662,
0x86023471b7e48c8249dc47c5d0a443aca111206178888e6c878a0fde39309172772191b921a1b9a1b1baa1ba8288215188d36a50e468a5e0e845f9576396698483c8206e90c99b23eb2086845c2e886c52286e20a2089a4234d30e571f639c68e731170828822690b3da94486bc68c7e8b2023e7e62b82e850a234d43db7199c82022346626caa3c86599cf57b30b11b2697eb3b880b50e59d3f19eabb3b9021070d691b7f764918d05cf967a87b26c46a7e692cec3607198135cb3d07b44fe6594fd696ec869942388e54dd26d910469abc061f89f9377b522a41fbae9547452981ce6674cac93d021b3da367530c405b528715f07423a96b1b0f910e56341bd83fd94ce06336a54bc1d08bf39016a319b7a364042b42a42c89584685992cfc3e7731b262f022d988f41279bb3fe1c1f1ab89092f62460b5da9e0e863279cd91ef51b1f2f0e0f8ce93006626cabd82ce17077,
0x707420b9f942137237f080dcd9e0dd4e71415398414368aa4489b5287e0e852b8874791a7bd46c7a7e300bae36037278488aa8e7741f5fa156aba8c0cec884889557687e1319848d36a637383a18da24489078888e78a44478e9dc9e2216228aa2244da905e10a102ab1ce27308286d269091350f39046873c3cd5ec46c9a5facee234da94390c4715a153f36541f60700eabaac33b90210721092384032cbb2d5d2dab7a4390986f234da943da159362353f3ae034a0cec3609c885b5eab8c0ab988636a480b83a17d84ae15a1524aa94d765991a65da3199c82180fc1e6732c8faaaeb4f5692918650fb85efb57c9930405b5287e0e85b28f4198a1c1f188d1f2af62170777ce5f67d030e232e71fd19daf5171c4e6510b4a37ac8526367ae856d9bd92382003db07f8b0414369348469befcde2cf48d2720860ce469b5287e0e84aea3360c93007bdfa19f8af08fc911547cc6db3cb6,
0x38a0cf6d4d8ce6c74c681fa642637172d0c38f7389cc9d21b21b820aa3eb6455a55ccac1c6172da946f6f202e0e84af9768c66271643f83d2ba9fa9623ead2dd94486994dd0238dcc4681192c73e9550da511db4ccbdce0ca273274b379dc4104152d86447ec8512c0df56a24c23e1f6055664f630027e1c80d46f96516c05c8679679618ad8afb69d5ddb335ed68bcce0c0ab989636a50fc1d0da165ccb2fe135732f5d4d12235dcd1cd8ca0d62a39dd5dcbc2292234372d876ca744983ec390af811e8d81042a62a713f1226a1dee676e4338a08cee408234da9e0e85989b288d05485912a8f4232d9129aee1c1f18afef51987122f60c01eee7907d7e848947c11c2e0ee7f5517199342d23842942b15f6a50e11f149609192371a7720919617411f2792850eb047b52873ec47023e55f2b930a8f13b9420ae09636a50e7e40b92342127742017465727915c0d1286047b530390c6f,
0x1039a992e3c76a48f9ee3fb5c9609a2ecad2a997c4083e340a3e543df3ab6fa04dc37441437125038cef8aecef450850d03ca317ac0e5ebb52fa4e54eba9f1376b9c4954e60dd1051040dc2bd0e32bb1421435ea544558554b804d1b7aea6c884b8478434471696aa5e82b02ae49abd74a91249268bab53d7891d12e152136d5d7aea4c24817512e6dfe57332212c6a431e738c38a047b5dc9212c6af11a6d4a1ebbca86bb90632376914e4499b4b921812135d92644bb6af39c4955ee3224e611c11e5fe1041050dc2772862434941620d016010d2d22cf14e2676b8abd9b2880b50ef739b7220402f750619997e7653c10d9ecc4f9ed4e6a2c02b42a5c1d0a452553ee4a5db2077da76a4c80fee00f39d99d9067b6a783a14aecd45805685491392292aafefb8e3529aedf6a439c42e505c86fb2e33c2e5b59e2407ed9037dad119e4c8b4ee2e5a185ce273274a8fad91f319edb8096a718,
0x1a9ed4f5ed7c5ec8e2682b22ce39da94f7306dd97c4083e340a3e543df3ab6fa04dc4157a94340f2bc40e3be12e3bd6a6a61a9eda5c7764c88a08e704784713984143717a9432bc2d510d307b5247a96999b1aabad3020f8cddc0a3e543df3ab6fa04dc4157ac0f40e6a64b84d1aaecae438d7ae9945d75a59e660469a8948a15cc405bef51b1f2f75d7755145063c7dd427a0f9ed4a1e0695b5019d3f3af9d895473f78eb7b90d94e7f3b6ceeb1ab6f6a783a144e7df9fb6d229f71dc1c89f684dc995ee50f14aed72692a9a721da8221d21c1e3b528778f074295453c4e99c3c6ca6626c6d1b7f478ee62c83855ba878ea1da27f07b1a53359d5a7379506508156b4d72f9f23024ced4a1dc6abb81f83a169cce4c92c96e86e67cf169ae5e4052dccf68a0411a1a947d62f14f91c11959264877ab1e66d3c6b9a041f1a051f2a1ef9d5b7d026e20a1b89281c657681e,
0x19515997817b5c0125e3a8778da16597adf70a96acc54790f26bd85ca1b29ef726a357b0f1072eead433b9e3b53c1d09e825524038a38d38c0b96d4e6a2a5c1d0e4a5540ef1d4395c5c8679e36dbe70d94e468d94c1f3efbcd433151e4341c6eea25547c63cd9e1e32215f50e8a0e3a8ea79e8d7bae5fa36051fc4e78d9a5c670c1e97954ca353d68e5c8d39f7de27079fceda3e9b18cb2d2dd9448721ccb1337389cc20a20892256ac32282234d45071d44ca0bdae724469b5287e0e852a9c6abb81df320278ce7df778a08c8d0f41989b2a1c1f18877b0901a36fcc59070fc8ab2dcf10f08f9ed4a1da3a9d735fe306469498fa67de11b939e1cca2439464c6784742788fd82e469a5ed76443023fb07b53d7a403ee3913b83ed39309c873942bf53cddc49a23e99f7847363caae50ea7b9be3dc4bdae5ec4d1a872344086b97ea6b985f576569,
0x59437d57117b0cf56e2c42b894cd4d138db5984bc29e0db6d4a1f83a160ac0ac064b89edc29f42c4a6aec67b50fabcda06c19dd2396a16dea1ef68b5b6ef70548a74bb5291cb50dae77125a897f8bd858b2a0b5da943db7c1d0bec1173319e1607cd13922b25f725b9f6909a4392a219af92192182dbdadc58a3f4de89f6b6a4f9ed4f0742f9e3336638856f51b941e4c1a724e2a540cf68cf3e76dbee8a089449b6f50f931f8b16af2432fa6773e7a2c16dae664ccc592b78fd34937a27faed6d4867b6a68f81f83a14a84e47241621e4b6f6a50e8dedf92d985c1d0d2d64d4a4926b3042f6b1ed1d2523058ab71b69cc97abb299da5289a50a29493f45c0498a589e85d05aefc77a1461791794f1da943f07422fc3abec3903b715c967e1f3b98d2f1783657bef69e28d967390cc5935294b24a5517b0a95252b97d28f2bed4bc783a1b424aef5e6a2c015,
0x3e6c1ed4a1f83a17d860d9e36d1f4da0d7b5ed38a3a703f785df734694cfb533daf1e8fd9da1d99d92822a09742d1183da9e0e85a27f3b247427cb5b4b8dbf1e4bb25d03f6724a088764a887087428ed18faed13f9d91426d4a1f83a19babe66369c0c94a660e9799b6835cbe8bc1bf359fb307b5126860d83d4397b6854583c593b5d231a0c717b8b056799c47d52717b1f8b157713b69fc6d8e73750a31fddf348a3accdaaf1f55d4f78c1ecc60b15cd23d3e7acf3fc7d54d66cb59c03b21b6df5c9f48a2d76a50fc1d0cfcede496625e188d28def2d5831b61628fdf36a232d712503ced4a1d83e0e8727269bb35c42c95cae24a694c60f50e6b24b1b17b25d25b4183da943df2577c1d0dcd2532114a6571377b6dc7e4fe4a454b731c25b1b1af269f334abe4bb2b9a7cf72690b0d72b8a83a531f3da943fae31e0e86db4a0,
0x12990b8eeddb77b53b547cce475c3fa2d2893236b2a0d30263c7840fde21ce27306c86e157956889183da9e0e84aa0b67545b9918b4305cd5779c8e6833d0c83710d0e6cef10d89e10dcddec9410d1122b70cf6d4a1f83a139e233640b10ab377eb8c6db4a06fa94260d2dae5f6f433d73543422adeb6f50e6c0da033cae4d4e693513fa46699da508983da943f0742e4089c914e44f18c1b923c515035eda0ddb5ca8907a98250a1742c4a6876c2c6ef5bf719821516d4a1ea39b268e0e84bd8d81e1326a53b57888764a84e83fa874a088702a0da943f07428e8940f60f5c535b52878827dc2a97c3f3ec1b06764403ed3686d4669d151cd9fd47d4cee6a9c183da943f0742d1cbe2d83a7e27628e63463a67d330ab47d5a67f122b36da0d7d4b20535ef92173024a624cccfdb17beb8c69f8ec81e65969936bf2620a6ec5033833c2f168a3b4a10e67f60eb7,
0xe841ffedb3063a3e0728c9b5204034056101ff12d12b28c27b0ef2dfb528775d299bf8041fab336613f1492b72b11151dfb5287738e0e86f791c1191b22733d6b7fc49720a6cc18c9bd54a9f4a62a05bf6db16c8fea6ab7162c727bc6c88cd896230ae52703aab85b36a50e2d9c1d0d3f35cbcc00c09c7516bea5a7021718feefb894cfb55bdb5e3d50ef58f2131a6f16cda943f07434fc6c0da1516efd718a5037d3ac306eac6042d82accd55dcc39df9e5185d429294dabba91de5fc15039c0d94e60b668b65f92465a736634c3dab8b66d4a1e73c1d0d575ef0eaeb06750e077ac811d58eca27b2875030275288a6bdfc44753f12094ce715dce61fb0d952015050c3f668c0216c55a55e3bc5b351911c285a6f2a0d65d17155435dc76574955d5e1496ba316b3ae2da71aa8ba701dd83da943d3f70742c74c68d8c6c089c2acf18914f14fb8ee19b60df684caa0aafb3ab9a2a0,
0x10d11c2cf2b614e0c56d4f07431929d2a02371ab6f6a63fadc589b20c3953bd8eb1d2973de737bc7c08ce233df0b011a4cb1dfb528718a3659f07437d188d5e477b9939e41f3763a23ce28d8eb7bd23a339a3774e63d03a539b37839c25a25c61b793a14205b71f6f4fdaff5d742253d25d42351f4df090314800a2049877ed4e3d4bc2b23ae510a70315a2d951b6f6e89192d277ed4a1de9292e8dc1d0bd03a525a61ba142047ff60bc227c61192e8fea1226f1dd4498b6992d0c55769e82d9a368414ad0ad4538b7ed4a1f83a1c58b67bde7146c7a7e3003606d07e47bc1f5456f8feb7162c724a66c863a7a4cdd2666317a0aae4a0ba450bac3a83ab3a92380a83667c4a2809084dc9080dcc968dd542d4158bda943f07439494fcc686c1eb8c5cf2fd1282e91d61d40aaeacea48908e4fd1397e67389cc1b220a1b45bd6fda943a96c6b7d571813c4ef6be2e0329f360552,
0x20421338c88b17b3690711cb0832387d077c2424e2c406d5351c1a01c623a2085b65a62861deda9ad872a75ca194f86db6a48f30b9039c3914e64e93931050dc61039449415c162396397278036a0c31434188d07c34df1e2ca21f31f711d0c56d482e99108508034dad167c7159d0d06d4ad7a3cdf0742f1c4e89e1a089cf8a6444c1606c8c562423953311e2a63bc315b2887f8474341b52877e8c3c398b8185f9b2d1f938b92d389918b41f9793412c2132045a71790791cb08323ab88938b108007e01b54da29597c0fa6302d6e5438c414b6cb4850c2e1a87738c3c9cc9d220a1bac202b82c4170cb4e2e4b4e26402e3718b52501fb5cbc9a3238d289610981b688e34955a5539104acbe08f08207d16916d8a185c36a50f88d87985cd1be61b6678dc62d59d5a72bd35cbe7bb2388231513224a90209601b2c018a5ca4722f823c1f41de1a019a1a658c4fc17059e5b827e2865a6170d5a25a429c1ded,
0x4cc943973962676a4813392bbc204f02b806d4193347d8a9f14cee725765744e4cb9c6234e64e941f0d3717e2cb92883c099da9e0e852a25b05493388d07c671a6a2fe3b5db247e1026d490211eb58ef31a42ee217284449502a4996ec868f58e0aaec0e85e2d0ef6e354cc336332cb4c9b23961f377b531b95df0742b5afb31a10d65a7153203f6e84cb7311162d4a135cbf15abd8bc888b50ef733b723152046771116a1c5496b8daa30aaeceebfc426472b490d6e1e2d7bb594a710c50a91026d4f07429459c98f42a43143a099634c6cc6aa2ced9577d43bdb8783a1a87b50a7ecee4b5fa18ada94394efd047b9063d2546134a617710b941706346c618ac34cb4e2a6407edd036cdcc4143712503bce58f783e1b26e41a64087e6ba8cdbf2155437d495d570ee434ad850c52c4d83e839c3a0b042e1b52e5d8409e04b44a00da8e2c52c40c80fa6a1c2b8b4d72f268302,
0x3b03ac338b0ca1d5965b01dc1d85861d8dbb43f01e0da93fe75d2881bc204f02561a2da9d00444bf87a47b0b4bd03d71ff25c4cf23d43d7703db26721be037abd1f5e936615461b6a50ee48e44918479846f1de7389cc1b4c0020a1b21b05bd5a95483f742fd8c7481b360eaeba955b32a280001aeca0b6b8ca9faa2d598b80b921c1f18600a58618fd21d887afb21d15c89e86687896a16d14387987732359623f56882759e19a19ad5b21d61a21ecd585b8180180da9e0e86fe1c70096968680232c152d5d757fc7feffd2e38a3bdb5287e0e857e9b22a3393385099c8f5d6fe1eb1d41bd9ec1eb9d49be1d59bf1d69c005c2bb81f8ad9947d4ed7ec47ed4bae93931d86d768e0c3687ec09b16170da923dfa1f99ce27308286c86d1549d083ffdb660c703944fc1272ed08fda9e0e8513b9f7dd229f71c89f69c99ca133ef51b1a2676db17089c778c3957381d09cc9d26c66341b8,
0xc3c184c483399c5fe757030cb35750e8ef37c9e1800fe6fb4fc3083bb5e177e15bc3bea1cd817e8cf393381df78a61cae1e0c262341f19c698ce077f88c67f849e2ed3649b19c1966af82d5bc55bfc99a48c1df50e479d107e3014fc308bec6c15c4d72fb5a2182fca081dd9738bc5d689470c26e1e4a462860350e6739afb52d5570ef5ddfe2395a509b28b3bb8a1fa6411fb52878768e2b4238075c063ba541b80a93473b90797ead2d7426c2c1df6a50fef79c51b1f2f934fd3246c0fc8e797e847a84c3f11de7389cc1b420a1b21b05bd5a9548a71d083ffd8c726c658c1d5d752ab66545000035d94163d6d71953f4ed145ab31721703b20c03b314b1fa2876a50ea5e0e85b217d97eaa230c9502a52d99dc5c85c155c6750b1b2ead98f5947a633a17ef237e87e67383f6c3a9ccd98f03046d08286c86c068a581bead40122a8ca56646a27e1807a423e1847a052425a,
0x36a50efb91fd79df59a5dee1e85aa3e338a38d4a5f29c61f3b149201f41079c89ffd38726c5b946471371671050de2646014795e0b01cb1e31c072e5ae53019023f4a78a195d860350ebe86bd51c9a2f6a49dfa4794f7b83b91fb6956a90c103dc711fa87e2ce425edf4643b9af2fa64d546925edc5df48e59628f65c368152849e80efb5287abce0e8495299282d22950dbffa1d59a174413914b744039323b2fa5aa39407f291b6c5905647167265478af94c1cb9cb15c95e0a1b8ba3f0400a6099d1d41d222ca1a52a1f82ce51ac5ed4a1d43c1d0b0564def53749b4dc73ebc9a304c90a8c304c820f4323fe94457dbd0f8e8c2f226fb45c1f2530050ed48c670742f31b116d110f910e50a8cbbd8b12f82fc8583fc2b446f3aa52bbc5e5f61c81dbb1677a67d718a36a115ae7c55afe232d90e35198725a1be2f3b52a18cc4fc572472248c9b8df95,
0x1c89dc09a2201c984daf41e728578a54362c91789512940825823cb39534ca8f1162fe2e8b1a2e2a492b2f8d1c083e322640a3e543df3ab6fa04dc414370410300af0ef8f1bbd2d629813e0c92bb2d240f0cc40e12e15335924a3561a7c5da91b6ebd7f6320a63bb744e85c88c300ee0af026ef8f1b962bddeb8aa6148d598c80c93e31603e50b73e713e0be0e03e82bb4883ea1396cdf596919009706608e8a99ac1ab06b97fab5cb582dc2dda87c8e22c5145161f823f6a7af52b4471af5a929102f8c5ed9c0839764740f40a1672a70f4ca9856c7f2070970a99ac9251ab0d3e2ed4a1e621f253b2f02fa8b8c5c5d59345e20f5465b8bda9229329e2dcd6b85f221762f6f692290b12033f8a76ccd5ebbae2ed4a1cafc1d0bd6715a885932c99f23d299282ac052a1b7fdebb439f1ab3b5442e7b23bdf2a52e44f6d8b7cc7ce726c8e7d07282cec584c9050de28f0c01602bc3963c6380e5cb5ca603218b,
0x97a706f90c90c0bfda9c5f0742d91c55f8e6760daa1828f864996a0e15a1be4a268bff3118bda9e0e84fe20f20e86017ed38d25b7e9c61c4324302ff50e2c8bf5fa37ca8c303843ae43269c5f535e14d90366c89abc24ef96e2f6610a4bef6447a003aff6a50fd7b5cbd2f302342f7061272233a524b0404900fbbee3911343ed39320f20425139411f19459ca9b0532a3d940458bf5fed4a1ed6383a169c16417c1805fa37ca8c303844dc35243238533e945a7037d78bea712d4429ef72c706036a50f981d797a5bb73da5ee0c23d94a4960809201f77dc7227702687da7261341e4084a272857bd711ef5859ca99635492565f09951ec5ed1c083e340a3e543df3ab6fa04dc414370410300af0ef8f1bbd2d629813e0c92bb2d240f0cc40e12e15335924a3561a6301b528742c75edc12a1079ff184d43c1a35e0e17e9142a22f9b5287e0e85db929ae6ab02813281ae5e9681188882,
0xe2e87e7e4b4bc99da943f0743ef7447f251b1e6483f114bf5fa6c85f6a8fd72bbeab9e49e75085275475285640ccea85aa48a4e6d330bd55d941096ceb2a1b420ae2a56eeafd2c827389007987714417fb53328ebf06abd4e2c93488b9c5df49f9649fe2c89a8c79efa676a50e4be4e2efc1d0e5d7c97d1dcb2ba8bb81b924f2183a8429155d52a7fde72c80c78ea555d96d605ef9f9426fd22424673a238ff9dabb68fe5fed4f07431c51b118d16d145024cbd4aa0d94e2a05a050d18d01ffc5ed4e66c3e5f07435790cd692bc6343132343215f6a50ea1e0e854b37f79ce1f9f61c831657b9a4a6ade174744a0a6e7ff43b26b31a9e09a0afabfb420f92cc4efd77b457c93be3f4ba3289cafa571cd6e2c51fa6915f6a4af64d0b8f226e39215f6a783a16c81621565f8e6760daa1828f864996a0e4a20fdc90e88793d75fea1ec2d38319c8692,
0x33b0ef49e3fd02ea86a86d86d4967f0f92afa1b959364d45d41a88590bd9d4a4729206136a783a142e4ac8828803bf6a50e4be4e2efc1d0bb93b8218217657f549ea9ff76feb626fc40489e35c4e75e479de99180aae41c184d933e0744c1b247f4b6999a216dc459434a28a2032c47ea1f242874bc6bcd7184d6f8b4f15bda4e860350e73c903bc94ef2c8d7b26c999fd5e01d218efda9439de8387e551890180849ff57322b26ad62aa3e17b58f4e74ed1dfb274cbc532ac7f5934dc44744517b58f4e74ed0c06d4a1dd53f771ba95a6aaea1274967f372b0245047ca7d9fe7d8fa3365939d3b477ed49ffc1d09f943511e47edef1aa1b67ae7e7333864ce3afda975471ba95a61a1d424eb8a967f39cd65811aa12a2823e1ff4fb3fcfc321a439c566c7d194868609cc9d28fa1b020a2082061ba9ce9d02ba2c82426405984fa51a1c81da1fe1fa58e23f53265867109
]

private def stream7_1 : List Nat := [
0x58db7ea065240c96aaf5399450ab385e3fc26190da9e0e84da9b20d8a8fdaca7329225c1b922ae65164722accb5c8f50e314764b64d9391b7c5a5bd908a4e8dc92c62b50e839c3a06546939b18618cd9a3e43690c90031191e8a80b22430c66d4a1dd5383a15da36a6c8362cec7fc75029d4c3a9593546939b3f218848a3fd20059058a1b6404a6afa18ad67ea7450188da9754f48c21b51b11feea07e4ea4309b52ea9e587e62764ab985e164d359927fbfe3a81aa54c3a94b770e8186ba4891ca9c5412006136a461383a1422866b48c40e76f0fcc4ec6292b2f6b43ae69032f929236fda98ea7247ff83a140c8e672249ea48b2681d229a8b8316418ad36636a6c8860b9aa3e19265b5b83f2c8b21d16df84db7ed4a1f83a13f83be0f23a9c91ff83a8e672249ebeae1d0736751186b606c829d931822450be0b20c4687e627660830db5287f4f8783a13f8,
0x3af394a0708aa22364f6a50fc1d0bda3d92fd07387a8e6e73934acc583ebfda9cde4da2553f82f6b2689088a69c88e18cbb0c9ed4f8783a14a27ae14c2f4dd6af58950e358b0f9297d2ff50f21862d9bd1ea665172cd77186062fa60e714679e7776c054713e42c8605200d7e4b62f5e3f1de84dc724bfa68c2f52f3ad325948973457d792be2d4abf78fc77a1371c92fe9a30bd4bceb4c965225cd3ced4a1f83a187e82072076e5f91fb7a657d9b232bfadf524f2ed1b51b13aa3a8429345d4a15907a92216aa349cdc3d42f18155743c35e1c21d0613d33b103eae6dcbfda943f0742fc87e5c3bf35ce1ff654fd1abd0c6c0829128db999862239efd934e42545906cae6929a7886120a2098ffb442c786136a5561d728a4ac184da943f074273dbf2bfadf524f37f0c237e0c56461f3b252f0b26190e0e07a3c648db1c6df1692f66f642647cb1ea544f44ee,
0x2e3aa3a58a663d0a18c56d4a1e9be0e85b1929859bc27fa6340ee2e3b4b7ebf03146594cc5ef78c84f7cf84f898615f0364aa8aac4496dea1d07337713165f82adc76a50fc1d0fbce6bf7b085871da5bf1863591f91f852805a2af8581a72db16435ed4f07428489449510314ddee348988a4e30e283092d477c9902c991ed4a1f83a17ac29bd71e855825034e236309b5287a6c551d74a64a0f091fb53c1d091f0ac7fc294d6646308950f98f94f8c3306b16abbc5991e8d7a8a4ab8a1220566ca06b1a0679fe079b3306002f35edc8177ef9e70cc6c845529b18a16a16647ac8f46291f114ac98bb67b140c568a10a8567228340315bb7a265cb176c50c5943184d16a166486dbf6a783a14244a281c2f5a8a69bb964524a87cc55df29321f18590f388fda95ff074393f0e9c0a69bbbd1212a1118529c69c61c52ac1a2778b5fed4a1f8741c,
0x18149055317b684ce5250c1ae9059bf81a6613b00ec1c330c7da943f0742a363e5f24c00dc97d222a148ab51b6d281c22d1370c742c997da9856e0e86162168fcb8785e8909cd954470d80da5b62f43193716ded4a1ec985a1d7bf44a6d1017ada95fe0e86e30d465d0d10c0f790c8f7cf84f896d8aa48454007aea546b261b2b6f6a4829d53ebc1d0ba845c4523a26de894ea5174899ef89259345f57c0d95fa4602a32ae4e73a44541143965283d11883b85943cce8d158b61184b211602f516916491cb7cb793adb7bb370a708a6844c452150b8ed4a1f83a176e3f842e77072277272635b943632f92645984905a1477123ed51281db3c2ed494429b6dc76918a42414a81a661af5119121d98529d90628f42e6868323cddb7b5287800f7ec3c1d0db631495169b9a76cb8e46ed494d9b1498b0d03fe1e83ff3b270eecdb344cb8ea1f5341c37a91e21a63647be13fee298d03,
0x870338d80d910443a2a32264546ce290628da8dbb24ffc7c4a63fed10b1e33ed482c7547302ea272280b21af6a615b83a185885ae1e17a736546703604154616edefd930d92a52ac14502e92ebb9af2bfab1e8699cbe5f6a50fc1d0fbce709a1a0e64f873f2b269cc1e42e0eb2513a0e2e420d3665fc6080b43d18c4507097629cfa48685e9fda326109da943c2c5a783a1a191f7dc940e1abe16844a16044e71816471447a08eefab03ba1ec2b4294981fec9ae411391405933f91eaefa1ea1dc75141c63ed4a1f2fc1d0b1d28326e1168ba671a282270b265f6a50fc1d0b7f37e31cfcb8741c83c9cd460eaaba86be7ff5e6d90385f174c8c09b317720d2a7cdc1c34c5c58fb09a1d345205cb49e3fa87b5287c95de75da25584d930b419d298dbadbb4420639d434a28a2032d09d18c63c84ea1dc769a581806f86f636293007eaf09,
0x1c1d0a94af0fce4197338e7d3c55fe579992ac2a82d19344a6846a26c644e24c1e0b51cfdfa782c8c050742f867da1afce7ef81dc4fed13645fec0d141bf19084c0f6a50ee114bae94dc5da94391eeba50384d6894d299456981ed4a1c5a2c99d74a0b8ed4a1f83a14ce766503641816ae2d5dd9766b6b8b43681ba2505cd3a8429345d51041d4a158eba2ba92216a2b20785e36e600b2a8a41b41b01b28a85465fea1ea2e341ea1e99ce7ef5fb1e8667da97ff2bb9242eb4c412fe2017fb5287a1f07437d4dfe4d282c98fed13b95ab603746c81a06b977228c202c943d6a22ecd6dfeb845a1a88d793dfad0e87b5287e0e848fbee4a0c9b845a2d289c9008f0e3177d5838a02ed4a1f83a14cafb364657f516aeecbb63df51acc085a1ae940da06e8ea9efba8429345d4ab385605e1cfc903064a16a739b8ae87a85e3388ac878b2a,
0x2388f2a8a31d0bdaed796b2dc5fb685eb44ecfab9a7ced31fcba4c4ec3fc39db5711ae6551950b8672e16ded4a1f83a1b42f58eae115444ecd51408092b98e33dbf6a5e22d577a3d40ed3f185aebd13a3fb6ee69f3cfa9887f6f3b660432d26a5bafda9154b6d1ea33534f8132cf78f7d6decc4ec3f5c59557b49b89c54bdb7ae1e2dcd52fd7cc4ec943f5c59545f50a50ad2e152c85151a497b75fb522ccf9f07427687944f96a5ed77dc2687daa964a88ba90c5c23025763da39aa9fa2e64fa2541f6304ebf5b21a88ee50a07b5287e0e8475708aa22725566b03a573c76a50fc1d0a658e9b197e2d5dd977331d11d45805508092aa075fed4a1c5a0599d71d727b528763a6c675c5abbb9984ae1d45817faf117ecbed4a1f83a18e28d8822658eb9ec57d33c6c45b44438b15dfff0e6519f6a50e684680688e3496e305f857da9,
0x1321ae2958db44ef16d7db8b44ed7817fb53c1d0cab37ed08d4489d0782d42c90759642f8718c0403925128cfb5267e0e84af9352e5df61db9e2bfbbc5a91eb6f7c0b4e8ce7efebc551c289d1f8af676da4e52e2bdb1da13843de0adefadb32dc62287c6862bda967e69475dd26125fe29453e02b56ded4a1ee6b83a14a04a6fde97ebfafd63a4cedfb5287e0e84e7ef732d9b9a2450f23b839209a542be4274c4d083c8c1d7bbc39b27d27b16975fa40c375d79401482b875faabcab4f1f5fb1fd4d1966276db3de1d8fb3ea8c324331d0aa7bee69f32f44ed1ebc76f78ed4c5e2ff83a139fbe173afdbeef16a47a81da616adb708aa22724347e2f5313b250fd7165517830221712746608bfda748cd4d5ef7ac581c20564057183317ada943f074294d734abb6cbe62764a1fae235ccaa2fa42e19c294b842b5b7a87166,
0x191e8bf0c66c1721d0c56c1721c0c36c1721a0c06d4a1e0b99e85fb60b90c85f350e8382f5a8740ab6f50e810295a87400dbf6a4f93afda9439f17c76a4f8207b527b4a5da94396edfed49eb68f6a4f51e3b52710ebd8f57ebfda943b273aebfd439be17ea1cdd263a873723bd439b042f50e6bd43d439ac7af732b17af24c597d792602bebc9294df5e4898cfaf2440a1d7921015ebc90735f6f7807ebb18642af22b6be4caea5cba85e2f3b5287bbc5a91eb6f7c0b4fbce6a16c881cc4ec3ed2883d43304fdcbdb2a2930b50e9872b88cd13b622316fdd4289d1fe3f46543ae1e2be77355de5417cfc7c543b5361f2f33579c1d0f1619ad2d78c68626468646bed4a1d43c1d0a96558e7ef9bc3f19c5a05997e94d734ffe8753685d105100950e3529a78,
0x36a5ca1d723ada971e75c8e36a5c708d36a5c49d76ef6a5c01d722cda96fc22ada96f275c8a350eda044da876bc89350ed14445a2fc2fdb5305ccf0441b5305ccec43db5305cce8435b5305ccdc431a8766a210d43b347c7a87652206d204204da96b482e204d43aff0ff6a1d7d07f350ebc83f5a875d41f8da954275c7db6a5501d77cf6a54f9d71ecda953c75c7a36a54e9d71e4da953875c78b6a54d9d71deda953275c7736a540076b6a53e07636a53d875b6a53c87536a53c074b6a50e9dc39db529d4f1e8d10e468cc0e368d70e06a1d3306fb50e988369b53c1bae365b52871d5d71aeda94ae75e75da94ac75cd3da94aa75c69b6a52a1d7cd76a50e94ceb8d16d4a523ae341b52944eb8ce6d4a1d281d7198da949e75c65b6a5271d7192d82e43c,
0x1e68320b8663dfe5fad8d0eb033407adefedb40b20a854f639f9e758f60b90d10e9230d75e7eb268345c5a6d0f8f337353a0751c4d07d77d27f9fc64b417d547118b91115f5da98f075caeb6a63b0adb6a4f52b4da98d275cacb6a6338ac36a6301d72aeda98b075cab36a62b0aab6a6281d726f6a6219d72a6da98842a4da987c75ca8b6a61b1d72a0da986829cda985e75dcbda985a296da9850294da984675ca4b6a60e8a436a60b1d728eda982a288da9879416d4c073ae501b52ff4eb93f6d4bfc13e6d4bf53ae4f5b52fc0eb93b6d4bef307b52fa0eb9396d4be71376d4be23afa9ed4bdb3af7aed4bd53ae4b9b528a4b1b52f34eb92b6d4bcc12a6d4bc73ae4a5b52af75c9436a5da893b6a5d89d724cda975a75c23da975654f6a70dd723eda974a23c,
0x94d5b93586104bb93ca3204b2cad33216ff28f0c344f9646bcfd74eda93bfbeda5ef39f6cce8fe59177cbe6cc5aa4277c7284bc59acfaece07ee73ed8b16cea6a3f6c0255dd033589a5b3d498aa384e68b2345a0490598eb86334cf0954753d4096c0861efe95f7be3185905854185942fd5393695b8598ab8a158febcbf5d7918a450c08a7461a9666bc8aa3868198a8e611403e2183d5337e881340595af3ef39a4dc325c8a0f9839871646bc8bf4da56e1846e4c812cff6f1213d02c8ac0f2d2639146893da93e4b1419898ad1d6a1a9646bcdde2d4589ef399630c60d156e4d618412ee4f28c812c6335e5c340c8a089cf983d4d188129636d0e53450607c662480b136a50ef22482cc2d105ccf5efd6e1617bce6611b93204b3f9d77bfb53c4a1f3002c2db9f6ece60057db52f35b9369effbce6611b93e4320b043fdc7dfda9,
0x1662ced9d45c65bb8f6c53c32a459db5305d3bc8f841b4a2837ecdd119b388acda57b3d7980bcf133953bc314301779666d4a1cb12830b29aa57c59c598315517196ed5d7934e07df2ceda069e41987bbc82ae28563e7bc921f344717d2599af33b904ca8b2b5e6e76730033c9dfeba877980bcf1305c87465c6553bb5681a792a71eef20ab8a158f9ef24880999c5f4b576a50ef30179bee9ed5b996417e3ae6e573d731240875f9f492f3fa9c1c8f5a095880a153695a3d391abaf305df579c052741859087459859573b3c9049f0bf54e71ea760c3c614a4f681a790810719eeab8a173d178b335e45a04920b87185f850aa79c645e75b9e1d41d25cece29a6ee624f90da7716f101adab529ef05e9b9e9b65d8a3a2cad2c42c8df79cfb65902d02cc9349e96441724d0ea818b235e6ef16a2c82ca9ddc340c8a0591b52877982e17e,
0xda943f15c311905c3ac454cf037a879fbc85535345253c974c551c340c404599b732be60cc48a5899c7af3db39fbdc658c3a07f24cc5694879f30730e24ebcd8a51b5df2a4ab5eea2cd3819498719975e4924ebc86a69f8e6cc20c837258daf267461db90d747412b2fd2144ba5d6ab8f67629601a5bbc60083694506fe232228be12ba4b8f6a50ef305c43cce83ad8a1a7022a8e11a69b84504ab7eda8b586ada467d37c4ba5da9793e021e9f434e06ef3e49c4952250f99f56f1ff67b528779a8be60f3a905ccf4614dfd03106c50b192b9c7af301c4e96079321af8d8a5deb9b0047c6aebca4dabef39f6cb31c7b3a8be60f3a8620df92bff95f867610b927af3b382eb0021e43a34e041b250f99f4d61ff8b71a349b89a6d9ed045b04a52187960ded4ce516758a65705c416763fab687869b0784d9ed4a1eef,
0x52550e3576a50f05c87940c3ad0e0be0cc4d040ea908651a08b49bf0df5775bb3840f668086b5b49e120d1b51e1a0d99f12bb52879b49a03e271ed4c171268724f19d10f2eb26826d1bf24ed4bce9f7381e3fc5e1273368f0c7bc7c031a578fb05c2f93a951887962960049d79c0cce7c78fb52f373b3fd64fa02f39dc86be27c06045f94395513394fcee2206acfdef2fdcfc68999869e1aba87b10adabba6aa6d26c0a93576b68a243ac9cb1e13ee2a5cfa703574540571392b3b528749e4e0b893c7accfcb329a1b50756d292049ed4a1de5c705d50cce83ad1b354d3819a0154920b140d7469541facd776cd59da943bcdde2d54c92c505c4a1f93e9207c9a5299280f82709c7b528779b9d9feaebc9049f3ec5f875e3dde5f8c4c2df1f4b29c6598d506ec528daa32ef16aa64626250fd4935741b98a60c4500fb1e9a29281b,
0xc8d9db4f81d2fc4b1aaea732987bc86903e26d27e45f0f0cf0893da979b1482e2049f43e067634e064f0f906185f0b24fa46764c39ee1fc3f5bdf5da943bcbe66d27520b8f88b7c0d8a2190c351b7efb9da9e3fd60ba72ac53c395b3b4ac50349e0bf6e50c99e2d395adc3204b2f250fcd971f5e673a7dc9fd3c33c217717c56e5a773b52f305d5fd91b3b69f7381818c50c61745047c88ceac4517f17717c1fed37115b82fdf5dac2baa198c18b0f973ed1792681ed4a1de5f30779cda4ea18816e4be17ff2b9d842ee3ebcb568338f037cbcccd0cabdfeab575e49305d3c88798118aa1cbaaf2ea7b321f5e695081ed4a1de67ef7790d982ea9ee7bc913d9e12792b8199ca1c67a43aa0624ed4bcdcecff582e93e79cee5f86042dd3eb52e7bd33f5e6be0ccb3c71f6a5e5abc782e24b3c4fdeef21b3cf79227c0de7368e314a17c,
0x6d4a1de60ef39b482e67a6fe81a4b1c73a93f7bbc86cd4f3c97393d2a39a089204d6d3ed4a1e0b9281af281a4b1df4182dab3693a93f790d9aa079227c90255abb5305c314ced67859173049196ada312a9edeecb4acd5d79b9d9ee6056f983bccc43465912402fc33138daba8b5457b52877915e8f1305c940cdc32d258efa0ea7ac3bdd88646875a7a562f2b28af6a50f43905c2d96f38dab5caeb21e4520a145323662778e0b16f6a50ef33f7becc1754f5cf73c9ecf093d4fc0eae872f59178b705e8f6a50ef259124153905c2fd38dab5cb578ebada38a479ca9eccf9714cf454746edc54a6459b691aa6e8d2b525c124b2a2a3485dc192404629212a793816cf728f34e78215ca02a31451094990af4564d4ad02bd41bbf05c874ab8a122f71f67ef7a9e01a075cf55373ed0a6829e8bd7acd5da97949c17357b673f7f1f73f5afe,
0x27fb351d4994944ffcece994f395255ab0d5cf6480551c21f784b9d533c35035565cf6a50ef34f82e17c41bbe0b3e2674d39f03e66d061ae76727ea429fa3321a0369f5e703abf8d976a5e69e49a68bbc5a85f8720967e1f9809c6d5ae557a7b2b0c20cbb901a77199881f03ce9fb52f39f9bd120a22d773325c34cbb8dad3139c4e60de2b02b213c69f5e4d30177ccf9862caf395bdf9a0a5976a60baa22a719d24b2481c2ef9c5b49109b529fb5287796ad0e41733a0ea6980e05df92c719eb16f2412bcb9438d1d3563b0874f3294f78d9cee076aeb693c252636a3c31f938f60b90e323a9f47b5305ccdc3308377c17258ce9f124ce36adaa8d88dc2c0d5d920a680f9275e5f2f39b4b9d9e480c406191b27e2ad7c48dd6f8e8d5da943bcd060adaba7a1c16cb7d5ae4f5aa7bcb9f87e4d262b12315240691c80d68d2ca2b,
0x59e0b8b3bc3608ffe562b7cc1de73a9368a56c031030e67ae7e5b2520c974aa30c5a62243c21c455a1b786ab0a384c0a721249fed4c1733b4970bf6aeff5cf5e6406109683ac017c0fcd80af6a6c020b886071906ef82e750c38c48628c219d8ff9ba2aab881c8211e2d41f3beb3ed674fece2b6ab7f3a93fda943bc8ae0b99d99e9bfc96708aa20ddf05f1cc48c38c22effdcff3bc9d357f34f250f97835750f2fd4108114fd6be60881c3f6c13189d0d5da9d5dfeb93203084b41aeb1eb0e6b00ec9457b41950d3f9fed4a1e7f672df5736991d9f6a50e8377c173a905c61c610625c7cd9fe17fdd9e8602cf35de5b2f6ea81b3ec7f6b87a53104b67da943bce56fff84b3ac120b8879f30779cda36018833d73e4b2a992c980f08f0d3fda943bc8aecad582ea7d0e33a0ea6980bbe7192cb9a1c68ea783a570cca243d625d2404,
0x247693123fd5d5c50b30922313575e6e73941f7527dd576f408ea02946193113d4972751aa121fd1fed5d79b9d9eab6930a306cda4f5e6e66ac6b4fbaaedcff05c975e6e61f257dd576e5e01fda979b9a4e811af1d77dedcfc85ebb6dfcd56fc14976e1e29e54cedd12fb7af373aaedd140598472c09149ae0ff819ea5e26aed4bcdcc8c88b82aebd55cc9cd1cd88386e06e882a538bb86c2da857af3730f92bef6e5f493d79b9d675025b06ddf67e55994447fcac76f5e6e75b955308b3ebcbe60ef3310ac825a049fed4bbf4175a000c812a1aa21e028c2d092773ed9cfdf3fb2d9ec005658c97a5a8a6761fa9b4b9eae416df8af6a5e6c120ba8daa2ace8642d577cbe484ef83e728e117e9b4d99f0406cfb528779acefde1718c1733b3e60f369b962430e67aa2a70904c612b3fbc24a13c326059f6a50ef33f,
0x6610757557d6a49795949be5175bdb5d6259f5e6e6f983cda3ce752b236e615495534891710e197693641ed4a1de6e6ea9c76ad933eeabb77523f245089088e88a2f234e078730ccf8a6f896c5d575fb8e0357682292a17a1ea0ea5e8be3ea1de6e7db7dd576ed549f1c630bfef3184148aa78fd20e1a6548ff12e83aa0a671aba527af3731ae9d76f575a5e3ed4bcdcc630bfef318ebbeeabb745048a78ccd9a5e28bb9ce9e11f91e228406397e20ebcdced636f5756a5a5b7cb2ebcdcd26fbaaede9f46c3185ff798c9a8a1e47c9763fc999ff69aba5f0224eade224f5e5f2f3ac8a4a85e632701abaf3731986bcdbcea55d55f5a94f576f6a5e6e73fa047dd576e03754edbfe3a814ea61d4ac9ace7e537112111d1145e469c0f0fe5987326cc85c81b3edb076c95272fd444d5edebcdcc6636f58c03d79b9b56abb7,
0x2322c3f841a0035c12d12052694196bbb24ee6909a706121b0aedcd1b8a9713c4f4079a638b50e67256ac41089a94534286dcebcdcc558589f691849db9f9729366192c1898e154c36dedc189089187987a882012414a54ac562c53c4e0fbaa92cd16020f6a5e6e7010ab55d7952a086923f817a42eb3625a24040b2d0b15680651b2e2c9e3d02d439b0857e5ab10b1042a21460e129a0e60e20f116c4832dd0f70574ae39f39ca64594b90657ad827029e26c58439edcc8208295a96489c107af37341bc42a7b1e6d5c740e7551ee1f25202f22495eb60a78a195f8e7b732081b81ba20a5a458c26c24ea952881603c7645a63944079907b5373b1ca4275dc49c2ae5033af3737cc1de73a9590f7461cd79b7310f4d0428c327ba1e6aeaf39157089d5bd5828f5e6e6fbaaedcbcb0293ab0a344726aebcdceb7bbdf68e493d43bcdcece937deddd40a6d5,
0xb341ae94c18a3e1c75e6e793dbe8d141c3f9d797cc1de7590621c767ee76a50ef3730abaefbaaeddbf9bf372f99b4ac830e310f48e497a08678ae650d8a54acbac9ac8217400ab0accf4122913a43cf8d948e1136669488014b14a89882bb52f373dcc303eeabb7abab34fcd26dca240e223964cd707b67d836e75e6e75d4fbaaede1745088e88a2f067979558605a71b3b3271da9f4d043ae849c1e6693ba3fcd26e2393d9b17e75e6e75d5b714a2868f5e6e771124aa9ed9e0f6b8b06a4ebcdcc977bcacadbb3eaeac9aba914053f9d79b983d2f577dd576f64c5e45dc8a069c0d8c6e51f9f70a463605126b74d40668205eb73a8779b9d753eeaa2985eac12299f66ab625dc97404dced4a1de6e6330fbaaedd4757557c0f4bd5fcbccd84dd0bc8bb8bc1d41bd8d381b1815d90055ec2d2ea4df0848840eacdf941081,
0xabd5e32bf37548f95dfaf459ec1e765abea1de6e60ba06a2df755dbd715774b9fc7bdc7aba597717911366f0285c4974b356afaf3736ce9487dd576f8115c1602f269c7e4f5eac8ec9d49d41c7af373658b30b53633efded382b91fc67dfaf37393c3db3df75596ab3e6163be15005ea124a94a156f779ed9e0f5d5bfdf0e568497febcd67595f2690ace53545974630ba3e0575e6e6fbaa98833eb8ac9bb73e90bfee8f165df0bfe841dbd79b9cf23eeabb7b3c303843de056cbdb19829ee7f357d575abda917817717954056f48e5a452d58c0ae63a5b2c807a8980b514bacfb52f2f983bce752b21d7310a08a4adcdde2a89489394bee75e6e632cfbdbb56522ae11219fab799ccb6e771ab576aca93575e6e7b938beeabb7fcdac595142ae9ff1d40a7cfa3eae3a1c72ee2f2b7ca98b18ca834d12360066cbb738607bc,
0xd57dedca67fa02b2ebcdcdf755db9891795a5f92ac9abb3693a87b3ded4bcdccb3b2b7ffc26ad408fbaaedd0b8fe1f2698909ca67d035b4356a69a72453d7efd8483f67ed4bcdce77078e33aefb9be5a83f758750299e73ab3a955853e890d5d79b9cef55462440cdc4717744503f5e6e73bb525559e31c9611c45246288ecdc4517733f5e6e6cf7dd576e8a42cdebd4d22253922458c5a59faf373a7e238534b567b04b5e7dd576f115239e12ee2f229d391fe552442453aa03b5f33f6a5e6e70c0c17bc7dd56cbacaeadabbe67526d0c419f5c5dba363d83c02ab8ca35ca2e4729716616a69c8fd877ac7ae7b2bd5bf45890b565c9ee2cc879077060b57d79b98aa3876ed544a9727b81e41dc21c6ff5e6e641c375378ae0d5d79b9cf84a93ef6ed5adeef948448a7c1faf373a067da3a0b20ae47f193ded4dcd837fcfa37e01,
0x135091c144b7970c2904c7686c085dddd2d1576a5e6e707799fda32fd5cc8091d437c735f52405ee3475e5e62f4d782168956ac0ed80796d200aba8779b9a362d19bd3913d0fbdbf2d2d6552cfe0df0ff29ebcdcdf7b748a44ee7cf7af37315215a160aa9e722d07fabed4a1de6e76775df755dbb7d45e5823ac6aecf9f4a9a3d82dc6ef94cb531030e15da6fe28a24d91c86c8ff3140c33d86f967d799dcd27f99bb2b546825f0a733baa16a909df14f5e6770fcfa55d59e5d8feb5a5dc266c633d7c1091c5eccdebcdcdf755db9851831a7372ed6dd5d744a69a91eb3d71663b277f50ef37318fef174fbaab5224545c744d24140a71ebcbe67520ef39b49c030a6fc17af3737dedd1d1121c357126d2ecdfebcdced1a818f6dfbeeaa60c6159b46029a96a7ac3debcdcecafb9c497c2987ed53b43496adfebcdceef936,
0x35e60ef32adac1eda35606258129cd40bd70e21c48480bea29ced8abb528779b9c146603ee098d810b90c36a53da943bcdcca6d183bccf6d9556055
]

private def stream7 : List Nat :=
  (List.flatten [stream7_0, stream7_1]).map (decodeChunk 11 256)

private def exportData7 : List (Nat × Nat × Nat) := [
(306,0x4018400041082402,0x101),
(52,0x10000022006a484810005,0x383f),
(213,0xc00000000000c6000000060,0x3),
(132,0x200000000020000000000000081000041c0404000000101,0xe0f),
(47,0x1000000000010001,0x6),
(92,0x100000000000000000a38000000030909,0x111),
(201,0x6aa0401000008900,0x2c8),
(57,0x201800000000010c,0x30),
(282,0xc400100400000501,0xa5),
(289,0x1201a201000090003,0x43f),
(256,0x2442020404020000,0x0),
(307,0x80808088,0x1e),
(184,0x15c0100004811101,0x9),
(185,0x1208000006800000,0x28),
(321,0x5400000000001488,0x3e),
(332,0x8000000000000000000000000000000000008210000082010000,0x41),
(206,0x200c690440080900000,0x1f),
(46,0x14908480001010009,0x43f),
(181,0x200000000000000000040000000004200000000000000000010001000a4816a70b0000,0x1e1c8d),
(218,0x20000000000000000000160d0404000000000,0x103),
(249,0x400000000000000030452102011a481400000,0x10307),
(265,0x100400004401,0x7),
(183,0x400000000040000000000010000c01a505000520009,0x1a10b),
(204,0x80809380000000000000000,0x0),
(239,0x100008040105210420000,0x184),
(114,0x9108120000007108,0x470),
(182,0x8a1080110000000000000000,0x1),
(73,0x2030c01,0xd),
(186,0x4000000000000000000000000000000000000000000000000000000000004000468006010000,0x101),
(195,0xc90000024020000,0x58),
(199,0x40000000000000000000241000200401110c,0x690),
(130,0x4050100000000000,0xd),
(20,0x21023000000,0x5),
(28,0x140800001488,0x6e),
(61,0xc02000026020000,0x40),
(31,0x4090521007831101,0x8849),
(86,0x4400001000001104,0x30),
(106,0x4002002000000000,0x6),
(55,0x4400100000000000,0x6),
(10,0x8000000,0x0),
(11,0x8010000000000010000,0x7),
(15,0x8800000000000800000,0x7),
(16,0x28000000000020000000,0x7),
(17,0x88000000000000000800000,0x7),
(18,0x180000000000000010000000,0x7),
(19,0x280000000000000020000000,0x7),
(21,0xa000000001,0x0),
(22,0x2400008024,0x0),
(27,0x20400008204,0x0),
(32,0x100400009004,0x0),
(33,0x21000008210,0x0),
(34,0x81000008810,0x0),
(35,0x82000008820,0x0),
(44,0x8000000000008001,0x0),
(154,0x2480240000,0x0),
(164,0x20482040000,0x0),
(187,0x100490040000,0x0),
(188,0x21082100000,0x0),
(200,0x50005000000000,0x0),
(202,0x4010401000000000,0x0),
(203,0x8010001000000000,0x0),
(205,0xa000a000000000,0x0),
(207,0x2020202000000000,0x0),
(208,0x8020002000000000,0x0),
(209,0xc000c000000000,0x0),
(210,0x1040104000000000,0x0),
(211,0x4080408000000000,0x0),
(212,0x3000300000000000,0x0),
(214,0x9000100000000000,0x0),
(216,0x6000600000000000,0x0),
(217,0x8024002400000000,0x0),
(222,0x8204020400000000,0x0),
(223,0x9000100000000000,0x0),
(226,0x8010001000000000,0x0),
(227,0x8020002000000000,0x0),
(228,0x5100000000005000000000,0x0),
(230,0x801100000000001000000000,0x0),
(232,0xa10000000000a000000000,0x0),
(233,0x202100000000202000000000,0x0),
(234,0xc10000000000c000000000,0x0),
(235,0x104100000000104000000000,0x0),
(236,0x600100000000600000000000,0x0),
(237,0x510050000000000000,0x0),
(238,0x80118010000000000000,0x0),
(240,0xa100a0000000000000,0x0),
(243,0x80218020000000000000,0x0),
(245,0xc100c0000000000000,0x0),
(247,0x10411040000000000000,0x0),
(250,0x40814080000000000000,0x0),
(251,0x480048004,0x0),
(253,0x20082008200,0x0),
(254,0x100090009000,0x0),
(258,0x8004000400008004,0x0),
(261,0x8200020000008200,0x0),
(263,0x8800080000008800,0x0),
(272,0x8004000480040000,0x0),
(273,0x8200020082000000,0x0),
(274,0x8000000080008000,0x0),
(275,0x30000000000000000008000000000000,0x2),
(276,0x300000000000000000000001000000000,0x2),
(277,0x600000000000000000010000000000000,0x2),
(279,0xc000000000000000000020000000000000,0x2),
(281,0xc0000000000000000000000004000000000,0x2),
(283,0x180000000000000000000040000000000000,0x2),
(284,0x3000000000000000000000080000000000000,0x2),
(285,0x180000000000000000000000000008000000000000,0x2),
(286,0x300000000000000000000000000000000800000000,0x2),
(291,0x3000000000000000000000000000010000000000000,0x2),
(292,0x6000000000000000000000000000000001000000000,0x2),
(293,0xc0000000000000000000000000000000002000000000,0x2),
(294,0xc00000000000000000000000000000040000000000000,0x2),
(295,0x30000000000000000000000000000000000008000000000,0x2),
(296,0xc000000000000000000000000000000000002000000000000,0x2),
(297,0xc0000000000000000000000000000000000000000000040000,0x2),
(298,0x180000000000000000000000000000000000004000000000000,0x2),
(299,0x1800000000000000000000000000000000000000000000080000,0x2),
(301,0x3000000000000000000000000000000000000008000000000000,0x2),
(302,0x60000000000000000000000000000000000000010000000000000,0x2),
(305,0xc00000000000000000000000000000000000000020000000000000,0x2),
(310,0xc000000000000000000000000000000000000000000000000400000,0x2),
(312,0x18000000000000000000000000000000000000000040000000000000,0x2),
(313,0x180000000000000000000000000000000000000000000000000800000,0x2),
(314,0x300000000000000000000000000000000000000000080000000000000,0x2),
(316,0xc0000000000000000000000000000000000000000000000000000020000,0x2),
(317,0x18000000000000000000000000000000000000000000000008000000000000,0x2),
(318,0x30000000000000000000000000000000000000000000000000000000080000,0x2),
(319,0xc000000000000000000000000000000000000000000000000000000000200000,0x2),
(320,0xc0000000000000000000000000000000000000000000000000040000000000000,0x2),
(323,0x1800000000000000000000000000000000000000000000000000080000000000000,0x2),
(326,0x3000000000000000000000000000000000000000000000000000000000000800000,0x2),
(327,0x600000000000000000000000000000000000000000000000000000000000000020000,0x2),
(328,0x18000000000000000000000000000000000000000000000000000000000000400000000,0x2),
(329,0x180000000000000000000000000000000000000000000000000000000000000000080000,0x2),
(330,0x3000000000000000000000000000000000000000000000000000000000000000000100000,0x2),
(331,0x6000000000000000000000000000000000000000000000000000000000000001000000000,0x2),
(333,0x60000000000000000000000000000000000000000000000000000000000000000000200000,0x2),
(335,0xc0000000000000000000000000000000000000000000000000000000000000002000000000,0x2),
(336,0x1800000000000000000000000000000000000000000000000000000000000000004000000000,0x2),
(337,0x18000000000000000000000000000000000000000000000000000000000000000000000800000,0x2),
(338,0x30000000000000000000000000000000000000000000000000000000000000000008000000000,0x2),
(339,0x180000000000000000000000000000000000000000000000000000000000000000000000000040000,0x2),
(340,0x1800000000000000000000000000000000000000000000000000000000000000000000000800000000,0x2),
(341,0x3000000000000000000000000000000000000000000000000000000000000000000000000000080000,0x2),
(342,0x60000000000000000000000000000000000000000000000000000000000000000000000000000100000,0x2),
(343,0x600000000000000000000000000000000000000000000000000000000000000000000000002000000000,0x2),
(344,0xc00000000000000000000000000000000000000000000000000000000000000000000000000000200000,0x2),
(345,0xc000000000000000000000000000000000000000000000000000000000000000000000000004000000000,0x2),
(346,0x180000000000000000000000000000000000000000000000000000000000000000000000000008000000000,0x2),
(348,0x300000000000000000000000000000000000000000000000000000000000000000000000000000000800000,0x2),
(48,0x23100000000001c0,0x68),
(350,0x6020101,0x3),
(352,0x500006020421,0xc1),
(353,0x50001000000004e1,0xe1),
(197,0x4400000000009004,0x18),
(13,0x2a00094000000000,0x28),
(268,0x101004a0,0x18),
(56,0x301011040000,0x28),
(38,0x200082040950,0x80),
(0,0x10000,0x0),
(3,0x1010200001ed,0x281),
(14,0x10000000000000100060d,0x79),
(1,0x805,0x5),
(8,0x284000001a4,0x0),
(37,0x2010101024000dac,0x420),
(51,0x30101000a400087d,0x1a01),
(54,0x20101200000019c0,0xa0),
(12,0x1030000040100000,0x18),
(4,0x80101010200009e4,0x542),
(49,0x100000000000000000e4282080a1084421,0x183bf),
(59,0x428000008040c2c00000000,0x60),
(2,0x85490000ed5e5c3a11084631,0x209a783ff),
(58,0x40000000004000000000001000080105c1e11180c18,0x1ac3f6),
(60,0x5800000040800000,0xc),
(66,0x10000000000000000000000000000000000000e400000024000000,0x50),
(65,0x6000120024200940,0xc0),
(64,0x100000000000000000000000000000000000006000100024000000,0x30),
(68,0xa010101024000021,0x43),
(63,0xa0101010200019ec,0x2104),
(7,0x141004a00000,0x28),
(42,0x3010000024200000,0x18),
(69,0x301024200000,0x18),
(5,0x7000060004000900,0xe0),
(30,0x200000000000000000000000000000000000000000000000000000000000000900400001080000d,0x9),
(41,0x923010002420058d,0x2861),
(72,0x210100080300580,0x14),
(6,0x4000dcd,0x41),
(9,0xa000000001800940,0x60),
(23,0x8600000004800000,0x10),
(24,0x40000000000000000000000000000000000000000000000000000000000000000000008400221024801cc8,0x692c),
(26,0x400000000000000000000000000000000000000000000000008080120044801084,0x702),
(25,0x4000000000000000000040000000000000000000000000000000000000000000000000b000321025800ded,0x3910a1)
]
private def exports7 : List (Nat × (Nat × Nat)) :=
  exportData7.map fun (i, bits, signs) => (i, decodeClause 346 bits signs)

private def stream8_0 : List Nat := [
0x36c51f9ecb936589a24b2f4becbb5951545b706b7b001b642d068bfcbf8765b628fcffba597a5f03f167658f6b2a2ae397431f5458f21a8d1216bf7d47e7419aff73b3b2a70a686bd57a5dbd23aa479da99b84ff7d47e741b1d07e990edd78c73f34ac5549e4353fe54cd7ea3f383f16965e778f6b2e0cba0dba898e4356d51e0ecb51e9a906ad14d94d0ebd4e0f45499155fbc3536323c4c312bc34767efa8fcf18cde91d483c7d37179dbe537b4555ff692521813a306bdaf1ef3f71ba2043b2fdf62afb95f5386a3f3a7152623c179d92be718e10b3c3255ff348a3e786d47e72bb452cbdac909a9ab51f4fb778d33297365d14cda8fcef195a3ba62a6aa66a6c4be75e35d345373634c316917c4ef4934486a7fd7b85a91e348259104ad336aafcf9a45376d331571f4cda8fcec74b694c8965e778f55c94aa4346ba6834ca6c,
0xc767a862c32623832def0c6d98e1886566c9a8fce965e7661461043786da0a3f3d972ed7978998e2602ff33d7f13108596f13db1a0a3f39b6c54b2fe0c4f466b0d152644332e45693a6894b09ed8a3f3bb53152cbcd88472c34b06f86936023ccb915a4e9a252c27b634147e76feffdcb152cbcd82638bfa8f8799713f49d3b5688e4a035fa8fce6c9652f6bd1188698ecf50c5863b223c7065be0d0d936828fcf6507e2cbf1e7646383aaff68d7f0bb88596f6bf6c51f9e2afb9b6c52f0d4d83839beff9983b2d47e73643b07e2f1e764638981b586a99ea49b26d8a3f3c55f736e6518a5e1af0737dfee246ac765a8fce88c965e770d4435158a18b0cde8e0d2bc639157dc35364db147e79a262a5979dfee6c91514bee1accb7d5c3c19851955ffb558099857efdf51f9dc029992cbcecbf752e6cba3f7,
0xb6d348540d0c2db1cc10a111f9322dea3d2c53c4991ae9ca963691a9d89b55e5dca829e36c32653253482db4314252c1a69636c51f9e9192c9b67d7733a9a4562560a76db147e711c1be2a98b3494e4a3c6b51ca462a026d4599f518874a74d47e74be4b2f3b23821a50c586d5e730cae0c88cc77cc36cbb30aa72d478aa99e91e35c565234e44556e5dafa66a66d47e721a5c9f5366f3d334df612a02a4f4c3ccfa99b51f9f2e0f7382a24bf4b6b19f3a443e99b51f9cbced0a08e086943161b5723c32b8336908e6571e8cd086d155b634147e77a2629dd327e6e905de6486ad04d9ae2b52555b0cfa363d30d0f99100c72585a47e3169dd120d74d0094c9424406d051f1e2394b89b5f23c1f7ce35b3422421b71de8b51f9e990ecbb2198e13695fcf447297e7e9189b13db1a0a3f3afa2c05974f932f5f257e2dc6003641344621a,
0x3f716dc012d121e8a9b0a32631a2bd237b6b19f3a443c5bd47e752e6d2cbcba1e8b5c59e88a329929a9d20a335f726ca4beae2db634147e77a2fcd2e991a19d20bbcc9ad5a09ba684a99f3632b62b54c745e294df8be23cad25184c5ab9466a3edde28504719b95a686db1a0a3f3afa2c05974f936862f5f257e88071642821a38a479bd5d0da6523c9122ab1545c448dcbb8b1d938b6d051f9dffcac87654b2f9944ba31a38ed4bba3024ea2ca2036c51f9da1acac54b2fcac87394974634b7aa510b376a90a89460a8c59471cd96b4464033436a3f3b4338b594bd0a0868e291e6f574368f29ccaaa2e3436a3f3d972ed783e9a8c712cbdc5a8a8a8a8e1c5b6c6828fce6c965d3b1d314bd8f9722c428b9e6e4c8d61a1b51f9dac8db2fe0cd934d929b05b8807de3289bfa8b7b628fcf4cd4e8974b115537d84a9264a1e67cb71e9,
0xd5dc69260894cc7c0b63c00c562f227142d3febd92a5a38f4414ad51f1416a3f39a215f1dcee9531c8acdb1a0a3f3c5615325979daf22711417065905d85d0c7d5105b1e25a1361b719f41d565584ae3d1052b547c505a8fce7148d1212cbcee620a08d70b52b11444a60842d0b0e3cd8c69130d2b547c505a8fceffc461d95f1c52b271159b4147e7a5e589bd1179fc7a0e2b2478bcef577126ca48afa5f0b60c10941643042c87858a6ea307bcf8c8128e26f8bea328a4b46886da90a8e36c79d46135147136278274a91232b6c51f9e6912cbd469ef9462202618be0d7c7448458464e2c556d8d051f9f577162a5a551af3af4406a3f3a3b2597cad11c2246a3f3b593f125979741b26d051f9f2765d3a597fee9a4c7cb91622c23b2fe6afc5a70caa6215f3b033e519b628fcf656b23644b2f9822c831e5bd62885962161bf7d47e7,
0x2c6828fce8b0c52f3bc9e9cb6980171a96a7e8db4c031e67ae22622e12de42d101a8fce96608f96e82fc87a2c6d8a3f3949179de4f4e8b0434b0cbf9abc4011e4552de63cb14b105b459cef9496a3f3f17ea6de552cafa7213499f79bb04556d8a3f3d381d98f2c56d5622678b6b57101b63ce524f371b7e3e5481bda9c2641491d7948a991192978f247e292db1a0a3f3c3e6998a968c8ebc6b15db8f3df14d15f1a52056e0d996db565f8dedb39c4f54bf119351f9d2991929c12cbceca49f88ba1bd8c1a679bd0d7b523831c95a292db147e75164d263ada25a241aca4a991d7a642e25f060cd8cb6cb70525b4147e78829a44b2f7e27be2e830488071277d9e8c1814d698853dc740a322326a8b31e2aa20b72abb94d38f6a3f3abf129660894db628fcee009676518f446c813a8b26962d8f1554e08906b292a6475e28251a7465182f82d2,
0xa3edb147e75f4580c9e9d2cbd7c95fa8f81f976bcec9a08756ca700a2aa6a99893a7683b2d47e7b2a59790d6af470478b7cb151f4cc4debded43583431a67e8fb79ee2ed06f8b50a41997c088dc028fb6c71eabb1494d89da28e351f9f56efce52cedbd26612d36a4331a962d6d443cd24e7128b0da9a8fcfe9dac6f33e4b87b6b3a421f6c6828fcebe8b0193d3c653157c95fb160f6bda09b28d8ae26bd996d488da2dd0da9a8fcf25c2396189a4b37c7cb65255345d21b2b6c51f9eca965e434bf9ab91e2df158c00bfcf0c52595faf14db9c80d5349e6cfbb04656a3f3c401d96d1673bf159b634147e770062a5979d96435966d458b48d6146146a20360b24032b292db147e728229262979de5c1efc4d051018f8aa5f4c9e9d7c8758a9b745f066197fed4d88a0b6c51f9d2a12c52608f96e82fc9905205225248aad,
0xb147e75f4580c9e9d7c95f8ec8a0a97c7aaee2d23c7b998768282db147e76cab2b152cbc1f9768228258621821629fad6f85a6fc3609824f0bfd3ba660c636a505b628fcf65629790d2c36ae504479ab77e72b7ccc4862102f68586c0716cadb147e72824b3b8acca27827718c2c52c416d16c694a0b51f9cecaca5ed7d2eab90d38b48f51c1d969d903f2ed04da8d95157169948c021c77447b5c233747acecb51f9ca092cbced618863d6df8e90954da9a8fcf654b2f21a586d5c8f16f9622828ab8b4ca10e2331a7cb74697755a85207c03b2db147e71d52cecc7162b6ab10c12d871c049b0a0b69817c16d15f13e1f205b2826d43b2a6c716a5807e5daf7e2682a3e16f51f9e910bcef1eabbdf73e260a4d9afaf21aa38257dca58d47e7fce9912cbcbba42a3ed5bbf3947c79cad18311c1ae9135720b47ca42d47e78aa4b700304,
0x1a8b1ab77e732b93488771e6ca7993647951f4ae6a3f3a59831ad1224319ed95a5054c0d954b14c8b90590cbb47c282dc7aaefa80a0f3db7e3b42534c55306d8f3b65532625f898f9720b5d863e5d8f09b258a982961f2dd1015a85201d5f01c26fd4b1b4147e74b2f3b2d883807d67b21885ad5cd11109fe298351f9e9636ef13b7cb747acf64310b5ab9a211d3fc52c6a3f3edde2765b10700facf64310b5ab9a24e03fc52c6d8a3f3ead2e8fa58a960d65f0bb8d8cbb547c381a24b16a3f3a3b25979db8f11c4514b052c6a3c6c1ae58a58b5f2dd1013d93851f6d8a3f3a0cbe2569771b1976be347c381a14b16a3f3eddb50ef5721a8d8d47e73b26ca8d84b3b1dc6629d5bbf3995c31c90c6d447e359833ce024d8d95a8fb723c23832b6a6a3f3c55259823cdc70126c6cadb1e74a862eacd897b3603444f04ee3b2d,
0x1f033684c840e36bf79c1f976826bde6f96e871cd32d42901363e0405afdb147e7b2b5ebe0c54b2d86005c682c9fa9a4962eac8735fb4147e7b2d2d4ce178e5833312c4b7c9d10b24b2e17d5710c7a58b6c6828fcf319338c54b2fc4a574c151f7f9b04b16c0c6fa5a82cdb1a0a3f3a7c29d4b13152cbced3e94f327a74fc53e82c21821621af5ade0fcbb7e4c125734116c3a430052d38c75643a8f3604f0bfd3ba552051c636c66918b951d4e26c147a05c61c63499b53c0d2c6d8a3f3d957f35762a597ce64162dfab77e728406c521885891ce44a657a0b379e0b1e6f96e8719364d32d4290405f020b36c51f9ecb11a596c3002ff41611e62d328aecae9059b628fcf2b8fc4965e76c7cb905e24275165d863e5d8f09b2690d290f1f52c54b0f96e804facf74790c1a26aeff04752c5a8fce9676e8c5b10700cd31ee8f7f8344a58,
0x6564cbd643456456db1a0a3f3d872765d3c9d33f5762a5979af11610c329345ad92a8cb8d281994652d47e79989a22f76a8b6984428a4ee64e9cf269a2c8abb5c323b56a3e8f377fd94b726507576ae2bb56a3f3b7cec8ba2ba4d31f4bbea3960283cf6e2d160cd19b66e6f4870dc96a1176d051f9c98a669f9a6799a0ec4c9f8d70bdb92d68b0d47e799c2f3b43e57281348d7cbb66dc60bba4635c6c10d2232862c314d8ee0d15d15db41472622a049655e63bf353b1ae361119c6351f9e47b572f3ba7821a35b5fb634147e75f4580c9e9cbd7c95fa661af8eaa5f1edfb8b029edaa89f96f83822e8b022edb147e7b2cce314bf2b9401bd0a086a693377fda543161b572dc36070623c76ae2c8035fa504e30d7cae625ad26932ef7c505b628fcebe8b0193b2e9d8a965ebe4afcd7bdf10d4d26af39ead1211e4d31b12deed0b50a41eb,
0x47e79984a84b2fb4ecd5e4b0f9c5d18b4ccca7862b47c5c19f4c736729922e6d8d051f9e6892cbced15a9b10f4cc541318af63a2e58664a12bd70f3d90c19f6aeb70988b6cff06086006934eb5f2ece319b45cd47e7ebcbb34a4b456db147e75f4580c9d974ebdc96be4afc5388adb55ecc58c70c6a159c5886539b3308ace717fb7eca53291e4ffc56169171aa96f456db1a0a3f3d949898a5f37c594b7ee508263a2c9ce25d1ff4c9b039c6e6eff8049948ab296d8a3f3d0e4ea12c52f98485abfcd8115b6688a71da91599498f97976446cd94e6a3f3d95a2a6912e64a8794ca6f6522baa4ef5c99654a7086539a8fcf61c9d974f274cfd5d2cbe6488b0861a2d6d39465c6940cca3296d8a3f3ccc4774601dee54c8b594c14cb6828fceed45f37d85158bbb8393a2ba2b2568cad2622b6a3f3c9766f47ffa5978eaca5672b22ba,
0x1ce9dc699077780a4f26e4912429d89d596abcac0ac93d8fd02f877db6538338d1869ea3b4c4d82000d914e6ccf2603b450dcbdb1a0a39415966318b39c4f55ee0d78b688b9800470734b445da45d33045db03c0dcb282db147e7b8e0535acb7f7b82da4b87b003eb3743b413451f4384c692604163ff7169688bb51f9d7c16d15f1f20a092cbcec8b8a70d34c88b8bded4c5a15a9b2c2e2d171f990c4efab91d1a76c51f9df21170ed8f235077198a4c718f994a66a1592a0c5a8f2a68b863c354bc77e8b9a8ace91e97cc3db1cab194b51f3621dbcdf1731952a379d949b391712a2a31e454c6890e10ad4d8e912645587b45cda3c8f5edff2ac2a63d9536d051f9d2a26612cbed32ec5d197efc9d92a354a8b88b9b63ced7b169b1d2332e2cad067c6b8ad4ad8d9dbcf4c93350ac479a235fa8fcf4384eae965e770b4430689eb856748652d,
0x507979d95923610d3fb2af2a22e12b02a32e22b22a418c4f64f32bb2773762ba2794ec3f40be56f6d9f23f856fa51498435dbbc8a1a35181675bfbfe3527f6c51f9eca45cc54b99cd24163df26d30062c1f3a14b0ff4e399ed8d051f9fab7fc4ce535acaf705b4c535e87b002e334937e4164fd4cc470734b533d47e7b2b974fbf94cf325193099ed8a3f3d969698a965fc551e99a8e1593b44e62af28b26962d6f56051823821a5645445c25fc9ec5465c476054831830ef8cf32bb6ee9dcdd8ae89849e53b0fd02f95bdb67c8fe133d47e73fecb4384c4d13516d25ccd71a72a7e9a8a029708c6171267bf120026e6651489435dbbc8a1a35184cf51f9e6781bff376589a48e2da2f34d718c60d1a7e9712752cae110b10d0cf62e446b8710ef1c89bc3bc27e67b63ce3996db14eda6d8b259d474021941c44003f896c1ec3b41c4d1f219e3b419edb147,
0x3d82478ed146cdf92f93309b4fe93a00ba8fcefdd1514c381d98b3b16d4f6fb8fac33db628fcfd5119ce26ff464c53b1d7ff62c8a8a5f782851d095166f84db152783142773ec18b184b3aabbea52efbd8f3dd6fb634147e7b2ccd8a965f5bcd228d3f718e2c52a5165521720b6b426c516c5a8c10d2a22a31691664056f4c04c4a1ccf6c6825962bcdf2df8e335e853ded75d8cf161744b3b3a964d3a4830ca55a0ae8a5286814c0994389676c682cd1330c5994b8da4d7a23a3cd3df4f44d32c8cf3be59dbd68d3d73aebf3247490614c05682baa19a7b391a9d0f168ec33da8fcf655724eca321d52cbcb62b74aa5889a4586218f5bed51a784e291c6a59db1a0a3f3f56ff899cbdc594752da62a59af43dfb9719bf096a7e92abe247ba43849b27eb77d09984f08144eeadf5fcab72c9454294da9912ab7db147e7,
0x98900c2e1b4147e783ee5622ca965eb0c430d445dcd5498871170a3043c302ddc8f36c6830042e072c7183f42e1a8fce980965e76532dc2185885861c4db147e77b8b296e3152cbc7117187ca7e8c69711708860858a7eb5bd300cba729fbb8b0c58bc5ef390f325db5b136ad0cfbbe0f96d8d051f9ecac54b2f5c631a9fa5c45c221821621a29adf8b4c02ee32ed1fd6352a0fc9468bc5ed8a3f3e5623837d94d36297cd222310d28f14e86a18b0ca39044478e0ca2cb798728c0e26e2c1e54469ed8a3f3829a6965e764685994fd6464df8cb9d6990710678a9a618b4a569b4980066bfc688bf95521605dc4ce5ee22a871379e670ba7cad1694d23f72604eb510593613441e75d6fc458a3477d2326c26883cebb4c1339a41bd17160f7e268245834f7133945899ed8a3f3e4ecba762a597cceb72c8cf18e3b20cf6a0a7b,
0xd621f4ad67d47e751d9e2683e965e774642daf72b92972761a417162e04685994fd64640f65997734c8e9054d0ac68862c3351eb7df5297934a5e7167482a6668996dcef3ee4d3a6480c19a54a99d201f2780fda5dc593004773b9db147e7c9d974e2e023b934e0308f01f294d54c0097c712d650a8706de8067b8b86a3f3a59d98d18e11ee2c699a7a8fcedfe7df5297c7b1a37a1dc1243846e1eed37f96a3376e773b628fcf651702dc4b60023c31a31c23dc58d3170d47e780c5fe2f3b07afe10d11e6a3f3a59d98d18b10e158d3db147e76fc6352f8fb296e179a6e2cd54c00434b7c1a2ff2fe0b86a3f3cce2597e2d0f4d85991a4d214fd6f70464e90cba5e32d2e2603584257d717b634147e7c9d974f8b62a597b454c61af0defdc680638b143882e0b10478b0c53218c5ed051f9d428bcedb78b29ee711702d6,
0x4a46eea2e7007ca1e1ed16c02e429a2be7b0409b303f6c51f9f16f49318c54b2f3b07a1cb323424e34ab443da2f7dff98e1a05246ad529d7a929521e405b07ef39fe9f86df8a9b2f772f834ed8a3e4ecac507ffe639ab77f72a9533ca90e002dfefa9fa5820fdb147e751a5164b3b51878c2d254454616f6920c3295682b6dced883e0b22018001faf718bc5ea3ee74e0a0ba8fce965e4a846853f591937e32e75dced8d051f9f276562a582fff3977cd61469fb8c711d152a86535489cc84e81c5bd511459519460b30176c6828fce0fb2d9c8b98a965e23d135882c81e069b4c01c1ce824692c91d0980bfd02ed8d051f9f176562979ac4160df036003302da5bddf2ce07ef3d2b2261f8bdb1a0a3f3d9d8a5e76226b037c0cc32cfbcf671be691134ad0fb3ed8d051f9d8a5e766190374a,
0x7797e0df88679160c19a09df35c275385e29648e05199a75db147e75f4c9d958a5ebe46c46606192746129619ed47e799f5673894bc9cc97fe0ab50a41eb7c043ecdc05c64b15bed8a3f3d970dbf12cb62551800722394b40ba8fce0f4b2f05d391a1662e0d1f5af22b433b37f0cf51e4ad56ef37447007cd22532025b00afa8f07ef3a323dc3e20cf6d051de21932b7e224be85c36c51f9c159e0d2c54b2f3b676764fddd99bd3ff31c77d5292bb54b43787245486d8a2a16c176828fcf71d5e05ec30c952cbceca197915a19b08923d2600bb1f134bfbef3bdc226febc8ad0f8869db147e734af72b92763152cbcefff05d5bbe33dfba3a3b218e26d14e867b19ed67408e9bf183330fe84d00bafa95bea3f39a4ec67bff766d5fefb5b9a74b38f449ec176c6828fce0ac54b2f07e9db439f33820986,
0x73ce614f4414d22597ba93f13892101742de515ad17ae26ad47e7d5bd817fffc1c0ef5db1e76fcc319ef4a1dd21d758038857e19ed47e719e25a9cc4b3b3647e266630675235f1ca5a05067b620b2e4b5b63ceb00518afcccc33cea433da8fcecfd5cec8a896351f9fab39c4cd322c7ff93055a85207c0700a6a28c8ca05d47e75ee57222ed5d2d7f2b723c90c25825f5b8842d63d1c0ae8e9ffb8b6ac86a9c7d56fb628fcedf98611b7a25979da3a455f754f2a8a8cb2d22f86006a65fe258d47e787098a3bda98b2a7bd59cfff8fa5d57ac9ee12e2d2e44f4fcc479a8fcf5bc862597cd21197fe8e9ab77f2b264bba2a11e1efd64cc8e05721c7d56fb628fcf0ba784652cdf92fc4545ecbdad618b48be1620d6b14618479b417be81ce265c9da071bf79fae75232d47e74b2f3b21822a299176a3f3bdf40c6f4b2f,
0x1196deaddea3edde2df98633c4b52b4cf3647e285466645475219edb147e751a9d76ef13b3dfac8635790c9cc81c23232a8b65fff51823877f566b26e2f8a3e9d76828fcfb778b7e61cea772b5ffb76efd6f2193990a95528c4542e8306ca9adb28ae32f0284ecfcd3aea3f3ae52c9a1fd0a336c51f9d46a13434b2fa58854454516cbe55461120be0d75bed8a3f392c56e96760a518e594d37a14b45452580e195e34adaac04cc2bf02ea3f3eaf0277ffc3563c8a894a6b51f9dbf30dbd12ceca5a2a8c45810bce195e4acdab97a8fcfffa3a1deae3c8c7173b519ccc14b6cc44c52f6529a8fcf39c4b1d25979dfff8fa5d5771628a5a8520252a91210d11547a64cd6c7a2a4a6138507c028cd47e76fcc39544b28ad47e7053b9a4bd4678a29e6e37008f227022a2505d47bd49a9efbff77ca290f938ca28ad47,
0x16d15f13e1f20174e33d3ad6e4b4de94c9ffdeaefb96f37447cb806a70d44e1972566c8d68a295607ed8a3f3bc49aa360d65f060d6363e63c33e75eccb97a8fcfb778b7e3a47fe772b57abbf4c5977e2d4cba0c19f98d6ea5b530cbd751de2ebd1b08bc6bb197c5eba8fcfabc0e1bd81dfff0d58fa5f9f2a92c6c1121adde84e53896b6c51f9c8cb6ef15ee5724ec629db7a5327fea9bbe9b53a15b9efd6cf44dc4319763d1f6aeda88806badf51f9dd236ef16fc3b95aade432b70a89708a907ca96412d65df8b533b248c7775d6fa8fcef18d86ca35bf117c26926a12d6cc52a6bdaa7a8fcfab4b3bffe8831e7b232db147e7eace7124788c8c54bffcc118b31f4baaedd0f371b80509154951f18a18a9a3a91a6429c275db199b166313690f3a13a8cf5ea4645568e5da5067b51e360d6464f97006f6232d47e725a4b7e2306,
0x1b5c5d19243cb3b41e7eace712a307a5317e19de70f27e34ed8d051f9d6f5f4580d3b157c95fb17ffbbeaf35881c4da63ce823a02b8f655801e197fb17a8fcf449464f7d330965f34971d5e1cc921f2d429043df01c65bd9bc5ed8d051f9e0598a96764a993d3d9f16ceccf0692cffe639ab54a80c4aed5c90dc1521e58316ecfa8fceab964bceca0a06378cde20b3a8fcf05497abc343e5e4568a4a7007c42ced8a3f3d957b95c93b056965f8b23a81c5bd458b3ffead5351a7ee51831c2cc5fe600c5ea39669755eca45d4640f49e98a9fe070cdb895ed9ed0b3a8e504fdd4bd946662059de7eace5ee1de1a40b2f35a8520a5df0214a19b17b63cf8b98c62bf726d59e7416296201456ddc404564cf36c6e6b7b3ea3f38df033302fadf51f9ecb399038b7a6916626a02ea3f3d9cc70eecfa8fce0f5f0,
0x5eb1ac6ac984a344aa30cdc5f0f9b3ea3f3af7b53163bbd76c79c5315709601a22f72b95578f0e05e0a34a304b5a8fcf4baafcfbdf259dcc55106af024a87ce336e17c8d8329ad1b9bbdb147e744462a59db804060d97b95c92e0d521c22a5a88f0c006b5fe31031e2ecc5146135147136278274a2821b17cb6dee9379bb19c68c19817cd4e06bc6ef6c79d29baaafc4d293cfff5e897ca24a5d79179a19a638530a11e9a530019edb147e75f4580b2e9d6f62a5af92bf1a60718e59470ffd1d35647b84d88b00d836a9d89e062c9dc59db147e7a5d57b2bdf25ccc6ad0f9111c034abdcae53110e1152d490058858a2ced8a3f3f5672c54b2f98e43e4ea79b8e04a5f16a1389481f01393365bc69db1a0a3f3e2d8a965e766921835881c51a7be51663a387fea3059d5a3a46c1acbe1e6f997c9c8252ed308a79578bd47e770e563ebcb2f,
0x25bd47e72f04b7197c1b86d8dc75781810c33da37523141315cbaecd80b38758760f20c0b79ca7055a6e8f885e8b3b79e6e0f805e8a736c79d6e1c516da6b26c05b9cbdb147e77fe4992ee3abc0e194324912faca0a9191c9af1ef1ca85b05a97886e0810e50eb85e87608288d10425b96f51f9c67066a4a8a0b5af1ef05b06e08110288d346797bda80e03ea3f3e55f72f4546ef6c51f9e62496582344c062a59db0927c3e441b41730a0eec2c6c05e0598b9b8eaf0d518a19249389521573cc6148a8dd9f19084e44e89d47b217a3c43c615601c760f3007d19eca8a5778c219ed3384781dc94d2215067b6c51f9cb34650e4c53b5ef6a6a862506c9dd3ba7626053116779dcda230778363488d67dcb3bcf4baaef7ce698bdb147e707b152cbcee7e430b0cbf9675f057cd5d424758b2c8cf40e28b26931dbbffd1c1dfd592d23a46c4ee6b,
0x53db4147e74c44b2f15b76ea4dcc66064cd2d0f6ef6c51f9dbb62a5979dafe1ba818f5153802a50b6a90ddea3f395e1e965f4545e533d716ef6c51f9e5b98a591d124b3d59ce25ee1a40bc8957a210a1012305259db1e781c5d82be197817b2ee41b2ed14a16751f9de45701876ceccf06212ded8d051f9e62b68af8a13391c3152cef266b7d91d00fd557e26489780b2bbc4a488bb0c75da96cd7a3828e9bb29ea248525d566244fc7e00fa8fce8dc97f133a6ef51f9e5f30d2de660c59db147e796d8a9676bded4c50c48c3886b643bb282d83e83af2d62d54b7a8fcee6c963bb2819d1a47c65bdb1a0f3cc6070dc18abb0c7b8eaf038603929af4e44c65768dc8a8ab01f6c51f9f16596ec074944923b5da9de0d81ba00286600546a0228272d7f9522799bb25ba2e180c0abb9bcb38758760f2007d5ee5b,
0x5de67d2432d260c1cdc8ecb6071bd1b08cb6c51f9de33147646544181d5dc61e3ff43e7bce7e971be46c4b836eebe0312135cb5c4082d4b5935037da598d4a791b356379c41674e58ca72da8fcee305bbe96608609b63ce595da29e8d577280357404710f8503a5edb189de79472da52d4c84b4711a8fcf03bee953b31c8d76c51f9fff4444b2f3b1be0687c450619a55fa58658a2d458829ed47e76acc51dd106aca6bff878a5cb259dbd5576ef6c51f9f03abb8b566e87c6dcf785e77ffa220d173f01d2a5c4c416a0db455af18011d85897f8bb39e30a5925942cea3f3d9d2ceee7ef72e01f51f9ece965e76033fb2c4fdcb95117f007820816c9e9c8e0b2ddf55ee1a40bca1f67db147e798cd23152cedfb9369bb9d02494f40e0ade68b4242c6e0d09a0eea4e00d808dcddebd835917b517bce9a4574d4c3370,
0x5fe54830c87e9e6594a3c829bb1649968b90f21dc8760778627fc789b634147e7ebe6f2ed2cbcee918ca8c50d6b28b14b24b105dc5c80daf469579a490ef351f9d7ed53968d46bb56535ffa2243c0df03d2c05c011d9239cb709950d76d8a3f3afcd6036aa8b2ec15ce61f5905fc49062c058693009c199911911283052fd99561250e9fc3c27e2da27c30a2883de27d2db289107164ca96ea771359b270cfc0b50de0d71b91d34c048c28a2df0c6db5c03d01aedb147e785d3e628bf57ffa2252fa570036e9885ee5728ac3823b16a176c00bfc6150fcb28cb592980396db147e70aaff8ed55b46ece58b24a0b55591be51a2325da518ffd1c2803564b54051acf84764313bc50abb4ac2a18b2712d73ff0b4b5877d0f0d78b282c42d4b247789ccf94e42e833e5b65b82ced04e80e70688ef36c51f9e4b8bbf499f259da8e548ad982ad8ad06e4ad476da8fce9708d8967701,
0xc8fe3ffd1c357314a3441cbb4a3101a0026ca026128786147bc1de2cea6124c36079717c41db63a5809d9380315f7aed2a410e59b119f1b91db4443953530ec0ef10235e30e2c42d8bc44147fc311deda5f9f2324b846c36e80c5152375e78d1a1249f1ea227ff01e7d2e06bb46b83391e47b628fcfb555dbb0aafd2cc69d09821818c326fb090cdc86f379fe35da3bca00ffe99280b57efae92e813713840723db147e74808787bcc8df78a8a4839c29206881ac055d95c8e61355741bcf7c5aab3f7f5ae4a930e49a5700aed2a410e599f4c71db4443953536463b0d782c42d8bc47f831c8f6c51f9e97e7c6f81c2cbcc31629621429b786277db6794779bcf315ab3c6ffe97c79b743c39d3de1ba7c6e00bdcae50e0778789f1ed8d051f9d4912cbd488bf0b918f9821f298f181a8f32a3c6db1a0a3f3e942abf88c92a3009882d41bc63e6bc60054663c16216c,
0x63c32990a1d0f0994a202a9d35125da81ce74ee5000b528a5016f6bc42a074c8dcb74d7694f19c00e29af14b94e14c14d94d05436c51f9ce68ed8015197f9522799bb0fc0ef85405436c51f9f4b013682f3b54e2d45506005469e85fe5485529e63be6ec3c6de7b6c62779e50b56d8a3f39e31b73de1db86641c034abdcae5310d790e04082c42d42d86005a8c7cafcc00c78b04bfd3e42a8b093707d82ac2a9bce313bdee8548550fe85536c79eaab7b558add98226a65acf57314984a3559518a622f83667003c4d47e7ffd2e1090f895e6f927aacf6c51f9c8392f57314984710a351a8df59a5d4629c0be1c9135d47e7444ffd2f9f43e79b80406b291c8e48f0e120edb1a0a3f39adaa595f4580d3adebe4afc884f37cb8c6f3239981aed596751f9f6b612f3b30c1ded3969983bcd5fff91ed8d079cc11aa5944262bcdf2c34011bc6185e452025,
0x778a12ff1df1865360b56d079daa92c2d48e88e0e116ad47e781c6f6a964950d791be45a8024a2d5a8fce965f087dabc8f45a9f22d5b03caa3a0bf6d8a3f3b5616a2c1f2cb14bc950d6c347888dd064c64d342a8d12e614a30e14c0d2c041b26c5466125486149e636816a6ec54e6ba55017e9e83be55216ad47e74784b70a39237a8fce8ec965f4fb84ca8b3b6341e72c9e23558a884c34e379be683002a404a2a159c216ad1c10f130a030abdb764e08942a8c250f0a34bb4c28f78d58a31400421404730fa43f8313be5a8509f811b1da150db147e71506ac2d7d160327a75f257ec8e63a15575edbb1de80031e31aca8aa0a86d8f38a86d5575edab0b6efff31ad58aa28d2ed28c5005013e95b6313be5a85091b5d25d026e270808a869df2acb7372f8a37bcf0e53109dda54ec2c09bdc2ebd3202a9b63ced54c247262eafff20ea5f9f,
0x8fcee377d2d0f8a5b6c51f9ca58768bced4685fb26a30598c00bfcf0c6183b5a8fcf0e477a5a7771d3b0840a591c19f8ab8435296da5d574a220ed59086d8a3f38ed179da8d0bf28c1663002ff18452fff9c46ac76b51f9cef8724b3be3a7726a9d92b1b555cb0257876b6c51f9dbb98a62a59deafff44443ea5f4a5a86a8c01155fe3103bf6c51f9d751aa5e762a1319398a34bb5555bd462800c128085a876973817997417c4e31693041adf098018188c862778a12ff1df18b7845ab6c51f9daac093905e763b48adff8fe2386ac8fa3cae264a1ef933e2f82d25b8e89ae0eb6c6185ccc0cc103b5a8fce68877d13161fcdb147e781c0e37b548c92e09518a5e766b7c861a328c8e8316e3a34fb1e3e602b6c6153214300175ea1a8797e1716ae4628f991184862778a130a1df0ed6d8a3f3995ab0b2f17e16ac0bccbe0b48d6f84c0031
]

private def stream8_1 : List Nat := [
0x1628fce3b4965e77a732ceedd8a86ae629469769460bc0b31778d6c014044a0464bfcf84b548e062c3114225a5ae7fca9a8f8d65ac3b672a3088783b26bc5941621f816c5922e01dc9203fc1d8150d47acfff359191282d50df0a86d8d051f9d751aa5e0da213cdf24fcbc8a404a2a0c749c793881235154e712a1ffcc039f55c834ad4a5a720eeee41b4c83a8e5a993d392817f32cc036c79daa2a0c4539c49805294ebff96a2f429143c73eabd2fbbaf32934331b95a731dbacf153ec3cbe50a0c40bed26d410a50bf18d8a86d8d051f9d7d34e5ebe488931d9b5e62e45e8300db1e76ecbf0c018abd1a55e68ee35c1496a6d8f394b5556f6ab141b61a63a4e83207275eace7128c8c2487c868c58c28f37008a4a1262862a37498e14837b63ce2a052cd562cebd59ce251918698490f8c018b2831851e7149a5a1262862a37498e14837b038a2cbb197150150d,
0x73ef362c27aa125e462862a2d4866dd7777f6308332819076c51f9d7d34ebe46934ed8a3f3c0e3152d4597632ed71509c07cbcc02a404befb1c1dfa71ae1bcd59b82612ee2f6abaed2380aa7bfb628fce15358de3a130439630328d0fc28c2c51662c40de6d8a3f3edfff3ba5d57e7c6f8d666c192cc49e60081aff1840d769dfab1ae1da3bf6c79d128bc34abb8528bb43b5a8fbb9ac6f2628bca3580a480d76d8a3f3ffe35c888c5c7aafcf908405c034b0f06b48e71ca1639663672c6f819b01655f9600efdb147e76efdf5f4580d3af92bf1df331abf7f6c51f9c7692cbcef57314984a34bb46b518a002cca026005fe1f859481e545f96491c0c5a679ff80fbe5c1efea3f3bc3179d9860fc6d8a3f39dfff979dd2e37c6b8420c96624f30040d7f8c2076b6c51f9f6ff19d864b3127980206bfc61037da8e41c779aca78efd,
0x1b628fcf330965e77e9199831741ad820c31818553497d78f85a462150d6fc7992c79136138407dfdb1ffd8b8f25c36fc28a98a28c4da4d834ed051f9ca592cec8a15116197f35720a627bfd59ce250f9e64f50f4645bcd241db147e781c98c4b2f3b5165d863e5d4697685a9462800b328098017fbdfe3cee6e1918bf606e3441ab1f830a7869c89a68792a2264d1bf897e121696030f0970f78360d0836c2a1efed8a3f3fbe965e77ab2f0358fc2ca40c5f96491c0c58ca5c147c1e64bdfdb147e761e586ffd2cbced8806f81c0e87c610618598c48614f37cf87266b588a1027a9c82be2f058c3dc3dc33e85bc5f97fb1f31e4301951111e090a02c250f0c28f78c30d0836d41c2a02c82d1efb0e3132c71a77bfbcec3cd41050b62f132e0c6db3d2150de786c636d9fc7bfb628fce4162a5979dfbfd59ce24d33affe87c8c8a1a5d57,
0x17c7923f22242c7d5c3a732a70ed8d051f9daab0dabb14bcecd2989348b7a6d18221d360b3abf7f233062e835b043031862c52c43fd16912aee0b41865257469db147e763e7e228c4b2f63ccbfadfd2699d78ca8d2a0791ed8a3f3a8d7fe8b0965e7703c0d8f9f8972c78a2cc7cb9364e419419528c384ca98059809acb48be20f44134deb75e2ced8d051f9d1b6a9a4bceddfd5d57df9862ec5dc6081686065ef6aab9850b51de580bdcae559870a585da5d834ea3f3cde965e7661993359831dfb628fcec7c9f8fc403a5979db1e27d04ea2cd7cbba34b014a1941c7e2cf93815c128b56f3cc52ed2ec3f14bd3332462d1bffa36aba37b634147e76edaa696297a36efeafdf3562fa98251a51851697a6b448d998d3a8fcfffa59de3c94a29bf1720b2d826c27a83a37b62b7b14c10d3ab356f7d368551361f88a318e2a069,
0x36c6828fce696ab856418a5e76efeafe33581ae1da20e78c2247e2aace612c69d0e60c37359a76c51f9d469dff594eb29676eb91542a52c4ad28b65d1b1460d65f041da8fceefb54768efd653ac91542a15552c26169e56a9b32e6b46c1dad6fc7ccd3347d7b5b903800d74cf6546bb6c51f9c6f86f1aac53b3561daf594eb24550a94b0984901a795acb9ae9b11b3e3da0a3f3b55e30bcedf89c48890bb2aa3b5a8fcfb555ced1406fb6c51f9dbf1e6c54b2f3b68fae3c99b1c021621208a8d5a67b4f15cad3819506a5d8de6d8d051f9daab21ffb14bdc26b09b5031bd3606b86f26186e9a9934d24587e270ea3f3aded5aa9d98222c112647eba201bcd47e76fc79be66492cbceda3eb8f275e22422a32e9dc6bb6c6828fcf4baafcfe3daac52f3b26eb2448e1aa9763d84aa1ab3f13c638751f9de6e37004b,
0x64660c3b5b634147e7aca4d8a9676ff44dc85cff10735c0a1af0b56d8a3f3aca40f2a965e76b24590c00bfc635271e1168db147e746d8a965e764b5928c66636288053ef4b0029e2ff1831861ad1bdb147e74c24b3b35bfd0fc3002ff237b628fcfffa5979dc0c6f34fbe5b0c00bfc619933042c9675c7effbfa8fcf71c387cc92597b47d6f60ebc5bc934e334ed8d051f9d1b77d2d12cbcef5739a5c777ffdf0797617d3042ee3030b46d4c687e05ab266b30607ed8a3f38ed3152ced3693601f7aed78f3bcaf2171605641fb6341e707af827c3e46aec19986043493b47927e14625a28b27d0a852e7113b83f51f9e62a1c92ceef5daa774ef2bc9d85803b5a8e699ce25c23b533d3ade4b1398e1db147e71be9d48f1aa5e76514be9a75bc8a16a1481a2be44551d8d77c0a2a1dadc4eae8da2c4e62dee1,
0x4cc4ce25979dd0f59d4fbcb4c660453c3062e835bf33844354ad11559f6c51f9c6b9643ff4b2f3b1be078196c0b502cc125517d327a74fa5f21f832c1b92c27f18616533b4574ad10f56a56e9ee89c792189e71e60c60b56d8a3f3a36b20965e768b12a8be993d3af90fc0dc87a145ab25af07a2cda85ab6c51f9d3f1f892d3e827516c8dd191bdb8eae64bffdae06692ced8a3f3ccc6f06fa6298a77efffe8a0efaa50cf87548609366a70716c9a3d733de7e7e9764e4b41982e663dfd47d5e1ffe5354be9d2d0c1267b634147e75865fcd5c1e989eff56738999cc97febe993d39657ca66072611f807ed8d051f9f02ed165496f5c563002ff0fc7d4a48c78b3b628fcf318c54b3b2ca6d6addf9d0f7d2d05a11b16af8c7687e1628c3295882ba7fa25f7f6c51f9d0ef0da758a8ac588f8f7d62d4eb8b56a3e4d066b,
0x879432f2345b3295b4abcd40940d1f8921a4db332249a8ff510bbd5963d32b72631e7495f25c0920926d8aa12f63166b141142141a3fde718cb50a55b62483003187bc249b6341e718c7087887511b9d45a8663353928fea79163f43ee3f61241d01ec1663f23b4dbc4936823d43fc7413aea3a042060d90b568da0db0d8204237a8fceabd2fcffbfd523c9d40728a3b44c7b0dd48934eb50a403322a77e7c06b9b62136a99ed8a3f3ccd8a965e773489b4599d016a1ae77c6f12d387b38ed2282e51b20e94c2bc611216041fc285465c9352b5c7a2ecfaccc8da468dea3f39366a6970778c00fac76b6c79d6516491b20e7521bcdb147e7c8d7c11b62a5979b11742f92fa237b63cfe943b14d896015fb23d47e7cae0703a36965e776720e78c224c8ccc3266b306b3ea3f3cefc71daa2d2cbc7e126a53e10d723db147e763a,
0x47e7c7bb11da2838751f9d6192cbdc3ffbbe39d3ccdbf99d8de11d12d1aedb145439d468148ef1086f0900e004a391cea3f3d2fcfc0c6fc787cbcec96b2f2e34dfcea039c99961861de0cd2d28e016e1d47e73643041544b09d458a31d1873a8fcf3f4b2f3b816254228c9e9d61882abed5bb5ed1c0c72579bf97b95cab29315c384070bf0fc1860ef48510df26e441d47e798a4b3b8d4828e133a1c65e31c4747247626b92bac1076b2937ec47499ed8a3f3a8d40e37c0d57a5cbceccb1e20ef162867018b10c1792cc97a51851620ee075787ffaaf4bf3e0f9ffaf1edfdfb83f51f9ca592cec9508a327a7257622c21498f7a7af36e07ed8d051f9d7c16d15f13e14e9f218a76419fb841f67eace713ffa0f4ccd791617d327a753c5f225821e5404c429b5e790890870492660c2391f8b3ed079f0386f6092c59,
0x41db1a0a3f3cfd2cee0589508a327a75865fc208e7ff47099b84491e5310165e16f6006baff0bf0fc02ebd63f623a35c4935f2e00d8133d438e1db147e71beb781d94bd6f30c58a5888ac05158e751f9f0371d5e192cc9259dad42903f66d6f815da1f18f404b0923ba241d4707a2673895a8520ffd0e157a5f9fc9e9c72510417983f51f9f9f9fc6d347d61f6042f3bc7b7f03c97f7c4fbe45444ce65556bd150e751f9dde20592cec8a094b09d885263d0cdd7be01bb08483b634147e707b152c823955f6addaf637dffbbee16766fedbcb01d492d0490efaaa6d35a17d4e826926a03f5e6df8e01a992b5c9c36fd47e76020fa5a23d4c42312597d55ae8fda538cc10926a3f3af72b9565264cc4dc970e0ff04e013a8b405d19c3b628fcf314c54b2f3b4da9d01cb86b2dfccec4486cd1e8e01454f1839d,
0x11f9ea74b2fd3b6821d1a06fe5b804cf54fb628fcf538aa3152cbcec6edb1158968b8c599fa30c5c47565c2f0e4a5654fa8fce2d19517e4b3b5fc6b9123c13c8784b3b634147e7f4ed63e4c54b36235e9ca7f4154da9ea7d47e7aca4d31981266965e4dc4cc900985a7a3e09d45a9b0d64a92b4e8deb85428c7082e8124d47e71be07039052cbcec4917f08a0550890b393359827bf53b867732e70ea3f3d6e965e76da1c76d830c22a6bbf14cc333797d16b27003380d526bc259d47e7aca4fd65e769844542e06b32c154d47e71244b2ffdf266b304f7ea770b681970926a3f3a597c18326a35a2697bfa8fcef3dbf533b22a6bd4fb63cf5bb6c3684560fc3002ff7efb628fcf5949a4825979dbf626124c1ae02618ff4bfcc00249a8fce41b8e197facb30f7b06d898020ea3f3a59d92a11464f4e41,
0x8e193d39863ab6e48f85f51f9ec3444ea85ead0f010bea3f3c2cd325979d985664c31c3a8e37c0e3970e4cd6609efbcdf2e35b7ea70b34c5728e25c73b628fcee1fdeb74b2f3b5fc6d06d8c932c30c22a2242288ac3708530ca5af0765be49b0d5ad122bdff0f96f2c934a9d45aa84f454e2a8574edc2956d9ea1e90c60c50e40e9236f285985c7d8ff1c3b413ac9aa15c2ced8f3bcd2b4315e715a9e495b95c055355486353ed8a3f3a8d56526967624953ffed04ef84ea2c4dca3147c5a4e8d07859a6826124d47e79f8ad2cbcee03895272326ab9be5261953ea38df031cb87266b304f7c9ba8f849351f9eb74b2f3b30c857cbfe3fd38751f9e7e967702c4a845193d38e561873a8fcf71d5a5979dc2cd37ff441b5c0cc30c2b264a9eb68baf10751c1482e1ffddf124a9f266b468f7fcb70099e05d,
0x62a5ac90297625d124bbccc5d105100d58f6ea5b9dc0dc7566fc41db147e779be5c6012f2de2e05e45e880af3728278bf5149606ca7627702ed8d051f9f9fa5d579899b4c52599125c1270371c35949c05e459280b8cb90db97a3eabcc6e80fdb1a0a3f3a5979dd0f59c1e0a9ac89c4f56730f9a6ffd0e327a7a5610e6cb916f2de7194b1644ffd6d160020ed70375e36cb3ea3f3905d792e68372bfce95fc48a78ae8e0523883a8fce967663c6286da6a2696e76828fcf99cad6fb2e9cdb24c3ebd79882453a483b628fcf348c54b2f3b4da4d805208923a90e617ffe7eeffefb7d6f93d38ddc2618db0fe9b98acf2d7783a4502ea3f39277be965e6be38deb7d47e77cede770a8a1b7ed8d051f9ec3445e943b152cbcd795a21fa77cd241932eedb0fe915891507fdf51f9e174b2f3b254,
0xaa6d8d051f9e622a81f85d2cedf74a98741c1883ecba27763e5c82cc618f21aa3924489d92d0b80db96b97b878516cbc5141e358d314609409ea8f51c5aa7bc8889e05ac1b820872a8a092a6bc1dc1d8188f70b61fe07f51f9d168cd8ed43b530e46c7d8aa6a3f382be6174b2f3b1de233f7d2a5794c2be35bea3f39799419664ff7d47e72f3b3223084ac2fb63ceb280ab240bbcf4baafcff96e68a146c124db1e7988e7cb124dbde186695da99419125c2c010e2895fa231ced8a3f3aca4c52d64a6089248159752dbc16ef9742fa2f9306349248bbdbf6c51f9dd492d12ca24334c4ac580d5abf447b7ed8a3f3bcdc64d8965f0d49690142c218efa732a59405592124da5f9f45af2f6c51f9e62b2d3f33a858a760fdcc0e3c335d5286695daaa419419164f4eb34ff9162cc3e52a21632a30e76c6828fceb2931,
0x2370c4a708214b14a8eba9008287bab57c6124db147e71bf6bf4cc57c18a960a9e13ac9e86c09f8b905a7d0e486654b29955922e004a5d6df3f05db147e74b485d2cbcee7eb29955922c62e083824dc92e8bb1ced8a3f38e66296ff90c15e18cab6ab00afd181ba82ea3f382af86de973f4ba05db147e798c2e9676b2995055929822c824c1c1742e4169685c13f83a5d1b917639db147e798c393152cec722495b87e177fe23077fddf74a9854780fc7c7266b7dc4917c5c70f94d6a221bc0758618a703fb628fceb293162a59dac94c11641243effc460eeab85955a7dd2a8dc7812056495d4b0e6283fb628fcf315549f99e3c18a96aac9750390f05c1f16bc1e640ae22f0d68b79482221ef095489bc9bc06e07d110149924875878a9027895653913a95296237a2a8a1240ac955d4b0e628b3a8fce57c8d89d9934ee342,
0x23f3aafcff973198a4b3369fdc70c920f5e456898098215be238003f6c51f9d7c16d15f13e1f203ec50512455ca5dff1dd56ab5fddf74ad763f19335bee248dc30371c38f29906504e288a4e48884e89d47b218aea3ac30c5381fdb147e7594cacc52ced64b6f9822c824d6b9746c154c9bed3c2240be157b5d5c0856bb628fce95aee3c0ed513575465489e66ecad4902b24aea50a8c18f2ad76c79d4691b98aaa4fd8b328aad0389f85c0a2c9f50751835c81ed5905221566055aea872e480d69592aba961ccc65f6c51f9de6f97197804b78b817917a012bcdb7ed8f3cc581217606cac0d820491e6f971804b78b817917a012bcc249b634147e798af82be2c807d2ced468bb0b20930705d0c7cb905b1e17025a41e7ea133804b792ea0720f97913894817a148939145a4417994993a14621e222096640dca78a750be1ef1ca956f65ab1b81d8,
0x8fcf310f83ceeb77fd9d91bac8b340618c1862ca655648c78b2ef41fd47c99ac94859b57dd53d68ded8a3f3cc6174b3b594cac0d64816b72ccc11260ea0b9b42b7db147e779be5c65e5bc5c0bd10104af32f239e4624263a91677d22495bea3f3a5979d96416338c1751f9c1e770bb3b3febdcae5598707623121f87d83f6c51f9d650ed648141ececffaf72b95661c1d88c48c61f60fd47e7ad6620f4b3b98224d6e5914c1741d36803f4b33fa424b448c77cb3ac047381636e9a480e60c2f597522cef3fd557070eb90747f24cadf6c51f9de6f9719796f1701b72f440557f58c43745e45e6ad74159d9d5087eb9fe1b7e3ae6f40ba8fce0f9882a59dcc11641244905305d074da00ba2493f4b405bbe918249b628fce58902cc52fcc9765c10737235a5c8926bcdc66dc9685df5f3f2c405d,
0x3041fb628fceb29314b3b5929822c824c1d2b43c05d661d9d48e7b634147e70fcc52ee7ef07c0b1cf6f7fc776765ee57249d66122b7fde1c16532b20cb2459dabbd17623c1243fb634147e798b0242e96c0cc11b7bb8176424124cd9d4957b5acc833b61b76dfb5a9672bb7ed8d051f9e4ba62737544b85d651648b80160fb7bb817625d424127325d99b1b93a941e1cf5e701dbcdc8dbb6bdbf51f9fea5df5e94097a7466dbf6c51f9f733157c4b3b7704ba84807edeff8effbd6eb28b25304ef44921e5099c8b2071f737370c307ea39a31a164eb7db147e798991259daca2c94c1124cd957b590630e8687da296dfa0f2183f5e6f971b1d7bc0337d4e070cfb9db147e798b0242e96c0cc100f81e576f982770249483946d4cd81fa8fcf318724bdcaafcfcc519b6070c9337982482dbfea0fdb1,
0x132571839b8256878fb05d647e0ba21d85c34f298799a160784e7b628fcffba597adc1962db64cba0efda0a3f38b54c52ee2b93302fa7dae76c51f9e626e0c54b3b7da8c18619628b2eee981c5c09aa1f20521060cbe9a75f247616a36249c694a7c25802d5a56d0a929e8c793045c351f9c9aa1e5e649a7a2d1d9262d5b628fcec7498cc09324975db847eefb5b83705b6c0eaf0dec2ff349412183de3753f20dc1c54e44950b7103636b9d475f9ac9266197db147e759439cc52d64a64a60abb24ae4165d0be9935f246ccb9cf6c51f9e625bc970fc30097c2e5fd8ba32ea78a7cb9d39dc4e7b628fcef37cb8e62019a687d765bc970c10e110160635beff73705b8d5bd85feb6c504dd4fd47142dd5aea3f3ed7e91be6297325717c9cc1e438ce32e32a8d224e9d2b2402f683d662036fde79899019143e151d78f2,
0x1a8fce8d897096764d507dcb3e4fd0bbdface9dd48c792b1d5a8f7cea3f3bbc3ac13925d652e9e0a8fdcea3f3dc70cbe1e5bc0b8162e2f7b47268d841d47e7dafd3951244b99246c87717526a88b83f51f9df2e398a5cd3577b599f2e659937d9b861c3cb79ec2b3eb25633ed8f3aca654b2b2467da0a3f3cc57c16d13e14e9f212cece773f7ee5071dc12e81e67cbf6c5a8be2608ef7da6a2ef03d770a91149a5324f5d210c1c7323b69ce7a8fcf71c398f6d2cee69a6f5d9111963efb7b628fceb299581c834c52d64a60892679922b8b8c1e6e4e45c15905ba943b19f51f9ebb30d1e67019b81dbee470d1942ef443c67dc0eaf0d24a6fd197a8b43399f6c6828fcfb5fa46f21977314b99207c5d1056532b3787ac940e3c219a17602f4f2080fd47e798edf5aa59cf2eb93bc166817781ebb,
0x1ac26d28d4e81ccce0fdce5fb60a938415c63709fa7d8fc1962e23a57781d70a64a0e5c00b77dc28b992327fef6a2e892024cad8aa4a0f310f8fe0fedc48334d5d9076c79d53bb73132c5501f83305de07aee7a264aa7b89b828c28b3e4ad8ad3a3dbdb147e798ab43e49a98a9676d64f00eaca09249e15064ba9ffbc903df7e26d02507962579aa2d1da349e80f5063064062972338a10334f715c96a6ae4104061e81c03ee7ced8d05ae0809727183ec34c814b9d1b41b840a5cefacf64e4f9db147e760841bec067f6025906046062f80fe1bd84d2567d7b9ed8b376f6c51f9f6b5ff48df3178662a59dcc943d52ae264864c640a91a724a364316e34926a8bdced8a3f3aca65607314b3b592982052483f7332571839b81703ec16e145cd3ff7e9c900c7ab2ea4d50eac671e107ef3d7641989b826a3ed349f373f7b856e5e121fb9,
0x3f770864863c7dd0c12250d0b63231a90f216a2e482cf9d47e74b2f3b47230a8577f51f9de1b32965ee932232a2899f7b66785e971dd94223f890ff7eded8a3f3aca4c58a96b253045d049c9e9c160f37c88d3ab33025b93399f51f9c523b9dc1702f6c51f9e6618a76ea50284b9b02b92bb2ba6e74bd92b10c1f51f9ec3994ac4b05db147e7c0e1d94152498a96bc89c4b8df555af31cd3927ea0b8cf408ff8ee63d40d32891911ae23a53e14ea4a170ab720a7d29e7be6e9fca804453b53c92591fcd65362f44011d101076874430034c3703dd2a067d46e46c2a907557a5f9f33607ea3f3e652d2ea7feff2d24a34baf33ed8a3f3bcdc64f4965ebc8a407385dff1dd9426514934aa445e5a732832af8f6f6c51f9d6525c12cbced649472a45c05bc21d9af413d2f343e63a6405273db1a0a3f387e62c53b,
0x59662bc90f62a59442f316f25d2f827c29d2f52eb7c68f9285f24fa53ca069fe346dc9b027f2a02bb60676a7915d23f5725cba94dee72594d99b1114d64742e91000c00c62e81da1d149d0dc0d324b4a80f75cf43520aad73a8fcf3ff7b451b0ec901d24a8a4e3db147e7b0e676b5949c82d1d2597ac961a6a25d1742697af4e6d99c1472b88df7b634147e779b8e624f4bc8c510f5e639b1516f2f550966e81a850bc8f5d399f2ef94aee3f1a3ff732c7dae6774c430f466f0b2928e2beb99cf51f9caad14b24494efc68f2bcdcafa6fbf199e666a7c352ae9bf4760293ac8ac9c0c3a8fceb93b8531262061ed5a272305cd73a8fcfeb3da59226af51f9e679308ee9f253d91006b375cea3f3cc52cecc29d26132c6667d99d5c76c51f9dec2ff01cc4a08f7eb4c654c5906047ea4b77c3e2dcc644adf13946307c8,
0x179771651956fa4d324be73e4b0db10482bb3eb7f6927af7ed051f9ce61f8597aa62a71771651956ffcd327bd11a3c926db01fdb147e7a5f9f700d2c06b293629d9557acd512e08a95521e0ac1559ef1af06d8688588e7bdfa8fced52f3b42821a7cab4b7f7f92bffff94373e1fc7fad6f1591d07f6c3992ab44ae56073d47e7bfdbfb9a59d9431efd78f25422884655415a861ea3617f14593495585f0db83fb634147e701d8a9698ca98b20c0967019fc3e9acc45d59ce27b66bc73b9cdf2fefc34493d1832f82fa64d7c9c2c1b9ed8a3f3fbe62bc8c510f4bf8af33151962f550964e81a852488c18b88f5c0be7dfb4147e701ab31b625e6d2eae3ef34fbf6828fcf999a04b4ae4ba24cffde0a48186f607b9bed8a3f3aca4c58a96b253045d049c9b213ed902e78689dcbe431e5cf6c6828fcee35f4,
0x52cdcbb8b790a0cbc77c0446d9b5d265086d912265431618952e9c1a7eda58fcbea3f3aa768e6e5e76a99ff97f37d10d73f1b029252c29bed8d051f9c2abfa7cc5316ce5dc5945bc65e3ae34fd65e7feb2245c2255c4c798d59f6c51f9d8a96769748e045099a5d708d517122a62197db147e7edda6ff54ef59eee70e4f95118965e769d9ffaa610c63d3ba2ab0c2b2d65886d458a310b3ed8a38557eab01f52e5ecedf5f5e2bee1acc4b2bf24f491db30fea3f3aa768e167fa793d13e17aa67e4a7432da23a32cc779d388e69c9979be8d53a67bff2fe54c14bef95c6c36a38b3310af2fb4147b08557e5dc8515532ade88d4c8d74991212e3cac27f97d47e7d1f6d5392cbcbfbd6a99a78d82ce6fb4147e70aafdab315670fa5d4ffd7db2ee2caaab6c64d263c85403fb7fb7f69286eded051f9fdf0b,
0x2901cd0e88e18a96a44a98a9d300595c75c62509fa01d6527eb4d62284ba4702b080e3d11a1e21b2cfb628fce1fb3b542abfa7cc2165314cbc73fae32df3f4fb2245c25c431a834e7febc50d43fbcf0ba7d9596628b88b84d7c454537dea3f38465e93422b2ed8f3b0042e9f4c9978e2a5d970e8628bfcbf8d1cd7c454533feb9613d7bdf9a66052d5db147e7398557f4f4e24e462e5f4ed5e3adf674d69b96516f2e34fd00c8910d97089532b889746353fc7d9f51f9fd67b4b3b2282b05c24d25c44d431401ee6e6f37da0a3f3a5f4e1179d92c1722a73962a67fe5fc435cf9c5e4a01a2056d5d47e72fc2f72c2e2cbed887d8b976afbdcb0d5bff27a52cc79f7e6faf14350fed051c2abf2ee2ca32f1ff24fc4b0d524e2246fe834797626ae8ae1343762c7c2d11f3533576828fce155fd3d6a1389480e69c967,
0xfcc626b28f4ef125c65945dcb8d3f54fb39755146cc9f09ea93f9366278fab1d9e5641fdb147a7afd8a5d5451b327c27aa4fe4d989e3eac72582b2a7ea3f38569efbc95c25c431a314cad46196a2ceb46dcfca48a8b2ef3f997ca7ed8a3f3b9666fdecd4c54b3bffe67947b2bfacef4984fc8a1431619d694598ea304a8629a770671ea3f3afc92b50a407354e78aa659c8e093b634147e70aafcb28bb98a96b8d3f403c95c2255c431a314cad461459d68a8a7e49de7cdb963e03c751de2193299e59f6c51c3e155fb16cf592ea9842cae3ae34fd1fe5f293f9356998108a66783fa8fce7f0aa5e9e9924fb9f849271126ae7fd15c24aaa13a8fcfc70a92c1fd9d9b60891bf9708c41710ffac6909a18ae0314611e3e169a98ffb628ee59ef0ab558a8644f46aca5dddf9bf2292da8a8d3d676c51f9d4902abf,
0x455bf04a471ff6c51f9e9e1562a5c0fd3956d631a47035a580d3a567eafc6808e8af9bb94da20ad0890969fb634147e7a79242abf62a5b1651776eeb8d3f47f97ca4fe4d5b7565035a87e14b2ca49bea48a9fb62e59596aa427bc9e98bcf9ab3f324731faf143524ed8d051f9c2abf2ab152e9e5945dc850b8dc79fa7dae112ae218d18a63e975a69fc3c2d215825d04ea2cbb09a4b44a31a14d451ca4a6c4f04e94a62674a6dc6e9f5a7ea3f3a59d9141127adf7a8fcee58155fa5f2a725fff95aa673e4344704b4fc7e9e3627e59d3f51f9e9efb0ab2e1fa9fa556895cac0abb628fcfba8558aa94a90fb35652ccf16e7d78aa8c1aaa21173ef79effedc532a31172a23ef51f9cbf92cbf36919c6629f28a1a2b0922e3dfaccd08ea5e97f31e974b7a8b2694049512398e2f94fdb1a0a3d8733b58557ec54ea812,
0x5c2255c49b98e18b4801955e91a15e21aa169430f04a1fb572574acea3f3da55392ced5326e9548e26c133f26a68622817e2586a76238ea3f39da2818e69d1a2363572bcbd4df6c6828fce155fcdca918a9656c90d3fe7eb24505945dcbf8c01f9a4aff1ad1ab0a6640a49e8bbfaced8a46fccdfb56b2c58a9ab06b31aced8d051f9c2abf9bb14b28bb971b8f3f4fb5445c2255465c424aa44f33761c7ff316d9c54ba8c70cb37db1c7f3ec54c855438d27f29206b421149ae1c76c51f9cdc92398a998aac214ca55a35c9ea14f04d68f09e31cc05cb719438ed8a3f3cc5179dd24dc9209331348afbba1463dae62d0b449db147e74c85544ca3b55630e55a4d49ea4d8e0ce93dd26e0a94b51eb6efb628fce155fb962a73152fff54ce7c9b9f91421f2862c3129ff366b9151486a585098688d823a9b91c38371d9662537d7ca98a,
0x6d8a3f3b962197bd8a764f5ffb2cd59f99234d6718a69b9aba7fc96d1af6c6828fcf595f9cd5897913898a29e9c8c54b2f3b9faf33151654c02142822f55093001ad81172141a81a85263181972958182973157a82a7f0dbbfe4fb2b28adfff96f6cca1132f1d284294bd8a10c5cc18b9c724458da4d64c63ccbfd6748f4257ddffb634147e7e3d323152cbcefff31a5bc19ba57f96e97f0891a89ae6dc7a34e3feb689f12741aadb27d1b11b027f52676a2789da51b66294312ea6721805003dc1c21d41e094815a15c3ee35ef3f4b8549be3ea3f3d873296768e44504abfdfad2341c2de15d47e754eed979daa626110d12d3f51f9fd67b4b800aced8a3f3afcd61f992acc2a05d48472f56a6572ffd5db8eae930169d194a657d34a867da70fed8d051f9e9e432ec2abfacb172b03f49ae1ad7ff17551529c4b28bb971b8f3f4fb,
0x32b3f6c51f9e97e7cff0af1d2ced3227e450b844ab8898508549329b926626502cce0b08d6a2a4b10d01acbb2f72b924d1194b0e04949ed8a3f3b962a7314efff54ca5f9f29a5b13d7bdaafcc919ab7e7eb151496d06ba798c8d14f456d1f5d3ca7b628fce965e7687c4504a8e49845550845db7fdb5543f9b90ad55b36474ab0653322fe658af6c6828fcf47599b0b152cbced3a969a0496917e6b2ca2ee60079ffd1c0c6a7ee95fe5fc299ac2d16cc272ea65866ca6d91247a49f1459ff9a49b13ced8b9623a39e3a23159ef1ca08915284a0ca514a6f850867ed8a3f38cd474c8c54b2f3b6a25bc5bd1c0859ae535ba22436e219b216d24e96da5f0d8a9253db1a0a3f3d1d3c9ff95ab11ac2b02af5ff3f2a0fad2369d6f33879d47e775a4b3b228bff6828fcfc74b3b9fa5d2391143ccbe12e527bf8786fa87c72279,
0x18b014cc4ca651aa1996cc32cb2fe29e82664123bbf68ed8f3d25801519622166e4bfca90b18998aacb313cd3e8994ab4b38dd861d3d53edc13c21823da2dca796a60c59e58e412cbed8a3f3b962a720c9518a87ca987f15b3742e25b354d718ecfd1514c7e46a622bdb147e7b0d1d6650748c776334ccbadc2db2da12a4fe4c09b4d674b4518d73e93db1a0a3f3bcb152cbcee649270a817529bdd711cbd4c697b95c95a3ff576870d1aba6ccbb8b2aab3b82e930d8289bf2f3b634147e729b14bcecbb8b2971a7e926d12b6a46ebd600ad0d695f95f127b628fcf4b9fe965e15486a4fe77535a14c804cf17477ed1d47e74997ffecf9ffada28514f219462619d93e127a8fce1526ca80ed2afbb5d1423d05429fa8fce96768e0450432ed708957113099f4967e2a91c1a98b6cd7b95ca1c19fa8fcf3211e85e764931ca28
]

private def stream8_2 : List Nat := [
0x14fbf35ce523c524d86a6b4690688bdcae49d87b5768704ee4c25749d69449d884415ed89b9315331325323e898d536653db147e741826641a25e76e0095f598e12a3e4434130442264265199065b18b998f18f8a7b628fcf4c8c53b5c69fa63b3e478a4a691c1a9a26cd7b95ca1c18fa8fcee59979902fefea352c7db147e73723b4cccba54c7114151095519309522799bb1a919e540558576bb1c9f11d4a143cbed8a3f3a642aa1da652ab1872ad0c24f53dd7059fa8fce91c4da59dece7f3149044509a4b85bbae265f6c6828fcfcf89a0cbced32155165a7e4a8450af90d1abaa22c32fe0ac9898121e181982a82b2e96c4fd63299991642ac347bf5567221a01ac39c3a87cc57b628fcf49fcb152cc18d69a22929ed8a3f3cfc958a965e768e48dc985972c86891e290d4a66b5288afcb053e4b093753702ad97db1e748e372,
0x9d8ed430dcbb1eb0c61e0548619ef1aeb14955886896412ed8a3f39efd2999276a4c9a0f6e13a8b35d3218111a0d28ef9c00b01328a41819d1a568813f666cc1432cce0411414cfa19fb07e3b82c07482c4c20f54c1cb590920a35f51c6e87e90119fa8e81c81837543d47e71565aa3b639f349c777a568c011040b27ae7f07bdb1e75aefdad631f51f9d3092cf65f0e002bdb1a0a3f3a4d8a5e7656c712ca2ee5c68f49fa7dae112ae218b18e4804dd5e8ca8d53e1abc794bd42d15e1e0943f6ae4ae893da0a3f3e576b2ec2a965e8e05dd3f8b8b4b8025624f6c51f9de52cef274d893992158df42b7dd4902ddcdeeb98d7febdcae49d8aed0e0ad1a35744eed9ceb4ec31d9f14a5c1367010892d56dc365bbced8cc831d8b778a127b4666d07418fb499320ef4fc1df8e71b91e10e331f6c51f9e91906c52f3b15ffe56d4c8e58c72c8,
0x6a399f1a069e7fb634147e70fb152cbcede72b03f4ed7ffcc91ad4c812d454b3f1be6ed7bdacdeebba918e1b97af4f3b92a19f4446af276a47e027644223a1881921c62bb455326e8f5a70953a43dd8a90c335cf64103394369af5c3fa8fcef783382b50dcd7d47e721c4c259da7c18d236d384bb628fce936c64b3bc99a623419f52345d4351b92710ad1d1392d29d13a8f652d44b1144504dcfe7fb634147e741edf57888586252ac
]

private def stream8 : List Nat :=
  (List.flatten [stream8_0, stream8_1, stream8_2]).map (decodeChunk 11 256)

private def exportData8 : List (Nat × Nat × Nat) := [
(1332,0x220000001864,0x52),
(962,0x1006000000080000,0x8),
(953,0x9400000040800908,0xe0),
(1333,0x1008000004800000,0xc),
(1339,0xf008000040800909,0x181),
(906,0xa00800000000090c,0x60),
(976,0x221000800000,0xa),
(328,0x3002000084800000,0x15),
(1087,0x8000200200000941,0x21),
(1147,0x9010000004800809,0x61),
(1131,0x30001184,0x22),
(664,0x2000000000000000000000000000040a010a010000000,0x82),
(554,0x1c00000004800000,0x18),
(847,0x200000000000000000002000000000000000000000000000000000000009480300004800000,0x380),
(338,0x8240000000002048,0x3a),
(595,0x209020808004,0x58),
(150,0xc40440400000000,0x5),
(248,0x9600000024000909,0x141),
(225,0x20000000000000000000000000000000000000000002000300030000045,0x5),
(211,0x20000000000000000000200000000000000000000000000000000000000840210002400090c,0xe00),
(4,0x401,0x3),
(77,0x2000000000000000000000000000000000010421000000451,0x83),
(278,0x24000446,0x4),
(299,0x24008480,0x5),
(308,0x421000001020,0x3),
(329,0x8010405000000000,0x10),
(291,0x200000000000000000002000000000000000000000000000000000000008410401004000000,0xe0),
(302,0xc400000004400000,0x18),
(21,0x8400000014001104,0x78),
(206,0xc010000061882402,0x501),
(281,0x104c080400070840000b0,0x31f),
(320,0x1000000000c6004000060,0x87),
(333,0xa004a0000004000000,0x1),
(358,0x8004e0000004000060,0x7),
(151,0x800000002008858e,0x245),
(279,0xc000000004400000,0xc),
(449,0x8110000024000000,0x1c),
(190,0x14000024002400,0x30),
(253,0xc40000004c00000,0x20),
(222,0xc000000004000402,0x18),
(179,0x100000000000000000020000000000000000000000000000000000000000000001c020004000000,0x7c),
(198,0x4000000000000000000000000000000000000000d010400004000809,0x261),
(96,0x44100000240005c4,0x83),
(158,0x100000000000000000000000000000000040000000000000005,0xf),
(140,0xc004002010000000,0x8),
(156,0x800c000001080000,0x10),
(157,0x1184000001000000,0x0),
(169,0x400000000000000000011c0000001001101,0x1),
(108,0x200000000000000000000000000000000000000000009038080801080001,0x741),
(174,0x10180000000004c0,0x39),
(178,0x11004180,0x10),
(165,0x11c0000001400000,0x0),
(30,0x8400000041080000,0x18),
(51,0x5100000051000120,0x1),
(31,0x1020420040000000,0x18),
(62,0x401861080000,0x20),
(63,0x10a4408010000c01,0xc1),
(16,0x1024000001880000,0x30),
(76,0x204002040004200,0x0),
(93,0x40100070,0x6),
(0,0x100000000c01,0x9),
(2,0x1030000000001020,0x1b),
(5,0x402400000c20,0x28),
(7,0x400400000c40,0x18),
(34,0x4000000000000000000000000000000000000020b401000c61,0x2e5),
(37,0x200000000000000000000000000000000000100000000000000004210000004000461,0x7),
(28,0x4108000000008140,0x5),
(6,0x8210000021000000,0x3),
(59,0x1000000000000000000010000000000000000000000000004030001424000000,0x1ac),
(25,0x4210000000001020,0x3),
(50,0x4400422,0x2),
(52,0x8800000000000000483a401a00000039,0x80bf),
(17,0x2482081014000d24,0x2),
(13,0x1020000040000060,0x1b),
(42,0xd80c0000c0000000,0xb6),
(69,0xc210000004000610,0x0),
(24,0x2920022000000900,0x8),
(19,0x20000000000000000000000000000000000000000000000000000ec381c2244000d21,0x80283),
(26,0xce381e2454800d21,0x441883),
(14,0x4000601040100920,0x41),
(20,0x20000000000000000000000000000000000000000000100009050101000000000,0xbc),
(27,0x14019400000000010000000,0x1),
(11,0x800000000000083400000035,0xf),
(1,0x40000000000000000000000000000000001004102004000d01,0x181),
(3,0x24a0000004200000,0x0)
]
private def exports8 : List (Nat × (Nat × Nat)) :=
  exportData8.map fun (i, bits, signs) => (i, decodeClause 313 bits signs)

private def stream9_0 : List Nat := [
0x345b0ef6a84ae4277ef4e457e352f0567aa738f22c7476ba5ee24004ac65488873963f7a231cf1c522464dbfe7be30dd2e822a2c72740ee22b2642512f41163802521f96dd12950a9b7d1fb1fa2b358a552662251402746e5f163b8f8db22bee3c5e0b815ddcc89c1f0996156edc7b6457c800159e73873c4e4f84cb21c0e42cc3045e9dc7b6457e0351ca9782b3df0a35049cf20ce708088017773233c659ec85943b26b71bd3915f7c48cb3d9f976a27c9b7ef98778be0514cb21b893e3796e3d8dbe55c4d78a916e0e48ef9357c826c2a4d915f056790f10b1d63cc566f99bd3915fcad964f11967be444ea60778ba9df1af2dc3e56afb3342efb97c3e46f4e457e3554e2f0567ad642c9965b991001ce1cf1393068b17135e32adbfbc8b06e1159151f1b6457e0351cabe11782b3ce78127389e8404400bacbbb992cd19e32d838f66550e7c4,
0x1936fca99820858878769f08fb16f94f9631fe73ae6b974e8d69268c38ae86f4e457ea3192f7c252839e60841c39c72f871fe98d59b6457d3a202033f9790e072a420a618d19c4e008bd39531121aa58c32c7792ab900f94ea734e8de9c8af920464159ff5f2ca934645acd15310b397a74e8d915ffce4c159e42c54dabb4cfd936fdf30a9357df08800e78e709037a7bdc8af9522dc46417469d129f2cdc87d08b380399de841b5dc566890196e5046877ef4d7d66a127637483d1965898d748a9b871c438a29e240794fc240de9c8afe4dbf606fcc24ed3181477357795ad7a0d0baa7e5b72a654cfd0fd8a9b77b915f7ae712c082b3d976323454e789111b964cdcb47d08b39be466c871520a6181701606a42f29bcefd6ae6ac6a88ac5777b915fcdacd2bc029decbb191a13759737bd3915f8c978dd1de53ce59c4ef,
0x17a017bd3dee457f46df82ce6d1d192f678ce1ea0dd0272563ab39a9022d61c67bcf326ec607a06844d0196124ca4c8cdb333ee95a7b66f77b1da35a6baca66bb035b87c43bf6457cef0567a5f3ff03ffcab81a5cd82772a4d1ae864dbf2a660821621e1da54e3ec78adf1aaac0c729fcf352aec8afb8902b3d96548ba06e5939490b46aa9c6c1bd3915f3602f67cee548731a35da2af46e3b5b2312a3491cfcba2c8bea9576457c067f68c5d02f21c0e414459aa155e74eb9c42c43ca9c919101577a722bee209d1192f67f46e3b592a7963e873a2d3270045edfaa6c053d93360d915f2f6793d32ec6549a35da68c5d038c0e44845e9d3a377b915f3bcbc159f3ba746d74bdc72a549a35da692789c5c288d032e504ac45de5f548b3bf6457f2654c4582b3c85bcb54e8d576b6457d3a0067f2fc0aeeacc548ba1a3,
0xd34731a3cdbfee2072c7283f8f607364630a55c809523565d8e728321674822cd3b4f9bde9af82e32613d4cde49c5274455e6a00414799e93d05decdec8afb491782bc54f1c999e2c76526e8aec8afe4dbfcd82b3de71565d8d838891e39bde9ef722bee44cf8d0d192f05679e31f91ce2a7a83383748b1928a8ba5594561dc2045ac38c6b2639e67e5818cf8f408b0f1119978bd24d0f90196525305d62bb22bf9a9782b3ff254cb5b2faa9ed9b1f2cdec8afbe366a5e375d55d2606cd8ee2f427b6f4d7c171938a5d03d479e49b92553a1400828f33d27a0bbc0bd63ae32746fc6400c7372d915fc9b7e6c00b67a55e6c311538b2ec64480bde9c8afb9130c179cc9e86ebd3319c070ef9083d15bfa114576457e3520069a0567a0d6a08589c9966c1b22be4805e0acf4ae6bf92a65ad97d527acdab63e6a11c41dc,
0x614ab9030c12a58ce33922422f4e7fde9c8af80dec1a60bcff0e50cf06728b6503964aa4d246b7af210f24e24f1026c8af8f917b3d741a48c2c8c73a2d23eae6a3e5b22bf931fc056790b25553a351f2de9c882c067f2a48c9cc68c7c8c3db799021b027b1e23c5188859190ffac91e920afccd8364726df95300cfe42ce0cf14f6204ddee447f0067f69270a7891a0658c0d80811719d2066942bb7dbd5f5a826a686b2b93247d5cd4d835bf2a6cd47f347c9e6c30711fc3604aa7b7a4828d513a07cb7a722be85c788033fb4334d46518b468c842c448859637a042a1a631a5d24f6d3c479c5c63c4d915fc0bcc06f243f45ff1b4c1fe1ca255940e59479791179180f136457c800dcbe32fcb9aa19e7a4d836457f26df95333cd80769c188912ab8cf40f486343f9a480ba0956fca9b351f2da8e56024800bde9c8af9de5e0acf,
0x1676fd9120a9e0ed32e2c002c5eadb17c286a7f6457c16504624cfa7c9f017b22be311b78293f02f7a7bdc8afbe0464bd9e7409805555a56ea3fe251efce7101b2e90881d5999e46a0b39e40819c19a052121fdb50a3b468318d8f364e484055de9c8afb8a30a39e4659fe9cbb5cf50e016b1adb25f20ff0f314c1030ff8f41aa9009b49011a90624a0850baa130c77a722bf63a79050786ea63b3f0ed6c45819cdef4d7dd8172828bb0758825a3cda0daf0fed7c7fd91b19dee2ce0de9daf4e5859bde9c8af9391782b3d1636b1ba25663645462245622cdb8d82a67f87fc804da4b38cfd6ab305c42c87fde9ef722be553f9782b3f034baef9b3985d0c9b7e77b893902944ee40843c42c7363079838c5942aec8afb2dab63224057890b1dfb22d349e077ceeacd9bde9c8afe6cbd9f3b9fdff81a781cc68c8107c8e6f3646,
0x58814ef4e457e325e0acf6785ad191ba0591d2c608a7c48bc7c88c07cc4acc70d9045ca68efa4a2a637b56e2949048e5241bacb8a7452b1429d915ff8cbd9f97a08ce23022f0b26f4e457cf498c0352f67a29c922f7bd1809593598e1970cd98b2ce3f0ce58d9cd26fb9e626acdd1197c2567a13b89202c5e85f0a18a205229de9c8afb3e85c5ecfe8dc4958caac7ef164dca7041d0b1f18e290a86ea7762c72e1f849b3fb222853bc7e2c9b234f6ed9e832285b23b7bee3fb38de3bf1cf2ecb8ad51fec8aff55df05632dbf7a722be8b0fb9dd9c88b0550b3812bdf0fc0c30c21cd7886f11511588b8db71a9e47e5a91fef4e457cf49f09a09628bd9eefb33117a576225432ab1a4d7bd9f33662cb3b391e6284f42239ddee20e388854f7c30db7ccdda9a29c6cfef4e457c351f8392c6df75e24d52b124142a7d133bb2ea45018244e2cc2d6,
0xcf1563e5b22bef251f9782b3d3c0f896b32a32e948b60f6457d9f2f67a9e38faaf65975f0348d299e28495a23b1ceef6c3e5bd3915f8c9782b3d6b46432b741a40b2285d311bda4eecfec8afd46031ab4717b3c52b4ccf9f11950ce5c74a731f474fc690881c7b5ca764276b18a76457d9f2f16e3f24c1c611a28801d2ab59633c39b3fb22bfb924ba517c473b9c531fde398b10309bd3dee457e325e0acf2325acf90f9817256254a0ada2ac8b88009013293216394906eb2f1fec8afb3e5e7d9b94e0838c645b450ed6d5d89d24016363e5ce286ea7762c72e498fc33fbd3915f67e325e0acf200da9c0117d577d6b65c3292b3977167f6457ce70e78bc159ecfed48b352eaba52d66567f6457d837c214267d8fa3719dccabdf1fb3fbd3915f8c979d21d310033ea7c29dca7041dd2a239dce298fef1cc,
0x1d51642327265d05b4b8b07b22bfa52f056792b12a58c50bc245d3bede4009a8f6cc1ef4f7b915f442a8a201782a1e33e458b27557408c9c9ae2b68cfec8afbb16d74a5e0acfb18a11001951151177bd489c6f8ccfec8af8a4bd9f99f54e590fcbcc3cb46af3cbf96d1c63c458b629de9afb3f1981c87b59451052422072ec2090f93c036b4a5b607d1f21059ab0b78b6b32cfef4e457c9d8159ecbb19283072142132123a30cf6ae3e5bd3915f68e8c9782b3c5919ff2e52458fa15d0b78d9f91cce496b4d4fd0671190fe1179ba1b411816e95308d5e99fd915fea994bc159eb58b26f4f7b915f8d6325e0acf1f216d6b23246432b741a433e4003a8748b4d1f9f11950ce5c74a731f474fc67b5c25a460a67f64542cf8b2446ab65b8c33fbd3dec7ca32400748b4cc1a9e7557507507cb7a722be3e5192f3a45a660d4f1c79768a,
0xf8ac62844004811f9164efefe8a7e38f6e90881d9768a6ec1ae4865ca1bc47450a452474dd1d8711bd12417309a124978ac5be1231259af67f7a722becfc64bc159fa51492a19512b146152786c7936fe7720024035e7c6f7a106dc6f31e45931f0e29d915f4cf1cbc159eb5b07bbdc8af9c01165e0bd516477c8c9970b1949ae2cfef4f7b915f762dae96325ecfb19001951cd7bcf89ae23f4ca7e38faa28490881d979dd7286f0e2acf931ce21839439614ef4d7f5795ba82b734520a2072096af7a722be298c9782b3f327d8f1418c65351ac0f0121ed72968a20a1f4fccd690881c7372d728c7a75780a4865e68889110f5b4ef441ae677a6becfc66078090f6b68a20a48440e5ca4121f27806d694b6c0fa3e420b35616f16d66733bbdc8afb4717829c6d2cfb07e5ca48b3525d2ea9a71193935c58e19fddee457e352f0560c8b,
0x1c99f74f58022e67865c67bb326524a18c2d68a0e94923e4a7cf992398b2ced9092040439ca684e4a40738f7def54c39e1865cc172adce88fc9ae88fb0aa761d915f1b22f1ba39b0853fb22bf4f58e62cb3b392642b22c52903df7bc618609730fc9f75e223c8a2c2c52d62cd8757c5b913ac28994fd877a6be2a47ec7e85a459c2fc47ed84491ef0c008fb0ef4e457f57992f679d00a7cba8ca47d0e6338934cfaa718f2652322da29669e799de9c8afb065e0acf35222d26374cbb1b3d30759527b4e93869cb79b5b3fbd3915f14c6b192f54e41c1e0253c9c0b34d14e967c7d08b39a64cf06115640029d915fdabb1694bd9e4016332a184f7a64e29f1a771ba88d8b126bd4cfef4d7d8314c0e43dada288287c8ebab33ac14ef4f7b915f68e8c97828a51e8e2cf917d516423272672d6d2e229de9c8afe94bc159e4a86544ade1,
0x5c5099169090670e67bc5e463344ac603249fc1545464e3324561d478a16467f7a6e311f91f1978e1271726a4ab514b2422074cd56bd0b289bdfb73867f57d9f8492b1a05c5758cda13b22beeff54bc148ba3fde9c890597233d571a9e14b4cdcd87755b083160dd33fb22be7349978dd11fbd3dee457f4aa52f056799512b12a1f158fc3b316ed29acb0045ccb9415addf494999f224953e7cc91cbad676c849020267253427239c50fbd530e787197305cab73a25e27be6ba18618258ae7df7b08b728a14f2d9866cf4c38c409f17e30ab0ef4e47674f208a14efb7d854f1c6d153323d1e8e2c80455b70ca3c0a57a165184275d9ef4e457f2b78bee77a79f91cdae3613aede8e8bc48ecc52682c8aa0a81fb0367e829d915fcac8f7db9b2f43082eb2d511fbbdc8bece6d71ba6721d449b383df2f10c30c135116b1648fde9ef722bea5,
0x66c5ecf7cf446e9978e636490881cc20b94ab7661c4ddee469e4152453c2321b2d5d634014217e3803528491e361bbdc8afae2697c2404cf67ecfefc9b7e39c554aa0675cc48440e6705e25ca938bf6f4f7b915f52eccfb19ea9cb349c107418c652ce915465d8e2325634076265a05d758f9883bd63a9f9a9e2793a26cf6457dc60bd9eab152b899b33ebacaa44047361018453c154d915f6982f0567b8c19533e37434c73848a96ef7236762c1ce20233fbe2338a9dd9fde9c8afa9766cf9782b3c5bb4b3c2d75ba4f58d1716d0d02e2938dcc9343387b19a6304fe4545d645616468cd9ef4e457dc623f2f05679172656df5b92b1a05c58b0cdab7d9120ac032e3b34cd574f8fb2eb10122fbeb7ddee457ce64797b3c6706ea2358e5d6b3cee9906806444f019dbf7a7bdc8af9c015a1a9464bc159ecfb2ec68b8cf44b0c1c68165428,
0x3f31f65646380f6457cbc146e8e7b31b453c630678d9eef7975ae1d4d9eac731600c5b53c352fcccece403de9c8af9782b3d9e08b8069949904f01934274819e564f780f644073badf1199d9cbf3b38cd00f7a722bea58d4bd9fb33a068aa72cd27041d067d852c31ba4551976388c960d01d899681762c3e620ef58ff2accf0f6a78398e88d1d915f60cbc15a2ef8b27563f68c6787cada3477a722bed12f0567b2ec6c1d1192c33d1a024f64ee3a549c3545d049af5aeb0ce0ff1ed519439479a3bd3915f718108e202b3d6386c0e2e4c8f44589f891a4220716e52cb94e955b44958d02e3a572dd7352c9cee47aeab6c688a610bd6a5f49c82d8c04d1de9edd1e08a9a3abb9c3477a722bf959a039b46a2844040a47abf4ee8887388af206a494488c73c8e9a54a44487c24764a8e7a6413437d38058a251292a9330a008ab6457c6f,
0x2b3e126d87172647a64051c36653c71e97a2bd0f252c5446544ac715b70ce4dbb19d85309de9c8afeccbc148b60c5b01b3c11774666bec99509dbe13b22bfe1d290015133c958cabde715932aba5a2a82e3d9ef4e457e9e55919679e5121729e41e32f40fc0d93161577a7bdc8afc64bc159e7e0d945529ccceaf02534d1a8f9729d9aa72cd2703c47799f921103bf35d81ce21cc9b3a2872e6a463c2db477d78ff67b3ddee457d96d5b197828848d10918c0670678668f7ebef4e457c07192f67b067006a4478fb3c7ebd99c5c9a92a7852c90881cbd0b2890cb94a54e70914e8cde8849eb88599a179dd6dab5b12fa428b8a133964f4ba8b62ad4c8bd98a2cccd82a117d9ef4d23233139de1df315aff5fd7de9c8af82b3c9608590a109843b22becfc548cfc9b7e3b490881df9aec33910c19dc2367bb301da5c98d494f08f,
0xaba398a78f30e88cfdabdb8e957a1e52641db3d018f20f611e03d01c1d53b662da9e1aa3c80f7a722be49dcece320acf9de2324623c175e83e61cc744d9ef4e457c93b938a67e2f793d223a1cc3d03ccd9ec8af8ef17af41cc8f31e35216c07b22bf1a82b3e0ea9c0384b2ec648c6817162c1ea76e251cc84ec88aa38c2ac06bd0f2479c54473b80f6457d66892398a785eb104a308cfaa100f6457dd8b4bb56922f0567d8cca89185499f9dce2bdef2e10a7847509d915fd9829b61bd32e778fe1255f2e525680360cabae311a8e2154ad14705badcabb22bfe1d2eaca899ee925632a2ab9329e3cd44e2b2655d67d8b32640455f79576457da299ee3a0eaf7a722bf4f2a95633dc98e489094f1355e8c6ea3b22be4bae72b67b45505c7b3d84f972922c06c1c277a722be6ace3119,
0xfd08b2ace39dec8aff97a52f67c6a4a84ac655e15dd852c7ef72684a702a72892b412af12e64277a722bf1fd3c8236445c4015161d638e70e818f8e7a13bd3915f6988c97b3caa5350390f6b68a579d71f01ef424975cba812a1d60df599051577a722bf093b0535b461da00c7a87b187499d93926a7291bc9d8828f68b784ef4e457f66d145e0ba980ceb86f9490513b56675803d915f65b54ec814919875c9031073cecf6457cbc17531bc8287d1e48f38a88e7701ef4e457cec14de8db197a99b30de41490881cf2b94824e6841cdaca5d2998db61f23874166ac41e422bfc277a722be558c9782c0e43daca595ee3249b51b61bd0decb9dc8288b9211039e5729049d807c9b58ce14ba52db131be420b70e5b883c8457f2aef4f7b915f2ac64159ef124ee5a2b2b74c27cb01b2e23246b882e7cdabfcf6639c3d467,
0x521b3de9c8afe97cb81e325e0acf2448d5ff839481ae64c07bd3915f84c64bc162737a3bc4e059a7880ccb0790e665cbbbe411677c2dab418f2a74276457f4be59782b3c9123532a7fd7754e83900657def547153b80f7a722bf092f67a2616ef3abaf42271ed1f91cc67109126978807b359a78bdd5455390a087109a13bd3915fd982fd666cb60e67a49e63849cd9ef4e457e3f0567d450a2e284c6cc42c7193ccf7a722bee385e0acf3f62443f47fd772be2ba0d74751de9c8af9a01782b3ec6678338e651fbfe848458b6c1ad751426428d9ef4e457d1434be59782b3d13890a3525633c3f67fcfd0ed06a9cad003d912ac2a060f262847153b9def4e457d4f2325f093b4e079878a8914612ab440feab10bc4404b99ef84ef4e457e325e0acf36a6785ad777fd8c11907d0669ba0fc9179181c71ca0fda3f,
0x1bd3dee457d669e2cf9192f679e965607f58d5f0a0fb3428d282e7cdabfcc738f30f4266bb99e1cd84367b22be3e84597b3ce62d8ce10d2122134cf6457d430e28bc159e6e4488bbecf6457c14de83ed2403d987f7a722be1f8c9782b3ceee20b9f34cd7736ad4c5b53c45c2b2796e645620e4540fec8afbc93447d0bc159e55399d8ce1f11f22eab5a980b6f906d133de9c8afb8e1782b3cfd8d70911777fc7d0fc8fd0ab8ab38e77bd3915fd2f961f8c9782b3dc7091095a82870bbbfea78dbc6e4bd0768608641fde9ef722be7b88a0e984b49464bc159e03d9a702cd3cc41cb7fccf6887119326dd03a8d088aab45e24446084ef4f7b915fd9c64bc159f719982e6f5a99f332ec6c1c4687107c8c61ab9f10cd6cf7a722bebbbfe3e9190529060f266d0babe42984cf7a722bf192f05679221ae3ff93,
0x30737428ed94f37e3f8cb9dc069d1abae31a165d6a117377aa1076f47706d126ba4e5803d9184e6a2c91fbbecbb1d95a309bb2bdb2a4edec8afb8d138bc159e898b58cd2132124277a722bee50e391905679ae64ca7a3f6b2cd51391314b066acf37de9c8af87e325e0acf768a3fe2515545ce56ea08a44887c51a9ce20312b7c7556e419d8d21113103ab3cba274246e8a42ced613af54630d66f07419f6619f7655b317b9dc1660b811b0fef4e457e9ecf35c3e43e66c85345989bcdf7a6be74073c4807fcac277a722bf4f0d4d914211b39e66a2e03a24af9f6ba3a89bef4e457e121f8c9782b3c6729e8b9012246a678cbb1a2e694e6680dcc7b4fe4549ba2b30e344396a79494e02242b232dfe3901fde9c8af87e325e0acf4e059ad994f00de620f1afd56426648885171d4d9763759926ae1fd7fd7768422f4733,
0x17fb7192f05199852ae406d51a99e2d832ce67b60e53c29e32e4d5a9a1aff4f0edef4e457d8c3b65e0acf4509b9221b52141fe97d4d9763b2b071b1213525090df867b57edef4e457cff192f0567f54a78ca42ccb9dd4a09c2d34003fe3fc7b07cce67fde99fdaca3253db334c6baf41ff692df9a306ad79c9056cf5c62de6a7fde9ef722beffaef092b060e325e0acf4249ba1421310b2d6cb9dd2301a746aeb8c685975a8cddea84137d915f4567ae30cd4277a722bee511905679281ae7d7276994f47ee4d9ab8e6fbd3915fed9782b3cda89110a26f4bea6cbb1d958389b9099090671478678f7dbde9ef722bf099bc64bc159e53c6521665ceea50bbc51c8007fc7f8f60f99ce6fad6509cd54fa729e1f9dfe3bd09d915fa4a27029b11a322629656613b0916fab9acdf7a722beffaeed291905,
0x6f4e457dc73665e7ec967e8d601aa6767bd3dee457ceb9380933f2f679d632c02766414850d742635a5d54c1f21811976322499ec8afb221782b3dd09960124884a0f241ffafa6a3b3de9ef722be77192f0567a1402e7cddb5dcdab5365d8d1708d183916aca84c266c48494919e5162943da2b29d22a1ff6457da23e85e0acf398ce1f11f210b2eacb5302627c8edef4e457c3fdb8c9782b3f67374e03f8ccc29572024426633c8d6c60bad820d688f98f7ab0fef4f7b5fa3fe2515548cc6ab50837c228ecaecf7a722bf374e02f05679fe975df5324426665d8eca850c604dc43c84c848a3c33c3387b3fef4e457de49acb35679fe06ffa782a71cc0ef32335cffbd3deda1a32741a328ecafd4900ffab3537de9c8af829bd35a76e8ff8945551a190196a1835847c2b1866aa8b061a7c8b115115bb7bd391,
0x1ab63b282a1312d3768481551619e2683da8f6df6457cecbc159fe92443bde9c8af90e07dae325e0acfdb8ce52e404891a99e32ec68b8850b939a2d1fd538d68ac8a89a4ef87fd915f21c0fb5954bc159e7f36a2164aa1319e2120cf1ed6194f15715a98b2ff3fef4e457cffb72f05768a3fe2515545cba821246bf18fa65dc710520e8348440e6b9f925a0947f673aee57894e14406036fbd3915f3f9782b3cd7b73b45dc913533b261d5d07a8819e76fad10d186b35ef4e457c7d0828bc159e7e473acff319cdba124cf67037fea2cf9a9a141de84db7d915fdcacd7e5560ad19a7dbaeaa60f90c344b965dbeeddc712f6fbbdc8af9782ceaf271441d3ba4cc9957b22bec885e0acf74265804928347eaa9c498b2044477edc98b6fbd3915f22c176685084cbaa983333eef905f09592e0b41fb06a7e9b3,
0x33da33533b465d8eca76496448c39cf4e7c83d46f87c433ca3c4a6e14956a1cc1debfd2f492f1dceac2bb22be5ecfa2c6714f0f090915012f5771dc82807bd3915ff4ce7123905cbc159e4cda9b432a75a67cd633bde3a33e4c99921f13460ce69ce67b56a51e3703bd915f71c2f05679223febbfa4771f420a6bae335b2d4596f584ef4f7b915f3b8c9782b3d0a01737a36e3e6edd1ff128aaa6ea80cb50c1a0412d20525d95b52137a9f1212715080f92d35ad2301be319e66c7718f6f6457f6fdb2f67d77c51f4b4ce63387c47c8baa983333eef905f05e47002c5dbd915f2af6cbc159ebb9b56a6cbb1d95838970d88f92927c433c9d9ab929cf66a78324990ab4311e2785ffdbd1da2b2d3ecf7a722bfe91cce5a59a50bc16d348d32731b7d4ebb5bd3a171b2e67d3b9026df47700647adee44b7ec8af9decb,
0x147b8e6e0ad44bbd3dee457cae0ada325e0acfed90b255098cf1090678f64b7fab51974ee592eda69e0396864ca47b325d915fed8292d1ff128aaa46ab508326025a69ab2e557e3b7bd3915f84c64bc159f95aeed354e39801bc49989109417d19f325edd91a727338032e0ceae6484bb22beb8c9d05f9733e9dc8136fbb77984b4bd915f6862f0567b231cccb9ec0671788957c93a8c9056897746918ee2de3b4ba477e9c7636fb22be5ecf37022051e3e43e24bd7fc77686360d1b7ff970601ef4e457e13192f05679d82e7cc96d6c4cdf980e13bd3914bfcf6e5ba0e32ec765cdead3c1e2833243deae3dc97b22bed0c0aeb92d70eb51318f41073ceaf7a722bfb9fcc659ee591269ea3b22beffaee0ab8c4b4b519bd915f2f05d4dff5def55c65a8dbef4e457c06157982f05,
0x4741c675a75c3d04765e27beeed140609bb1138b29bb9d591f3f73def4f7b915f07a9e30617b3d6096b23226c26e7825bed28d947e4f4e4c45cc5cbade1b390133ece5ef50af764d1d07e071a2354c7be3f24305e25fab00b95decd42ac30c8eceb4dd8248ddddb255ecb52285503f43f86d05ba058bd5b65083143183106284bbd3255294b28a14e8f92df3e6184ba2dc4a9c48f8a0c4babffbf3efb974584608977a6be884878bc45806941aa202191fa2c621b1fc3ddb416e8162f48742f9fb9bb75e4fcb6611dbde9c8af9782b3c12d12a87cffdb199852ae404cc4886791ab2ec7654283992fc4a2aa8ee480cb518bcba041ed02906da9698e612e544481fde9c8aff1d099aa7004582a1269f2334e18d873ec3b23ee3b66cc6c077060085cbb2ee2f086e13ac1b4b0ee2467bde9c8af92c64bd9e76a9d07a882f0376c3e668698ddf13e93b82bef224,
0x4bb22be0f1a62f67d8dd796da75ddda3b22be0f4c662c49d66e65ecf34d9ca759dd8a17ebd8c84b9043107798c9bac2c63146085599b0b60f7bd3dee457c941ec19192f67ab712eb9efc2348444c40e296b1ae538cab1f9292d646445cbf5c04ca24c23a58ec9a641ede036a4bbd3915f07b06424bd9e4dcf05a5b19563f68ab033d0a1446bd82d92911712a6522c2641dac72e012ec8af9297ae013d31624dcd8977a722bfb568d3d830068b08ac768a834c370f2d1d915f2f0522c22e53e01ec8afd3c82a7836445c8a88ac77a4a898d168eafb061364276457ce20ac8055d915f6883d8309b0bd9ec1adb18c3776379d5c9e9df85f9a3bd3dee457c1ec18d044d9192f3d91a1192fd4f9c663052dabaf42e21012f13c82c6314608618b25acd1de9ef6be7a427bbae02eb10131e7bd7bace358a98ce4931723cc,
0x1e494f19ec58b5ae232159d7bbdf936721ac0d4f30ce7e48609b0a107a038ceb4cd4f7c2482addbb3ef4f7b915f07b47464bd9fb725e8ba65252c75c4971b061192d67f49e4b56e5ca422072e51291262fc9757d9f8591bf4b49cd2a4d19d3bc3c07aceb19d2b36242084bd915f4b67a422072e51291262fd2f77b915fe89040f033d8b2ce39c3a867f7c46684bf58024c4bd915f3f83cbd9eadcb93fd211039728949e0197b58fc8b8dc92c6e0ffb22bf697895415bb65edf7a7bdc8af9fc1f1967b2ec68b8c1cdd884961b9b8e849a57807843acacd5c9151891158751cb329ff6457d7d81ef251f97b3f4bb53f9172422072e5129258d33bf3c9ff58d18b08097b9d714d85ca9b2ec4bddee457d3981e3c05ecf62c232202754aaaf712929b5365d05d82dc7fde9c8af92c64bd9e859b924bc50a8a5936b2b39aa9345267b562,
0x158232cfd291a0a110b2a4306a13fa2c2102e020f3112e91d8e328d3caf404e7350e8db2922e91ff6457c5ba79048bb873b98d700ef7a722bf192f27a7fd850a4185b6e690574cfc728a1392111b65625e850ef4f7b915fcac0d10ace032f56ef8aaa2e7bfcbb1dd706f06b24331b5d27c38e320f6af7f1e242211c666fdd2b2e8eeecfabec1867d1b81ac75c62c172908f117208e76f6457c1ec184dd092f67d8f4a4f4e2403614b39c57411014610f1836ff26ddbe31bc2ffde35d67de9c8afd9e9e4160c67b4928c389306dfe4c801bb3187c63785ffbc6b88606f06b0cf31af72f10ee70ead083ceb8b317f422fdecfb22beefd3c82c196771267820053e53c7198c1143e322631f575e81bc5c45e25ee7ba4d875cb3eef722be41ddc9e9c49850d5ace898b80c762c1ac5c449d657b87190a9789de9ee9361d72cfbd3dee457cf4a9e411b2,
0x3da1a0ccc29574ab82195169334d973b93d7c4a26e4a7cbe86386ad07b3ef4e457c1ed1ac97b3d273a9a7bbafdd48f6b6c7755f8aaa2e7bf289263c82216550f11d1d717b91011da425c8dd8cd4ddc95f76609fbac939d41cf7abef5cac13735681c1c800e298e77a7b56e3def4d7d9110b90b1381669e61eb89b95810a8d322aa489b47b3def4f7b915f0799e325ef056719985d27f4a16cecb9f91cdae7e94590811429f24c271c679b3eaf83c6886b1e72fbd3dee457d5b8822325e0a4f531a0e32ec6c1ddbe1dbb234e39d23463442d319542710535d6564bfce70b20e7a9259a8777b915fdb8b7656ab1617d166847319464ef78ea2877a722bf192f27a41ce1ca518abb7bd3915f07c64bd9eb6d63b3a855bbe2aa8b9efca39763aa6031bc5fa652c70a110b264306a7da7290726edd9f7a7bdc8afd3c82e2509,
0x307376cf5c768681b882781eeffb4ae8344ca3bc3a08fdffad43ca24025f16669b7837e524fd1289199bc9bfa8b3f24a446801cbb1ac4a846a5784c248255dbe9ba92a91b0dd0f7a60d0dd4e5fcd1d5f14af7ff76a63def4f7b915f2507c659ecc5f526e28e560b1955bb23421671269260effaa9fcca5243a0f584bbd3dee457c1e4b972f67b5ce67187bf8aaa77e5135a5a863b4313531b3076331c22c6ec6e0cadfa652fd6393206b8861d712d92e83f908b825c17912ef4f7b915f63007cc5d089b09b8bd9f6371235a8fda48ca424b590b5257eac04308848181a2010021e3c81ef4955b8976457c1e4dc5f637123dab012c0d3d1491df99e3d63725de9ef7234f6ec8d232c1d54a48ff033dec8afbed7eac00f98c0da188018325228f5fbc7715f2931523a25d33038a49b7e3b84bbd3915f250797b3ece8588549b486073552,
0x3a7bdc8af83c972333929263a60d6a1bb55a65ab0389204800f7bd3dee457de090a173a5b889c64bc14ce8e009e1d2337960d976345c60e36a20845a42653e16d151090e90e21159571698a6d103a94939c2cce78977a722be0f6981336c68e8c97b3de09d3d165c7e55296d4d5e6cce3f0e956bb38ae3ad12eaebac41167d2021e27092ea9b5365d85d02dd67de9c8afa1759da60bd9e4a8588549b486073acaa94fe7fbd3915f644434199855c01e5ecf43262049d64640d365cee4f5f155428b597bd4f97d2b3bd3915f9f83e333beee69b5b24daeadcf3053cb64a78e34a893fddee457e7e5eaddf155428b5fde6b5f931c32053e9fec8afb224de7e7326e2fb1ad5389565aca7fbd3915f07b06464bc9466614a9fd3671ef2e7e4736b9fa2b85164509353e67009de4974f6adc7bde9c8af83cbc9e99763
]

private def stream9_1 : List Nat := [
0x1364f1bad677a722be75c0f9fc659e758c08cb60e45caca2d2aa6ea5124c75c68215ca9d158b991526f5702e2aceef6be0f6b99d376c1b1de470ab3bd35f69068a8ced7039f03c01053631ed16e4bbd3dee457c1f3f8c97b3c975771c6882f373e6199875326665d8f77acfc5553753bc59ad14f2ed79fec8af9536e59e449c731c31af59def4f7b7981de1da8ca0d3239851ce8853d915f24a465ecf224a2f8f8b31ac5ed642af30d2559d915fcb97a181ceb267cf359d915f1da0ab3f8e44855d915f0792e17ce58e96a156a6e9c0557caee4cda9eef6326e9beae31000ef7d5538abbd3915f13b8e95720ae932c26235a0e70f319072693cb477a6d20d1d191324ba4a5b57ddee457c1e6737a2fb3b8e129ecc2332b6d4d976360e6ed8316d4fb756923884f032eaf7f8e80ef2d4524b325d,
0x18e524639a33feef722be7185ed720a500f49fe3285976457f6b81c1e4145ed79d7777823faaa14572eb9655f9a693334570668a9cbf0bca6f3fec8af97b3c9395319d974d6a9cb20bec6ac77e9cffad214f21e0494977a722be0f3397d669e6f4e388507f3d8ccc3a9b4b32d839bb60ddc9a512d3c2737f99d0e83cad40ef113526b3a65d3b4625ef4e457f6b81c86b9138c97829c030d19d0ccda98365d8d839171e54f10991693990911526355c456edb441d2525699878b339c39e3feb486d703abe9fbd3dee457f03017983c96b3699cc3555ba8f55428e5d8ed0c95c7e4d760cd697f1bbe0cfd196efc3a9fc1162c73682652642dd3ae0b00b81795677a722bed5b4e325f973d439b5f256b0f30f409c09a066d5d915f1fa20a2f394f49cb1383577a7b5c0ef051920a380acf2ec19ceb2cf85297f96269cef,
0x48af83e7f192f67d6494fee38d105cf98e7bb9337a4664b873de9ef722be0f39c64bebbf88de4f4838cbb1d47de51ca9c77b5e72674658f2f303bcf0cf114939ef4e457dd083ed0d192f85cff8f93ac98d1c511c1b839683f5d27871de98de4799afbd3dee457e06398c82b3ca48ce8e00cb38ef2e54449efddee457ce60fdd68f55434ad412d0ccc2bf0cbb1e2cecd68a6d7cb9cf7a7bdc8affbd5381f192f6794702e731b7639f33552a3b92e2b02ef1334e4e58a498e8e5346b50b3cf9ae32e91cd4928b22448caa3ada739ef4e457d910e601e6ac5ed5fc8eec727025c5f986a24c56363ef4f7b915fc4fa672cfc7145e6e0524401a363fad231dc63ef4f7b915fcac0c73f58cb3ca48800ce8e009e38febf7b2cc5bdfbd3ded7de78142e80a164650a9368e67fb29476ee730836aab751eaa85173a,
0x30216a3062f086e7fb22bed185ef3067cf2d7de9c8afdc573a5138c829313a55c1170d68a88b48adabe99ece7b6ba56cfbd3915fb8ae74a27192f0527836874ab80ccda9071976360e16d8398d4f8e212f873a4a1b442d32b2524e70b339eb3eeaf6733fbf7a7bdafa1703e32858679fb487bdaecc5f54ac2558272dd9493073fd915f2507b5cbd7f45b762da9f40d3c157aff3586bec8af97b3c660ae2b55a20227081b5f7a7bdc8afbfebb83d852325ecf29215b06330ddafc977a7bdc8afb22464bd9ecb06506f1ef7fc66cc5f529208d5838e285efd915f7829f97fbf4ab9b89363a466a133e799feef722bebf43c45ecf7fd7719d0cae6f0118cc58d7e03142d39ab0e75ffefd915f07b4717b3f6eaa53f4a01e254a5cdc6124f0e965d8d898d09371e67fa57a1abb3397567fbd3,
0x3cc20411c2051fa36a1f93000ca2ff2af0e7b7b22be1f63a2f055a825c55af48e4a928b33e55e54edbe8d23791c01de798d3af00ec24712ec8afb2df6bf85b3c66056ab4e24401f54a93476f6457c1ec185f6771ced9ecc233a2f5365b762db06d0cf1d034f071055ebfd77074bd767de9c8afe976b21ae43e26c35192f0560c19ab820e32ec6c1c6d46d131a58b6c1f6f873a42945a6a4b0f16673873ddbde9c8afc05e7810797d9c95a699892a731b784ab02ab28d377a3b3ec8afb2203fe3252f7933e5fa554dd456f209f0bf6ec976457f6b07bc117b3fe37909c80056f20bf2166ed83682d39a41ab5ff67de9afd3da410b9e781dae0742c68a780339d73c11d67c759fbf7a722bf3f07fbcbdc72ce7d9ab9f74ddb30c29519ab83b86a7459334c6c3a0e6efc39d935cedb75f8aaa1a5b010196a1021029b5180199bf7,
0x37a722bf730567a6225a25625024c2081e723721f6468e48e0bcc8847a48807a037c32c82482973de9c8afba11782b3d961e483f0b989cee6a355218d0a928a7fefb3a5325238e6ae4bdbddc99bd23325cb9ec8afc0de3272ff9782b3d579976325c2665041a05704992ef4e457fb60f69c8c97b3c94c2ae07f433d4e6361db3899a8b41cb19d924699e1ced88f9a21aed8091090df15544844065a8
]

private def stream9 : List Nat :=
  (List.flatten [stream9_0, stream9_1]).map (decodeChunk 10 256)

private def exportData9 : List (Nat × Nat × Nat) := [
(0,0x0,0x0)
]
private def exports9 : List (Nat × (Nat × Nat)) :=
  exportData9.map fun (i, bits, signs) => (i, decodeClause 1 bits signs)

end OMA.RamseyCubeBlocks

open OMA.RamseyCubeBlocks in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro a hF hU
  have h0 : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl := by simp
  have hb0 := block_sound (depth := 10) (bits := 10) (mask := 1023) (perChunkM1 := 255) (steps := 900) (fuel := 65) (baseMask := 0x10001000100000000000000000000000000000000000a000000000000005200000000000000000000000000000000000000000000000000000000005400000000005200041de50000000000570000005400020000fffa0100000000401001ff04000000000002e179ff3a3cb16efff59dff89ff00fff3fbff3f989000d026040008a0200050140020000ff3bfe37fffbdffdfffe52fd4ffbdefe6bd8446fff2121a040414fff0c020080244000feefe3c0f80000fcff2fc8d00000ff5ffff77ff008bfff5fff9ef004ff77fef37ff00000198000c216000debcf9eef93f4802000040280c2b0035f677afefaeb00420848d971871b74208020871871bf042000000000030ffa800000000078ffec000000000780108000102004263bb51fd50fe64a4df5d091ccff7fffbfffffffe1cb964ffdaff4e0060bffbcf8fb6f7fee010000001ec) (importMask := 0x0)
    (exports := exports0) (chunks := stream0) hF hU h0 (by decide +kernel)
  have h1 := append_valid h0 hb0
  have hb1 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 83) (baseMask := 0x300030353035e0317037f037f192500560052005a005300520052005a032f00000000197219121912035a0052032400000000195219521952195a195a196400000004005219521912195a19521465005200001952a952d95a195a195bffff00040100182830bdff00000c31f1f6028338d63a69702edff5bd578d3200fff75ffcbc82000000002200889500000a020000000c7757f7f7ff9fbddfffcffffffff74e7dfbf7fffff2c20feffffffff00000000000000fc76f9c3f44bdafcefebdaf04fbefff7ff7ffff000ffff7fff3ff000ffff6fff7e000001001000610c480fffdbfeffbd7c800040420841b89803dd776ffeffab80a208200af1861970001632871c6b9f18000000000005dffec0042186187febe00004082007f00000000000024d6fdd7bc75fe1017fa971eb422f5fffffffffffe77b967ffdaff4e00679fffff9fbefffc5b98d86a83ff) (importMask := 0x3f7dffb69fddffde87fdb7dfb6ffc1bdf95fdfffba8c4eca9f1fffb7a6877cff07dc4a85d)
    (exports := exports1) (chunks := stream1) hF hU h1 (by decide +kernel)
  have h2 := append_valid h1 hb1
  have hb2 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 75) (baseMask := 0x520052000b035b0052000000000000035aa95ba95219520052000b000000001912035a1b5219520352000000000000005a1956195a191a005210240000000019521b5adb52095200021465000000001b5abb52195a095a0952fffa000000801040002fff0410dfc980f303c34acfb868900affbb1cfe227a00f7f1f58c63a5a00000000000000000000100000d000d780717779bafbac16fc0f779fff94a17fbb41d57d3425cef3f5dfbf00000202000000fdefffcbe590027cefffcbe496a4ffffff7ffff000fff73dbffff400fffb69f67f7000000000000000280c6bcfc4ef8b7c0008002000000010031475664e062b802100202d6003b970100008d61031b7000000000000000f6080046986205ef8080006180007f000000000000200380010c00b0031462df041c8582fffffffffbfe42b967ffdaff4e00e59fffc79fbeffee1318e80287ff) (importMask := 0x1ff8c676a8576b337ebedc3ffcd7d9bfffeeb67fffc6a734fb63e6315b73ff53ad502bafdfdff03ca1eed5af359a730be03bf3cd687a8703ce45023fc1e584ab37dbc50bca3cd33092445e100f)
    (exports := exports2) (chunks := stream2) hF hU h2 (by decide +kernel)
  have h3 := append_valid h2 hb2
  have hb3 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 83) (baseMask := 0x3037d195a005a006a1953005200000052005019521b53000019520000000b000003520053b9520002005203520000000019521953bb52005a195a0b5210240000b95a19520b5200521952000014650052b95219521b52005a095a0952fffc607088023020a005fc0f115e0108a5936b84051a10390ad7f834dfa0e000f7ff577df11320000400000180082012000c00000007f6de3fffbb2e9ce7ffce8dfb2ffdefe66e1040cfd96f6ceab4cefff00020200248000feffff7bfff392deffefebfd2c24ffcffffffff000fa8fffffa4f028fffffefff5b000000009000624000e798d9e6fd19700240400028d82200053676f2e9229008000ca5960061bf8008ca8879c41bf1000020000000c0d7080fe53041877dbc00fe5084107f0400010000060122fa130de89c0821469b418e21bbfffffffffffe78b967ffdaff4e00279e7fdf0ebef7e45f72c01ae7ff) (importMask := 0x1ffffff7fffffebfbf8f7cbf3bd3fb19eb67df7c26f4883ee99587b82c2d716114703155818d4c016848f0d27008051bead631716bf7577cfdf3a73fc7e39b3c0317bbf185c342f85920308a278e1a5447286e7c3e708cf8cb73fb8741143068eff3318bfe605a205)
    (exports := exports3) (chunks := stream3) hF hU h3 (by decide +kernel)
  have h4 := append_valid h3 hb3
  have hb4 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 72) (baseMask := 0x5400510352000100010002005300001952195203520953031200520352000a005200560352035200520052005600001952195200520b521b520000035200000052195219521b52005200521952106500521b521b520352035219120912ff7a0000000000000009f71710dec054000aa502c1a512400bdf500ccf113000fff345804502800000000000000000000000000000054a06853203050a926780d7990d90429282a0869fd1fe2fed31ddfff00000000000000fffffff7ff80007fffbfdffeb000e0feff9fe5f001f8ff3debf50000f4fffbff697000000000000000000d6a8b0c830370800000000000000003580706068601004020240f60a6097a240040840000b7000000000000000282ca81ea8a21cf08444600200006f0000000000000004990105001002400402040001a5ffffffffffff02b967ffdaff4e00669ffbe78eb6f7e4fffbc78c97ff) (importMask := 0xfbf8f7fef07b84e5f3f6ffdbfe56f96648ffa96b001112c2302082018567c0274ba303d20d136643eea2053bbfadbfbd6fedbbaae56c8f4e9dd5c9ba89a684148e8b0023083743b20063ac101120b15f53180764522ad5e0101a2a10401423079853099d3bf42548488403e187c3a584a104a827356700c200c100904060b024)
    (exports := exports4) (chunks := stream4) hF hU h4 (by decide +kernel)
  have h5 := append_valid h4 hb4
  have hb5 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 58) (baseMask := 0x37103510003000000530353005300000062035219120913031200520052000a0312035203560052005600520000000019521b521b531b520b5203520b520000191203521b56bb520056035219521465b9560952ab56bb5200000b520b52ff580000000000000001ff3510c28810802ba220040309508bdf12088fb92200fff0c588f2ac00000000000000000000000000000005631e652ffb048daf69cba65816fce8b00f304556fcb26caf2256fff00000000000000fffffeff638000fdfdfbffbbf020d8effeebef714818ff9bcbffe020166cfbc7fbd000000000000000000c6808e4e989fe80000000000000000394156ace10c80040e0c56b00260332140c8ac4100137000000000000000822ce84860a61dfa040e18841221ff00000000000000441d118309210040005d06010d6dffbf5dff7ff68ab967ffdaff4e00759f7bafbf95f466ff7b470e1fff) (importMask := 0x7ffffeddffddf7feffedefbd8feff840b792117127810122e5051008a01668085fe160600a2c4164c3450013215240008021154216034c2000ae49986860e782010ebf74c324a92511a000200c002cc3017e1817801400010c811106a1220083889006102d5f12101405168085e008301a1448942107110200b070808000308800c0010825cca00408273047000a281102b000c0a403)
    (exports := exports5) (chunks := stream5) hF hU h5 (by decide +kernel)
  have h6 := append_valid h5 hb5
  have hb6 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 74) (baseMask := 0x3510051035300010353035300010000b95a0352bb560b57005219520052000a1956035603560002005200000352000009521b521b5609120b12035209520000bb5603521b520b52005200521b5214651952a9560b52ab1200000b520b52ff3e0000000000000001f77514d90532483ba00004831d5c8ecf0b388f288000dff10104f911200000000000008000000000080000000b8201bef716a2eda11f6fcf3e8d26000b524dd49da8ed4f47fffff601000240000007ffbfd5ffbd000f7ffffffa6a000dbebd1cbff705018ffdfcbb7f14d37e9fac7f9d0000000002000200009250cdac771f8800000600000481000c8426ce088aa00a360294a606783760a06e0421041b30000000000000088220f2d8e0860ca80e0f008000007f00000000000000409393a4008400008c0a038400c557deefe5ffff73b967ffdaff4e0064bf73b78f95f5e6ff7fc71e95ff) (importMask := 0x3ffffffff7ffff7bfff7faffffefefc3ffe8ff7b1db2df004a8ae43c0b8e8a09bf17fcc117ba307fbe189daf61012021171c2ca90c64005ce06000124548207e05001e8302604080a111440013482002822f0a6840848001023f0a8314082011e000640c000c0301ba489680351431010100e8112e003860801428ef5b16100025424097ac1136f27c4015280110028430b801a2802000005189038498a00408395001400b481140c025c0e103)
    (exports := exports6) (chunks := stream6) hF hU h6 (by decide +kernel)
  have h7 := append_valid h6 hb6
  have hb7 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 81) (baseMask := 0xab790351ab53a953ab5b0b5b005b000009520b561b560b5601521952031a000b095ea9560856035209520052085200001952b95609531b520b7a095a0b1a1024b952035208520b521952005a00021065b95209560b52bb5219120b1a0b5affdf6820001000000003fc2010c3d0bdfb53680001fc800d6ffd861cd593ff00fee083bcdc4b60000090200000000000086000000005c3feb5f6ae4886b267eff01f3ff507072ff0dffff6739cbf94bdfff100100041a8000feffdffeffeb92d6ffdffcfffe9f8ddfffdfdfd0c22dfdffdfa85047f7ff7efffff00000000000001040066959c65711f5801100060700820003dd476a669c2a00ef0cd8f3986386aa800d600590446f00000000000000023c0a8e961a69f20100e084400087f00000801006000040990d4912700404c430ca00910ffffffffffff0eb967ffdaff4e00fffbfff7efffffe7f773cf1eddff) (importMask := 0x1fffef3fffdff3fffbe7eeede7cfbbddf402005588d9484fe10084550a1125ebd9ebe174ce44bb2804429439e09058a28a801c48083f063dc1db1497f3b05250ab40ce8a10c00115f4535c81dd6f7d0b283b83530046000802005450203083a77daac9a2080e640fd032508a3a6012711a0838401800642002308d4801295050120006253b638438490072cb7405f12bf8bc7e494c011100eb0d88420071003000001d1a500f0800bda85418c48000048a11102008a280182400004f004)
    (exports := exports7) (chunks := stream7) hF hU h7 (by decide +kernel)
  have h8 := append_valid h7 hb7
  have hb8 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 71) (baseMask := 0xb3510211b21211521352b1530053000011520002115213520252111202120000a35203520002031211520052115200001152035209530152035211120312000011521952b15203521112000000021065215213520352b352115200020000f72c0000000000000000b8400a18d000009c552189c800000a9eeb080a386a00ebe4a085a3b320000000004000001000000800010004f21603615a040b61668dec8d5115425126b008c7dd332be92000b7f00000005008000eb56d5fffff000ca56d5fffff0007cfbffde510000defeff6e000000eb56d1f7fff000000009000000000c2181c2ed43c10000000000010200021466445cc40880560898d999000685a048a44c80006c0000000000040020000080860a61920000080860020bf0000000000000000109047000200000400014400e4fffffffffffe24b9673fdaff4e00dc7878c56049ff609f73c70e96fd) (importMask := 0xffffffbfeffff3fc59eb7bfefdbdff7fffffd3ffbcf6ff7e00835e401320c2004bc2a9642315e320800004580400900010101400810042044c5155407c049280401200062b01db292101c673a00d0e7848c783bc460107c8361359f318801852402001016441919233dfe6ce2c40008200044004010006135121f84400e40000010148a10c0500108000040400020000820014800074064023000003960000001003289720d312130d4a0080c01010aa005814a101100300006040244030800260c1408d080004082110000002384d00100040a080)
    (exports := exports8) (chunks := stream8) hF hU h8 (by decide +kernel)
  have h9 := append_valid h8 hb8
  have hb9 := block_sound (depth := 10) (bits := 10) (mask := 1023) (perChunkM1 := 255) (steps := 465) (fuel := 72) (baseMask := 0x1051000110520053005311530053000013121152101213120054111203120000035202521112005613520052005200001352105611121152035203120312000000000352000202560212000200021065015200521b520252005200000000f74e0004000000200008100000007f85001c714108600000089cd008101830004be00000008400000000000000000000402000000000500001200800050357a905b90c11500280200008171202bdb19dff743000406008000a252d4bffff000884251f7fe700077f9eade4800001fe92348400001eb0640daefb000000900008000000000888020010000000000000580000100452b5c4001004600004018000004a808841400002c0000000000020000000200841020000000002861c0197000000008040000000000000100001005900000000ffffbfffffbf491146eec0ff4e00dc7818456049ef049f6bc70e9475) (importMask := 0x1fffffffffffffffffffff100160c0b8b63fdbeffe97d58afb4ffffbb62fca53091ce200020000000042000b01b843800020000000044000801000100016008140000c044003a10e4082a0400040040b818e20200144030000863448a380240001014400000190140008004020000000400080000000802040028000044012010000001000380000200000010048800c294c1480000404000000001000000000010000200010031400020000000084001212310c020084c0101000004010a5811003200111400000048003c00000040000000090100000000841001004002008)
    (exports := exports9) (chunks := stream9) hF hU h9 (by decide +kernel)
  obtain ⟨_, ⟨v, hv⟩⟩ := hb9 (0, 0) (by decide +kernel)
  simpa using hv
