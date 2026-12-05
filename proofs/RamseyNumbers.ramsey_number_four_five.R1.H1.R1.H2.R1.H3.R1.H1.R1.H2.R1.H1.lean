import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1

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

private def decodeExport : Nat → Nat → Nat → Nat × Nat → Nat × Nat
  | 0, _, _, result => result
  | fuel + 1, data, prev, result =>
      if data == 0 then result else
        let zeros := Nat.log2 (data ^^^ (data - 1))
        let high := 1 <<< zeros
        let word := high ||| ((data >>> (zeros + 1)) &&& (high - 1))
        let pos := prev + (word >>> 1)
        let flag := 1 <<< (pos - 1)
        let result' := if (word &&& 1) == 0 then (result.1 ||| flag, result.2)
          else (result.1, result.2 ||| flag)
        decodeExport fuel (data >>> (2 * zeros + 1)) pos result'
private def tokenTable : Nat := 0x92a8180040001800900e180082f7180080981800a1071800a042180090ce1800a051180040001800904a18009039180090251800837d1800909a180080041800a01a18004000180093001800a0c71800a0ac1800837e1800a0bc18009056180090361800400018009027180090111800808518008319180093011800906c1800a0af180040001800903b180080171800a0aa1800904818008369180080031800a04c180040001800800518009058180080901800a0c2180090161800901918009009180040001800808d1800a0c41800a08f1800831e18008089180080941800a1d318004000180080061800901d180090101800a2541800907c1800905f1800a05218004000180090471800a0dc1800a0401800902a1800901c1800905a180090821800400018008002180082fc1800908a1800807f1800a1e91800809518009074180040001800a0541800831a180090081800a0731800a0b8180090441800900a180040001800907b1800902f1800900c1800836a180082b0180082ee1800a015180040001800903e180080911800a024180090141800a0e51800904f1800902b180040001800a0c6180082a7180090971800809918009034180082ef180092811800400018009081180090771800908b1800a24618009035180090371800a0d71800400018008084180090261800808c180082b11800831d1800904118009038180040001800a115180082f7180080981800a1a01800a10a180090311800a022180040001800900f18009033180092f61800837d1800a16c180080041800908018004000180090231800903f1800a0591800837e1800a17f180093951800a394180040001800a0a11800907518008085180083191800a196180090131800a021180040001800900d18008017180090291800907d18008369180080031800a0a718004000180080051800904b180080901800a1101800903a1800909d1800a01f180040001800808d180090121800a0571800831e18008089180080941800902c18004000180080061800901e1800a053180090871800a0e9180090641800a070180040001800a0621800900b1800902e1800903c1800a0d1180090451800907a1800400018008002180082fc1800a06a1800807f1800a117180080951800a1d018004000180090881800831a180090861800a0651800928218009096180090011800400018009007180090d31800a09c1800836a180082b0180082ee1800a01b180040001800a0a5180080911800a0da1800904d1800a13d180090321800a066180040001800a340180082a7180090301800809918009028180082ef1800a046180040001800a0ca180092f81800a0d5180090791800a0bb180090601800a0491800400018008084180090921800808c180082b11800831d180090d2180092a8180040001800900e180082f7180080981800a05d1800a1cf180090ce1800a06b180040001800904a18009039180090251800837d1800909a180080041800a07218004000180093001800a15a1800a0671800837e1800a0dd18009056180090361800400018009027180090111800808518008319180093011800906c1800a09b180040001800903b180080171800a0551800904818008369180080031800a02d180040001800800518009058180080901800a0c0180090161800901918009009180040001800808d1800a1f21800a0631800831e18008089180080941800a15418004000180080061800901d180090101800a0fe1800907c1800905f1800a03d18004000180090471800a06d1800a05b1800902a1800901c1800905a180090821800400018008002180082fc1800908a1800807f1800a1381800809518009074180040001800a0be1800831a180090081800a09f1800a0b0180090441800900a180040001800907b1800902f1800900c1800836a180082b0180082ee1800a13a180040001800903e180080911800a078180090141800a1051800904f1800902b180040001800a0a9180082a7180090971800809918009034180082ef180092811800400018009081180090771800908b1800a19018009035180090371800a2861800400018008084180090261800808c180082b11800831d1800904118009038180040001800a0b9180082f7180080981800a13f1800a0b3180090311800a093180040001800900f18009033180092f61800837d1800a173180080041800908018004000180090231800903f1800a0ad1800837e1800a069180093951800a018180040001800a0e21800907518008085180083191800a153180090131800a043180040001800900d18008017180090291800907d18008369180080031800a05c18004000180080051800904b180080901800a18f1800903a1800909d1800a04e180040001800808d180090121800a0611800831e18008089180080941800902c18004000180080061800901e1800a0b2180090871800a100180090641800a08e180040001800a0cf1800900b1800902e1800903c1800a0bd180090451800907a1800400018008002180082fc1800a05e1800807f1800a185180080951800a02018004000180090881800831a180090861800a0a61800928218009096180090011800400018009007180090d31800a0c31800836a180082b0180082ee1800a09e180040001800a07e180080911800a0831800904d1800a182180090321800a076180040001800a06f180082a7180090301800809918009028180082ef1800a071180040001800a0b7180092f81800a068180090791800a06e180090601800a0501800400018008084180090921800808c180082b11800831d180090d21800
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
0x4d48246792e1ebcf899190c11aa1a70d80a81c247f4d28d88d90954035324fe648c0d9047412d430527c65af8660e6f3c4402d4305b165afa7ee97f9390660e6f3c43fed43056664d96bfdf8ae1f11ff1231f31253a6469fc5a005f687a2b35e7c7e96a4c44ac8247b5e91e418234e3e2d00c2e710801a860b6326cb5f4fdd2ff2720cc1cde7b47887fdaccd8a7ee92722791a0d40cb1b5333a48c7cccc925596280e9919af1c47b20123466749e992343e6d36600fae6b91a1b535e7fd9749311a727fe98b25666752b91c5d0d48d2a464e44f2344c8cb1231f16a182f4bccc99b51b22562a07e0789aaa4a98a94a90a70450451aa3ca40785bd2a8f1d66a182b29f33327c5833aad4305653ac3aa3a8c19d46a001ff489cef5f313c4a7d50029c7e9f97d391ff973c21ff458953f5d00953d391ff973fa3fa,
0x1ff0070f378402d43059365afbb38e16319ff6c5df6d795a9c1ae011b0254256344f4e57a305959ac1af0d877e70995ea182d8f09ff329f12eff6804e99193711f47d4e002361eca1e6846b03f03f43fc5d83fdb7a99f77ea71bd28c11a549cd60d786c3bf3848fea182c7e4d96beff0cc9f10081c372792d308a00d7f5d310f6a265319650036a4ad00b50c15951091793729e93519e7a94e3ea71cf899a32a51b35ebdfc7f4d7f5c6c0e4952b6cb14038834635cd1b4d88d93d7548d430525c5209365afbad6b837640232c6c467c958a81ed29c6a182b2d7cca8c602f6498429068d87c4d8947b50c149e9965af91f22173d928bc6101794f7a550041211e3e4b8305cf23e8fea8008f2725c358e78d81af1c277f1fd430565afa601ff74abbfdc7dd32326a23e1824c8354648d80c699c153fed4025007f88f27,
0x2196c2b6763d593491b2bcaf50c16fb9365afd5c5e25fe199bc3745513b0795b1fc9c4e91c11f624ffb3f0092362750c1596be981ccba6467c4304aa57dd5c591611c11f624d10ff891b3f344db123823e5daa96f33c3d28ff28008e5156455254ce7a0912e733a7c43044644619fab26a1829a61b649b2d7cef91d370fdb061663061017aa96a18292c32f3d37306168b0a99b1fab11cd40ef18237222c89cc787246e6799d244bec9f1fdab11cd40ef18237222ce7a01692513c97cca091f35f6498c2239a21bd73f99d43053543509365af946af4c83023f464e38c67c5b7dbac473fe350609df319b944cd1350c14f88cfd092649b2e564944f4c9183acff9d9e7e0d4832bd74c8f2b24c40253835c023607fc6898975c4c8f8951af2bd4021829135835e1441b0efcd9900b64f2269523b7d91f3ac47,
0x18356e57030ee798e3242f308308d430aa14c58c8992ae1a860b13f4b298e19b26eaddafadafa92ec56adcf99fef92f13c7a4d0b4939f8cb1b37ae0136a74c8c9bb2bdcaf126844f6ba78c148ab512147dd32335835eefc1bb2ce10d70d7009a712a44f13a860b57178711d5b0d2a4d96be49b2cd4a4649cad4013847f8660e6f2aa56ad4305bee4d96bf5717c9c388eac845931c4d4816b832aa764df9f866549116491f18448c2f5486137a4e6f5cd0b50c171326cb5f91c7eae2f938756456e22c98e26a40b5c1bb24933e34235cf68f6353c4e93dac9395b15a8920133e56ed43059365afbb256d830b3183080bd5b350c1559996be199bc3744e56adf4c449b159b50c154e196be6be25ae9eacc01cfab455a2b12a12b2d7d298989d3fe568d4305242afd5c5ab21ff0c79f86e4dc620ff566d,
0x6f0a9572d545b83adab514a1606ef0f9cd2c66a182c64c89150bd6aa2dc125f5b56a3c02942c087d62b50c156189624d94c7192a1c8b0570b50bd5b9374649aa8b4f64bea4ee96236df83458586d430557c5822329365258e798e324ae11614382f56e4dd6a8c9355169ec97d49dd2c26a182d1d82999365af91912e73d600c708e89c992adde9cac978cd9370de2d499c3347586e87942aa566a8718a1582dfd99e4bc478ff580d43053cc5aa4d94d50e31bf91cfd85ab46580299cafda860b6fc7c1b295622ac14c9bc972c32aef4fec8e95f350c163f7d92132ba647e727b055c9130c702ac957800a7477f659b32bd6a182b2a6e2bc67e4983643809d0af1a860a89926b52aa44cd4305518655764a42bfd6ad4518af1a4309d1ec9e66a8aeda0b360e6f2aa574db7e3e0ccc15cb50c155b24d96bf5656c4a88acb5,
0x3ca28435491c848e322fd51e5983542861de286d2cc2d0a1ca1350c17833fc5ebb9365afa443ae5e8ff2fc87e67284598618ec7a0f28dd0af07da2fd51e4ce354f6566350c1526abebf9ce2cb6ab517a4cf0f97b1607de5e9a5e85a1f78f416028f0ef1aa17a6bae4fbde5a0ebea182c0782bcd7ce8965350c1545a4d96bfc121c8bd221349847a0660f28b40e4884964b55e9af86fb57ad430557a584936560a65471640ce2df8f8332450a37d0ff7f46c32f684c463e4f147fd9572bd6f9f964b8b21a860ab0c4b126cbcb338584d430557aa3b2d8ac23a647e755226e57227e7d826384c0c958cf4ac7055629154a45aab528b2bd68299823d2d563b50c16336533cf5512cad3716202a64417a8a26f5e6b19aaeca30b11a0ab084f25ce5ac4304d0b3e4bcfff4ac65bf1f068a9571bd61350c1544a4d96be638c958a,
0x13b6862f8bf50c1632e991aa91eacab1995a6e2c4054c89150bd6b011e648a21a43899fa25345bc33f474d365ca6886b50c1602bcf064ebe748870879d10afd25c901d430529e5983549365af9d60c87b279471caa8ab1bc1ba10c7a50e1458868798973b21e6d4305e5f9c9da4d96bfa129e8bcc616a3e4afc990700df9de718794a11f2d19851e29ed430537854a924c7c9651221219d79ff151f2d4305a3a1749b29432444cef7c3e86ca3092c760ff6be97b5c9d9200a78b3b4395a432702640f578c640d987cb4162f37854bd07c9d7490bdcc6552bc2842c4a1e972ce8bf50c141f8ca4432af2b29012865184905abe723bdcc703619971661683fc2f2c62bacad3587c87bbe271c3e5a871942e5142860bd22121a5538e974ac2dca1cbd350c1423bb9a75f39c286d430507e32afc8a99132ad42f5144de8bd239d7286611e8198,
0x32d7c926cd658a01e71c208ec2ff3f2376c1f2ccd90a36469d1dfd966cc3e5a860b4793e88f91c71921bc3f5ae0d1f11da27e72768bca7ba3a32c013683623664ace3b50d921b8776f31ce5f9c9d8a7a2f19600aa41b41b32563e5a860bd1afdbf1f06ae48ac8cde1f8cb005520d9847efcf3ba3a860b26cb5f4d611cf28f22af554d503fd4305e8c9b2d7d921b98e18c72fceb527629e8bc65802a906cc238a82567b5d1d430538035465af87e779e445fa860a3e4a24cb5f31ce8c5e5a053c5e832c0157e5483660a88fdf9e774750c141f8c9aa3297626e3fccd8de9b8b526774a794a191d553942f4d430523c3d64d96be420304a13ca2ecd430507e324f04e4cbe956ecad370cd85a8de99dd29e51671aa2ab23a84e50b436af3ecdd0b3b4e30d5064084348e33e3cd339090450a0bb13321038c4cf50990ca551e6d,
0x1cbf3c5e37ca0023d5e7944a5a860a458ca4f6b31c33664ab323412748fa3a860ac14cb2d7fa2d7c2458ac8ae9cbf392553e4a01249b324059679cc93182a45ad3fa860a4a37d17b2d7cd994005a0473c825d430559e8bd96be79028c37da3d8df1b912ea182f455d24d96beac84a4b381fe0d5e0949287b4283505003ca19059e22ce5f4750c15d323f3b298e1163255e15e350c14949399797e933625d43052768bd96be4a28cb3c7904bac2239b92cf6a18292849b2d7f97e74e22768bd0a094fb1b04803c859cd554518d5166b5478da8d98d5094976474acd410a350c1402851275f25225051ce5f9c9d892b4249366480140b2cf70e123b889c528d1131296a182a1449b2d7d936f31c318e5f9d6a4ec495a1cfc926cc900281659ee1c21ec3fd4688887a923b152847bd0a358447376480d43051f224a,
0x24d96c35ae0d8584d22123897594d6cb7213d43059365af99b0667b59b9ae6cc7a165b24f70a905189ed67185306edc2b0a3c8508c2e9110f56d4a30ec1ef376d11d52120187d737a61d5a484c4734a48061f5cdea13d4305376afd5e71909a3b1ee427a860a6955fb2cf70f623b35cdd8ddb50c164d239223824b94c14c69130fb10917123b6a182916745949ed783572b0e46acc49dd1d4305252a3c9b2d7f856830e4d48ed09e5ad32c6794ff4282ce5a4354252d11ceb140169b542aa9ca2d26a182ad155c9b287f833364767fa3b6a182ad02d13287eb5c198e19b289325599439458975a0d43059b3786eca8a95c60d3731c5a2d4305e5f9c9b1639365afbfd6701cde1b99115c215374c82a41823ca42850aaa728b41a860b178df16749b2d7d400f284759cd43055642482469365afe1f3f5740ff07d1,
0x60e9f3144dc2d02f43cc6606f0fa894b4e3b2b3d612ff27225ed0c27b7dc7e9fe724c08ea182f464d96bf17c97592313570c249c822b4c32c718a90350958ae1ed1b703ad559ac3e8ea182ad349b2d7cf2a734285004d635059a5aad21e4445fe6f32808ea1829212c332d8f0d1c96161096b972351231c64a8712e33844be9598cd8dfd11964ce4d0206e8ea18283f1954c2f4326652ce0bcf28fdbdfa3a860aaf4cb57174f92974465b86133e0476cac9a9ff6199b60e9fd4305936546a338b7a3b6a182f2fcec2a9126cb5f58c9b0e31fe958ae5867b4b53e0d36636af5ce3350c166c1cde1ba673299128715c1ae3f017a4b1f00ed427a860aac849048d5fc3e7e49574e8f2fce6f4c2c2c26b57f9ec1ae439c2747458acb36a37ad3ec73554d6073d430565af99518c05ec93d64e4168f5ce3185d4305242,
0xb0c4d44604b54f5d95c2b72b825d7aee25a4434bcdbf63e48509f7f3ead44aca2de9e8ea182d3f26cbd1ab25d5d64094ac4908912fb848e142e01384efd002466716fc7c1a751f92574fea1828e149b2d7cd59373d986c60ade7a0385a860a31436526cb5f3ca4281c23841c2d252bee3e4854f8499e9f9296d1c948faa1267a7e4714f252d430525a58693659199c1f56a18292e329292c22c312d18e324fab2b26a2727fa249f094b50c141f8caa622c328c52d4f290a0fa8f81ffe9379354d56294592915a8fab4b39690d50fab50c14d1196beff3c81ccf8350c14d0a4d955f1608ce094b7a2996092945f25d64e49fc27a3a860a11a3c9b2d8f0ac81934270925c25234488bfc9e0ce3438f832ae252d430565336b0f06689a4787ad3cc9b50c14eb24d96be794790b345a1a860b366f0dd94c9115344,
0x4cccaff2b656a0bd374b63f24acb89ce24875e5a857ca3476dc0d2e5a8920a93f2d84c2ead44cd233ea242d092b7a52d92e952cbdc4b48fab577fb260518f4faee296c5a4cb9f56844c9ac617d4305a7e4d96be87f46df170b9f572fce4c48bceb7671f061717454de1fb0b0bdf8ae1ec74750c148d9949e8b98f830b572454708de1fd864a54f759391f56a182eaa4cd26caff2b656a3d62f87516f4b0b0bdf8ae1ec1296c26464cc64c385a860ad7c326cb5f23423644275f2fcec95647670665c9bc5c3f61617bf15c3d885f50c148c1949ed68acb218345cb7ea182d592eae4604a926cab208acb5c1f44ce0c72c5936f34250ea5f530b9e69e4ac4d4ffe8ea1b2632b445706890b85eadcff1f82d42fa4e483c671fab4e17d43059365afa6e0c51e51f042fae991ab55bfdfcfa8b12b7a6dfa8719,
0xfd0f626d1bcb38f10f2aa3a3f4cc8fd6a18296832a8026d0f60f66a182a2249b29921bd6a3d2474c19aa3221605f5138a5e1df6a6a3a5d0600b4032c3f4718b51a860b26ca9c49b49c07dad06a182c67f6ca5006486f49051af4a5612fa92ea4a2409756a18297f819eebe80c8112fced62b50c141f8cbfd94a032b4da2ce1983ca50011cf10a26f35638251a1e0c0cf681080d2fceca03496097132af5b0923c3263d49f354e457a51057c919372a667d39350c164d4711a8c91032ae7cde920af9a860bfb936554c919922351be132d04da4e21b042836657ad26058ef4aa66a18283f198cc96196133344da0bc6c0661390d890a0640553d09135c4e4d6be1bed2db50c1632460ca4f6b45645a43d6409516a8b85b3ea2445dfec97bd28ed0bd3dfe6486f4acb5d0a90b0a18fab50c152da4d2f25540a482566a18283f19,
0xcd81cde9ba151402880ce60007b2e524840b059f280dfd92f13d32500a1c501a860a64c479264f2b825ecfa156a182d46fb650892147c930941839f91e7ea98a3066851c17a5125a5c6a3aa940b2e51c51da860a0fc66c68eca9c8af5513263d48f06f136a13500350144e94b40f3937f64ae2a3a860b578ab26cb5f3ca35618284f50c16335184c1cde648ff25efd9392884d4c01020ba2e36be2b51d2fc408d2da2e803cba37afc0a4d180697e18014317e6a182c26ca4bd61fed6a4e4a21351bc1ec4da4e041afd4a18b68c00afb5f1584f49232c718379a860be97f8fd49b2fed992ae5aa566ffa92ea50e9ac268f89b49c437909ea182c9b2a552512065549066750c177fb5e4d94b012a8e3bfea15216143175693913c4d47eb50c141f8c93d328b0caa1cb558a2ea51019d022a3f9bfcba0c00b8ad7b8e2b35,
0x1432ca32a1719b7a585d05075ac6c3fb0c93e961584e3a860b19849931ea478cb8727b59c73f1190616cce32b91a6e26d0362a9e66f023d430520c936532446a57c379c728816826d28f1066a182e57236551826e4da84ca78d41443d920c37820cd43055129365338cae469b8a304dcaec5eda860a450500ae84a0cb5f11c8cc08c6946193512dc5a2828919b21c52ccd3d2878db92e5bc23d430528e654a256af595e518501a860b191c2652b645c45a43c2f8b96d5a9238a03154b05dd2e51907a1a1640ce712f638edc502968501a7d496d51e5f9d5eaa3a860b19a8b296cce1448a011409308b090a3e1137d2f3f9ae7e1323474334f49492510ce51c0796f54755a90610f3d6525a860b47b16528084c8cf523ccad3693721306cf3378280d430528057a657ffa4f523c1bc9a93d3689e213198500280d430565,
0xa3c831a860b8765460d09c543b534b9460f21c62a40f67aea182b2a6d2703a671d430507e33356543c8d91711689ed65b7595b26e17c5ce2b4dfb46047656629e4da4ec3d415c9aea18292532e1d168938faa224c9a150ed4d2f8a9467ace3a714184203d66b35d43054185a69365af91e1ea63437879478c59c39c26790a000e9b8cc19a2387a508350c162d0638569a4d96be32ca00718958a81e81ed7ae01075a9b7586acc831a860ab4d26cb5f3c63ca31a2ce3ed92ff3c832437a0c6a18292611649b2e1f924f57424e38a0c15516e9666c669e938e9f5445061051058a1906350c1506197d6a94a2418d4305c5546196d7418ebc929447183c8831a860a80526cb5f3c63ca2ce418d430540865b5f85b5f50c14a01971556a20c4a225ca194390533fd7a481f56a182a0b21a32d7cea3539820cd4305512,
0x2802670aa2d07042aea1828cc0db49b29ab1b648edf9fb37fa860a23651dc45a2721bc11ea1829145cccffdd5d16143a4d949796aacd5143e97d497d16a20d1f90ce3c907fde5b4b838c5487f8f75a63b9a860a37832d264d4718a90ff4ac5413d2a3a860a5a126cb5f5004da156af84cd59370db0f28b62a00936ef49c112f3a6a203d9faa032040ee08f50c163351658b9af2fce6689b85e6454b11a2d3ac6f9d9618b92f7e6f535d4305af9e71ec1ae4ba860a23afa3220c2362d30df14f0053b0f3bbf11e88f0e4a7ab088f4146f8943f8cd6b1147025d46424a4ca0c6a1828f649af9eb6c628c7aec5e37df15001bed59c1ec929e09d828c23d430511cd594f5a3aed16a6ba860a0fc648b0931949ed787e4e7e8b449c56cae887a2e45cf52dfa55990607b61b2cf38f60d73d75520e307b1ef46fa2f,
0x6f3b19356a182a7fa16526a4c95916e2e4a4d5a860bdfd975fd8d4793fd43054fd949a8ac8b7172526ad43059365b0d1816ac1252aaa5a7fa860b1925022c1dc7893daff54fcae113959a9649c660b51ee162b2cdb940068077350c141f8c9353295b22e05e5b8b8f777f65a8028f08fb1a7fa860a0fc6582016524ef4b099a1e805e798958ba1bc1356a18283f1965336b0cb6b51ec1ee2b8468efecb0bf79500d8c47fd7494608473521eedd0a3f13261e014e81ecd430565afa6d7c4d41400608518f207734cfb99375cf50c15bf654da6ff49091498236da6cc6c495f7e493684fe468002aea182df726cb5f84cd40608f20f28fb6ff50c16324884b8cb62230737a6e648df8aa8b44e59588f50c17f667c992f15c2b3545fe4604d54f15750c164d96be9b4dfa2d0fd7a4b38553cae95bfd,
0x8e0ca408b5c3ccc0b50b693c948079c16a18283f19759283c6d32fa44e2b826e0be96660b51eeeff79d8cbeb44718235234ab2ed3d43058c93510232d969fa6705e6f2b633460e1f492d44a220c28e19c0f2de2fad20243c4387d4b5350c14d71b000c9b2d7cf51d92b68b9356a1829c41bc49d7c558f4081350c1595368fb84c608d4077350c14771441951689a8f550e44e19f0240827e5d254488b0b64f3304682785ae1e3589e581d430577d8594cd02fa596a77fb19e61021026a18292b2d7e2e79c7743f05a9a860a0107e327ccc165278a4b099a1e805e798958ba1bc1e73c6966487aea18293532a8726d1f6408804239b11bc0a21356a182c9b2d7cf28f20fb3ef58299278a4ace13b445ac8e09ab50c141f8cbad947739666837c17b09353c51a8c911893fa5804f3877350c149a81f44ea5a341982d497bf,
0x32a7e66817a106a1828365b3305aa0c526224ec3d8835a6dc3404f08f4bb418d4305402652d8368b84080140ed053301ee5aa016a182c9b299c19b3fc1bd43058c89de24ecca66867064817d2e2e9f929e7a860aca9b47dad3427ce4783b8dfea18283f19c0c7d2dafb2426584f9f3e79b7e9b46f84cc90d41e2305ec9bc1e56a781d4021829135c358f728836799c31a909cf3d43052fa4026525443d17115a925b5a9290125825d6a500b50c141f8c805824087a0cbdfd9787ea7b19b105e6694954c4022dad54494280fd6d2890f080900b50c153b9459947d08340e41e4a254a016a18283f1913bc594950cd0ce0021796cf40f30f385d0beb50c163316cb810737a6e89c66949e5a29116305acac0ad9d781d4305c0b2c27ce478d63b85f48b519a885244f699c12870ce86841882d07e0750c1402c1,
0x1026a62c5dfd97b19b21b705e2ac6b10d95b0d616a2c725116d4480f65d078f9b50c141b7fc9b2d7cb6660b525162b2cd90db8d7edcf40d321b46247c1ac3e6d43052d0654da3ed3ff3c247708f13fd41259025c1dc1391911851d3fd6fcf3f3c248f13fe944718234a3cf50c149a994f98cd2330bd3f4ff50c163349139c132aedd69f85e56cc12d458e4a22da8901e33b2e5bc7cda860aa20ca7048b4705a860abb75c9b2a3d15b304f5d430540e93659189cce0ce8b63d84d5a79ad31e7a860a4d4ca79f2ccd02f3d47b0b74b57e2622b2d09e7a8409f9f31eba860a4acb5f8b9ee1e746e012b21ecd4322823623c3d58299a38367996c9007b22279ea18283f1927b2a0d72c9d9080cd1d64d479c5ba5bb2afc4d5a860a79b2a070b15968406c94941a36e1a02785dac716a16d2892906703d972de41ad4305276,
0x350c151c195828b479e9e6830dfa7f0926c26e13b7fa9fad327fa4b04b427418d4305a3aed9516904b50c141f8ca7fcb46626c0bcbe8573bf3e6a599222af15a9ed48e959a927fa860a4acb5f5a9e71ee587eb8b4444e48f9b50c16be799b19eb0b417d6a18297d49d7cb69f91b0cb51d5211a1e22733c58e2f399b41ed1ae9fea7e4f4ff50c148a3841b6526c45c13d1c9b8beb50c153f932765dbad1a11a9e29fe82d244e8046602c565ad4d910613fd3cd3f2fae94f9bcf0923c1829135c34a289e7a824834a90b203045134c3e6d430507e327cccbe78497d11e67ce08cd09502f009e61021e80ba17d6a182d24e09957684087a2e22b16d6aa304a404705a860ac100b2aa610216cb514492880f65d07908350689e7ccb207cda460af5471391920d6a18283f192fa27e7c9719497a927cc704bb54a3d0,
0xc18333ba326a2d0cf1ff3a2d6a18283f1919d97ce8fe599a1c130a1016d0b0ca8ce96a7745200fae6b9593b27b51bce66f88b5a860a6f04089cd26cb5f33c3d07fce757a56ec9ea1b326582ada221ca10e0f42471461092296a182a5732a536a47929728c444d0be96644859a860aa2865d26cb5f5a99e22f1dd32c1009251e82731bc127923dd5f1d8f41ea1ca20a10e10914821568299812ad50837bf37a382d43054fd96be78c7d99a688eb3ca009fea182a3932e7e8c0361a860aa28ca43c9bcdfea182a3f28c499dd4709a1d77bd3285d81d430522c24c65cfd3c941af3b99b13216f3f47e19f50c164d96be634604c99ae06c785049bf0737a6e648668f1a4f2c6c0ae14390611a1d65b51051219e6ba860a79a7ecba11982604da4ee7f9ae70499dd28d868d80cc2670cc6a18294f3ae4d95368ad95f93f,
0x2660c90f56a1829c1309264d96bec100a647a0de092b939f8f655581140a59c419d3fd469d35144a66b1e42a2506f8ed4f50a4083c0ee873e5443d1a860b7b9fe632675c91c579f7ba7b812a46bc0ea182c9b2bb28845647924ea6492b939fe04a933f81dbec9082296c4fcfac80ce4a0ae877609320cfa860b1dc5c9b2f9e123391612619328713daf0e4a0570776bcc8ac326e5ae7e87ea69748e28c83fd659097db58ef50c150aa4d96bea1c48d87e4a351ddafb0d6ae9f2ccd0e09847b4202d9913b2498efd735ce50f505a23bd43054e637893afc767a0729578d41ea22210e0f4247146109477a860a45926cb5f27b599b16d1a33f43c993534ba4720a7ad2fa63d7ed4a69263f54e074c7a8f194004774f50c15168676547f2cc60cd16a704c24a5b32242a4526b00a212156a1696644645a860b26cb5f,
0x15ffd51e4247732433aa58f6596a00510879341014e69607a03f0425a860b878064ebea307a044939a8e1446a182a8d49b2d7d182c300b056a7a048c5b21286e7334a378b2c84b50ecec7d2d45139a633fdeea528c48e2bc2121f637c212d47e25c3c91b50c17f59365af9dcce8940c90ce297171ecb2d522733703daedff5d430526447493af804b67a079c70565e1ea908fd39bc4943f5d4305a489f96ca4584f6bcf927305171180b6773302665abaf02529582015a617f7e5f51dea182c9b2a714e70d9a860750c14678ee4d9592166304931c5af9d1fcb334382c09237273fc38f649055477fd5aca9141a96511c28f220852fa928448e19f50c15d32ff6aca94c5103c8511a860bfabbe484ca548544a0d565ba5a9d14c28a29e6d776a81c2cbe3c9a9410fd750c149e3d4cb4b51474f851e4410414a5ff5d4f647e,
0x3d0410d21818211cd4103b50c14fb65af9e310c692860703a860b4913c9b2ef3699092071dfbf3382502fa2dbaccc16a5285e560c1c3d63b79d4305474264652dd8648cb5212dde4ef81250de750c154689911d196bec12d85a70586b1cb55169fc888139ed3c90d0bc0860868d5b791823d4de750c163b33493656121222c47a081dcc90cea963d965f7ea005f451017a21477a860b26cb5fb0d6a5205b4104607650aa733d03da35d0435520e52cb8dcdf90ab50c16ce01609ca57cf412b9ccbe90a9cc6f8821aa906f1659ca6a182d5f275f3d437c21c29a48e1f62e22e47bcdf350c152ba4d9529883a5d238b807d8df36f73140429ad43052565162b2fbf3642fa29043d18110880b4217a5828c1580fc1969cc521a860a0160e1e48d26cb5f3d05181e8d4e732242020bcf51238ef9398870a4350c149ed79f9365,
0x49d7cf50f6aaf444d4305228ab22c4e693afcd51e7a1579be1ea0d01be69bf1ca1a978d0d350c1696ca8408d1dfe1e5f488417a156a182bbe4f6b25846665a5a0123419877f87ad4be90f0bf524054b9d124c2176ece8b48b1ad0aa124d8272cab4cb2b50a986d313a156a18296532a3313652c1b8b928b177f659b217d1f405e4a0d79dd1a30f43c8092f9260bf42ad43059cd0424ebe7b46b9f46a182d244e59526ca77336212b0cb6795aa0115c14bdf85e5f4595a860b5716d649089d26caeb3c9bcce0848b6ae4acc8046608d1dfad70f2fa294ac02f2cad40e22cf3f2ccd379d43058ee4d97cf0922c27b5a0767f793e8b4c60847789a512819c240724b60143c7e07912c9058b28a1a8728a8ef7f53e8919dc848fa350c149424d96be6486786714b1ec8bf7f6597d20805e6bfb27d07b5a99f46a1829b149d7e73,
0x1651271656a182e7c9326c1009271ca2220ae10fdb96559787aeec79fe1dd1e0da147296448a30855a8fca354b74d450ff350c148a0474449ceac926d126ca358773ee51a47ea5a8a5ee7f988e824b1460e71012ee590bbea1829c41bc49d7e2239c888a3541b1ee9a8a52d330f70780888ec0eb8a38b2b50c147429e5755f51442a661ee1ec0f01111d80bf1d720683dbdcfe2fc75d2a8e868e70e85067f839da860a9f1262fc9fc2fdb1dc7c90afb4b6f3c273fbc9650c1489ae147dcdf2cb35e139c312a0063bd43052ca93652123b92819c16d080cc2cb5a9be2221afdba751a6436595a6c4695ec9be6a182bc44f26cb5f25033833a2542dc5c023d89d565c37a99b11a61ea76e595a4303046ac6a051de750c17798b93658ed139438b2bce8fe5b09d121519719d2d4ee6f8a0086965c77a860a889275f35cf40df27337cd4305,
0x2c5659b21f434ba864ad296da5d4305648598b49b1ed28b15966c8889dbce67dc399a860b1dc9d7d110f68d4a1b69750c14d721ce20de24d96bf11ede733ee1e449619ee342e1f451c3e7491dea182def765b526cb5f39639afbc67d430546419d963b6485924c70c63968ff3ad63f16668c2bb9502830a30ae1ae438d61ca15122476eeb6948f8e230f5df50c1473a2326cb5f4522ca51ae148348e87cb8bef97d3ea76398d2a7e34ba860a5fed64cb712392235b2cad430577cde8887a926caa0028d659ee21a52cee67428da4f6b5dd0abf358cee594a0086965aefa8888a4340595a792ca248b177f65e1e6c8889db9ae438d62ee49cbbea182a1721132d2ff9a4b7e7a860ae9c9b2d7f8520d23914a1fdd9714bff7a2969d77de51c5848a5a860a7993af9651ca1a91af0d9ed1656a22124570d721c6b3b7,
0x1bf79dd3658c647c6c45b35d8f3f01c8334d37835237ef19bf6aa421a596691a860a669275ff3ba4634c22a023e2d9aec79ed0e419a68fa15521a280596669a860b39a2249d7cd73d02aad43059b27b5b4a6688a016648d79550c11ab1a8145a5d430547c9b2d7caa860a44d41320a223b263eb20484648e918f3e7735e2d9301fa31e390669a860a43126cb5f379e31e516755fa99dcd491521b2aad43059b695140b61664889cd79df3e4c8014e84ceb2da5d43059b47b2d7da58fac812118367ceee9260256c3c0254071030522d2ea182cdc5da6cb5f1cc697ce60c77749501365966f8889db8d01aeae899d39859f734ba860a6917ad7cd71683d42a0d4305e5c4ebe62c988c935d30873350c147326d1387d196beeb695372b0009ca1e84e6d2eb4a62cd2ea182c9b1e5545b25162b2cd911106807d35a5,
0x87a4a1067690fed50ca3bd430551a9365fdf0a41a472420fb204b9073b50c14de8c926cbe7e58a30ae1ae439ca76e340d29dccea9639c9d05544d08d4510d2ea1b242ca524c468e70c710a3029043c6d13991221d0e76a182b4a554ef97d49b29e80e7214947410f460202cfa581d134bb47468246cf8e86a182a8a2732334990e67d2394687da637b2bc1ced436487616d2924dea8e39c7f99ffdfe6530e9f0a419012421727ded2ea1829143be7927cd51909326caa34b21e7a3b0bac5191f86b296a283a13fdee62a2c90892c57839d2a9011641d236473b50c1492710cb476947a8ff2979ffda8a14c3a7c2906909f7a04b91a5de49e49f14689341d1c7387a945a973fa8a34ba860abbc9839bd421a5440bec8b1929bc5a3cc90ee66872c239ba1a878d553bcfe177d43059365af9e51e31671cb6a18299a49d7c47348
]

private def stream0_1 : List Nat := [
0xd076f133ec3ee42ce64d0a284d1a860aef9bd1916424f97e734814615c35c680cd1925545f47a0178e728a4c67fbda4715e0fb0e769512eff6eb3fc334d8ec9f1dea18283ad637268c96198c72ceec932a324330a5b4ba860b1dc9b2d7d640c19190ee6f1cc258254cfd1c9823bd43056964d96be3991d9dcce8ca0c90c1a22acc17e72c839437cf66cb3528ef50c151124d94570d721fb73863881483683ec9cd0aeca8e51c891460b2350c1548a3b9365aff9cc19490a81d365f7e4d86f8a60888a646b8d076e67c984aa8c90b5365565583124c63ec3ee55a52886c9a14d1498b723bd43053489365afa220ae1ae341dbc7699c555658cb1e73b25b8ef50c15921d8598b49c76ec8cb51cfb0f78fb89a14510b90aa3069bde9111dea182ba741c990691c3ec3c45c85784f9346a1828ceca92d41ea182ce67993653eeb2c65a3b,
0xaf90c2711e31bd37abf533284c837888ab37b247c53a38a36c7628c744af428da860a5393654426485e6485f428c2b828da32d4750023e444888d01201d168e71d61d178cfe047230232a38e769a51ba1b178fc7a860a4f18265af9a826408eb21ff0cd372b0a393012d67cfe350c14cd09a24d96be60c199bce8847230232a39d169bf1a41b13a4d723e4d2c3e26533a2de5f9d855e8950cd350c149e30569b2ac87fd190de98cc94dd338ac0034725a268d4305396938ec738cd09a0730c925f33e2582544c8e76a1829bd19396cbe714615c3346497d05e8bc8cc99334d43056544257a1ac334334d43051ce1cc93af9341924be88867c6bac82610e769bf1a4597e774a6723213614c032fea182a2215549b29ae99d658cb2103b25b33ed43056487616885275f196a3a6322511f1191341a479dd260c4d1a868896731631415c,
0x1192d37ef4a409808dba518234a34c28930694451d3a11a002521a860a840cb6594413021e4a8405e94b04bad49306a182e1f26ca8d0a30012024ea4aa224288d4305f1b293321e8204043f09604c1b87a34144004d8bc7b1bfd92074be311ca31d9ab51c6088dbf7a72c481bfbe947423ba391b0c11a61a5147f7a860a23da726cb5f34823c84ba4c187434141d6b1bb0e37a860bfb658ee8e4c88b846c4a88796c2f3e4aa1c40565f7e3f1a94ba366a4fef48c898096b3f1dea182c76cb5f26445c23643ff65b0bcf95812a87101597df8fc6a5338f30de17a5f1d817ffbd4305a3b2d7c740de1999b4765b0b23e4682584b04e08a40902931dea1828cb0e72bf4999219f1372803a474350d921662839da860aca66c5b0b1d08ef50c15a51ce9365af9dcc1b97e733a1465a657a254146d43051469365,
0x2c787f68f6bcce0c18b6166486f74f794e221842823ce94c50a26d90911d06bf7ae993074a6285111cdc0d312b18236c23c41a84ba7a860a4c0cab58b9977a44feb93322b1583ac98350c1465a8e71d268d455864c82109f5cd736ef5f50c149597bfb2cbe89809988d90f296254139c10e113069552081be0fc28714b6a182e1e4c088926cb5f14635fb71ac3d036634c13a0c19d05e3d05490da8e2be0f10fb1121d714b20e4fe4c1a4c91b19674cc50a2239b81a62563046d88344790974f4d2940060a12478629a4bdfba65f4e9e93313211b1e499350c170f2609365afa220a31afdb8d61e81b31a609d060ce82f1e82a451a86dd351c41c1f674f50c14d29400d8a4ebf09009ae4788d47b50d9306a182a2215549d7cd71a0edd470f40d307887d8890b031520c51b50c1451bf726cb5f3b99c18316c2ccc0c916a6f260de48608d88f28f09,
0x2b1f420162b2ca20d91188fa1a5d43053bd7cab2fb8f92179f3e9844ac01328d43052969365af8c6841e7e5f7f659a41f431eec9bc91b0f5dd4611a080b3e01e14f30f40a682f2243be2acd43056fd9c2aac95f50844e26035c027b487ce7078fc7acd20bc1d252da860a821275fb2cf40de273260d4305648761ba3272fce325271f8b5dcee6744929478222445a860a3c15f35c027b04dd878f06a1829ca3a7262ad399c428e61e448a303c1a6d1658a01c43a7a1556442f24c324ea182cd464995776b44a506d1e7f87a7b2660f025f70b71f595e514bbe92464b50c15776544a506d1e7f87a7b2660f025f70b71f595e514bbea18293d9577c3d1f94633e405f9f0a92d7b5df50c153d933196be3247b0a343584443c076092c57faca3177d0aab2284220725acf261a8d21662a2935d43059ac9b2d7ca577,
0x214fb08192207d8b00b6b6a5b5a860adfb3b24374c6afaaa7ac85514328e15468cf8e41250788ed12238267da860abffae4ebe5c88483eda93a4390d43058ff3f26a0c3c491c911c133ed98ded250ca350c164cfc0fbbb75df50c15a59365afcd4c1bcfcb33a24aee6508c4eb2622346b9aea18f0444a56492d97e3328d43056531864a2a66015f8ea182cd64d96bebbbfcca1924a318b1597e7e59b21111f43b2559f19aea18294b26cb1322253a75bb2559f1296f3e1ea7ca3051c404a8892c71eecca350c14d700d7cf609bb0f2acd394296f88b161e720a3043c51c40471fc750c14e22be439ec14b6c66470d6445a860abb92c9b2d7cab2cb18fc7e74623483e85df50c15921d86f5f0cfcfcb5dd77d0aab20e63ae6aff8cc8e1ae6ba8652cc90de6b35d43056964d96be44465060c649e7,
0x1ca49b2f6e3406203c0744ec9301886a1829140cb45c99b44e68f9111e00aa14fb078350c1477a4c2a853243ec3a2196310d43056f8ef49b2d7ceeffb8ce89d918dd7cb2626fea182d1c658ab09b8a599487946183df90123d1b35247aa3349675dc6b297b3bab8f50c14b28e3b8d94ee80fb8f50c1477a4d94e89d943c949807e08092c077b50c168ea30cb5f21e0cf963bc3d43bda0a6f0dd5f91a087b50c151fabe3bc621e71ded4307d928408d1df804f302f4e651421e1ead430544a6527e7c7abf3202e1525af63bda860adfb3856be3992fbfceeaa44d919aedd6ec8cb2bf004df1921baee958ab2630e671070c7ac8551421e1de43849649483dbfa860adfb399f57ce89d943c981d63f06b93124d2871ed0f24e72f9be4bfa86c90dc648e8b68e32c5b46906c4e90093619f6a1d9d779cd2b33e57e4ce50e4661f8,
0x58acb4963643682021f63b09ff525b8a3d4305af9ee1ec1bb1131b428f5e3d1c4e2750c155cbe35f5acd52d9bea3b1694e8ade4a8318e60566ba860b4723225a9365af93f3e01590bd53094e0c19921baaa3fceeaacab0574ab4d2c4c730a50ab4ba860aa92226551853a20253e496542dd9c6d2e8550aa28bfeed25153a860ad2c7c90afb9365aff9f3e4f306c4aaa2ab2ac28c950ac8730dea3d430500d7ef54c2c3d921b95d2ad2ae2af28e263985285547a860be9b2a8c10124b6ed46719452a547a1542a8428a2ffe9ea182c7726cadfa3bb24604ac796fedf71f242cff9c95b0f00deadfd43058b9365afcd785be60dcbf399d1881ed0ef7a6744ec9924e6155483d8b2e6ba860a32d26a9095ce62acb1b04028f83c111388386f4fd3d43051de34893650ace6ecd1c658b6877b50c14570d7,
0xf61e677ea3d75f24ae8888f31123a1ac3e6162b2cdbbafd28251b5cc7d7ccf11238fbdd6b2849090da151e8d6305a5248282d430522883c88a4dd6a390f97017c7dff7ea182a0220532d7ceb079cc41faa3577cce490d28ae1af33ea182a67420193af8ae28e1523df33c3fc79416ef33ea131717de549a860ad2d7d5b15c3dc3d6c3c2f2a415cd56f3338a56f50ca682b404506ebc6ac92f8282286ebf4bfda979057a2fa8c2b58d599d6d293b0d613e6351ea182a658249c4ed271175a8e0f02ca2435ee550acb182bd42e43699c7834166cde1b9920ef6a182b7ebeb1bada53c93b0ae1ae3582f9523242f3cc17f50c164ebe7b47b1398b15966c8d2ee85324ecdfd430551aafa8d92179295d77fc93cc58c02a3d6f80546a3d58dd64ec4f29a5064222fdbfa860a996093b49b2bad47147b5,
0x165e1e99c151ea51851ec45471fa391912d67d82afca981588ec5a8ceefff491e13dae67a3dc64dc1557e51ea28127055828408d187ccfa860b1934434837a6e8a1c232cafc7d0570a3d05ebe2e22ff23c27b59363040240965e1e99c6f0ab0a8f511d0534437a287099f51c87a23a860b359365afa3f9e31ebd465b0bc1a2a65c6306f8b85f6192f7e2c47ac7982d06b9c91ed444739aea5b2bd12a75fa860b1726caa3e1ebcae3bc67432d4799d522cea38b1805be6d03ec35090c92069af25c0a3dda95e1604c4b80b72971a8d430575ce7275f2222763681a835cdb8f6a231bb3ea1d9c2a8599cc919333ea18293149b2badd92bea182a6328049d7d3512b554f5a67d78c5f0f447fb9395ab675fa860b89936533a1de24a8dd92b2759e48d147a860aa365afad6365731864f5e49001,
0x1a2726466188c4385091393619713545ecb3e837ce4ea182eab752669365e4a8e2e654273822ea3ce1f84a04b2a1f93a4ad2d966ba0828f4eeff789291935d750c154726cb5f919830ef19c4271c2f06631674b658650a009e826c1e70fb61ea3855d75afebfd438cc591e35dd51a89400271c32c9b027b399759f50c14c9996be27ba93619718c0042f1ec3ccefeeba860b119365af8ef19c1831a26385e0cc61471febd6184e71ca3d43058b65518cb28059cca84fe9f5d47a87aac5c2f8c9f412a3577e013ccb3e91612813dadd7c93c92609c9d8cbbf58bab314112728f5e2d7e27a23fc37911d4305f8ab949b2ad4c71170ce1931174a8ecf6317728a045848415cfa002a661f73b33855080ab07cb0fa493723d306cfa8a0afd4726e99f54763168a048496c15400c3d4607a947a478d64d801204,
0x31a5b11805495060a27226bd65a692671af35d43058b11dd769c991f11c2321dcde6fd658e41b11f81af75d43059ab2d7d15a3fd7dbc8c16b833ace7c4c608c38e88d382a6ba674d750c15864d96bfcfe5fc4c196b359aea182dca9549b2d7fce3152c306572f8d7ee95add52d8ea61c31c4d921b92c23200687bed54ae7460a45330e1acb1d837c41c1d6a1f50c2a75898db18b51d924b4afc75da1c9615f8ebe99d750d921baa5190ea32caa498c30543eab25f661d3cebb1623da647d87d1cd48751011028eb75d430552e65afa4957fa860b7326cb5f306e5b0f5f73a860b11f8c9d7d5c96b358fa5b75e32d4733489a8011947661d27288c11ddfe153ee358abee750c1586d311d69a27175fe59a41871ddfeac8470eb9aea182cd64d96bf735f91b22e21e4f6bc70bc1a2a8ac6f8b,
0x24cbf9ecb092387db37d4305b99365afbfceec78e66f3c8b9d86e733506dea1829142b249b2d7d8f4c0379e419b2ab9bac879d3222d93c916c3d89ae7d4389b0821b7c2a5f52feb414b9d51a47e208cfd2c0ae9bf0be6ba860a0f9e71e63285e9bcdfa8a25f54bc9d4305e4b2d7e6b728b846c87e385e0c9e3048ac23a6c1a50fc74a3c894082c50d3bd6ca30e730f7128ac3ea182dcdd64d96bfaaa5b48cc18ce161212178300a7526c0ab2565138435c139de70d73a860aae526ca670e93a8c111e11658eabb226b86bc51b2cd28eba860b1623c9b2d7eeb233063383148485e0fa523c4d82506b0099313609eeba860aae5698e849b299c11e3feebb7296d1f196a3aa4144d30608128344646d5114acdc2e75699848b09f69c444e4a04954fb9d4305b99365afcd7ce313fe306572f8ba4e896b75,
0x1e41e65dea1c410a35c28cd52e7d85c43e03ec911c9d8dd324fa8d5dfa860aa288cd277560a065ecb907d922123b5bd1ea182bbe6f0af2594f2393a860a0fc655918f6537a707266a5f8b667e7b065a6f05e5751bddea1c41097dc29126a523a6ba860a0f9e71e63285e9bc658e323f4d750c141fe4b297e2d9a33d89ac6ea1c41097dc2dd69742ee4e9ba1a82ab73a860adb27b5dcb2d7e8f717f9dc9b0738ccf20a78de1b9c01aa2cc0a47b2408d7a860b719365afaaa9c06e86f0de769baf2798853ce518224baa442171a771d4305f6597f350e3281da4964943905e750c14d424d96be990c99da6e179e41e617e1527d46b8519a8dcfb143a972062e24881f6b8ea18291310449d7d220ec9f398eee85c4fea3f23446e5fea8a2335d73ec1518cdd0f82b3149a9dea18293ebcc9a443de3ec59975d430543e,
0xe1a3a67464644b51d93d83e97fc0545b5b25d078a50f01ef27ee8dd24dc47cc16de7e6ba1f49dd45885b5b25d268b7bd6812242c43601e2d1edc8ab0f867e4486bc409ece87747e93bbfd5489b89ec127851629e21635a39250e8f416e66e731f02b860cd747a1cddef87cb0b47a5985c435956625399bee7ef79661717af6a581a3dcdcb7b3fd43059348a48ee0cd750c1545196f34de4ce9f01a21df93be7e5f5f16d68fe8bc4778fb8bdaf50c17e2ae526cb5f5ab5bb2eb9cdb66a172468aa9dcf20779af50c15ae4d96be3bc674790aaa641a83242f9ccc90f314711a82a2d91b9ec15d11267ea30d7a860ad727c97f9dc8e1549d637cc79bdaf50c16e64d96bf39f25321419551e23c84883786ec7f0d1f46894853cc1da48249a7cd32bfeee85dc9d430507d93199ab2f0d1f93a34dc2f,
0x1b945fa48e0c39d6ac917a860b27abc47572938fdf6e918235435e3ba324766f1c863d1fa860be793654dc33828e8cd42e4609fe7722c552e5ef9f969ff5fe7d430593654e26b572d1c8daf78f32d7a860b26ca7e9ee513f63723504d656e1825ab5f0c8daf78f32d7a860acb5f30e42ab852d550c595593730c334647faa970ef2c8b111ac53723c06daf50c164d96be980794850d64fd18ef19c1a21e46385e0f85554d63566df6e7b079d1732e13fa4d386691f3993328e51c7d8898ed928124081817f596913f6df472ae47ea182e864d472731c8cccab9b7a4483ec44c771a1d430bc1f091612845f021132e13f0eb5ef1e8e8f50c17848b24d96be791c9c0aaa6704a06a06ad8f833cf6e7b055c391c3a0a6f0dd15450c1f0ea182ab92897c64d953716a6706388b9c9649bd37450b1,
0x454efef99e01a5a372881027a40fc3d2908090f1b7d49783af50c1632eb6544fef0fcb91e1b2b60bd372fafded1c658968df397a6a469565e1f50d11055aaf4ac1fedf630bff78786ff7a4644614744ea182c64ae194cf2b6fdd1dff1dfef50c14d30d724d9465a12ff2b02b625e44e1f6fb8f9213a4cffd9be5962804086bdecbaf50c152b156abc1f444d8d94d70bc810e10ac30f1ac8ecee8dc8e149fdea1b243b0b31c8bd43059365af9e81ae7b4b545845600b5ea182fee4d96bea8d8727b5a144585e0d5c9358a223a2b2852950fb0eb1cd3e6a5da952c3a4f3c5cd58cb86084f7d9b674a4fd4305e5c9b2d7cc1a2e46d7bc7998bd0575fc62d6b17aeb5a611dd26a1723047755275ebac8c08ca8eebd430518293653e23bc7747256764f2ebd430547d7cd42e4608ef3bbfefb,
0x37854cd81b4203b8e7df8e41eb15b05fcbd43055fe4ecb1401e449c49a25e971f83b43883781f6849666efa9a099c3f0364a1cbfec764b5e9f7d45963b52418552693487911faebf7c03cba3e1f1f20484f2f48ca3bcfbfc812cb4ce0aaa628c0f572f496890a8eebd4305fdc9b2d7cc08c18a5190eed7ffc1cde5411dd97df8e061e5604a89b8e618b1b6527f7a860ab2126cb5f8b6b7596ff6649cb37a3d6b1745845632a0089d360f38e085592b849c27ef50c148a0964ebe2e9a9d967a86185f46b90e6c46cddb89cd33af25825433c84fbe67e1e179c3151436a38af83ec9088384388fd4305420936528846243c72080946397a860bfb6578b5f2331a11fef50c15080cc196be2e9a9d96b53d4fd9ae634529b31de931d92a61ffbd4305936533831c75c8daf7888dd7a860bfb65075ac6c1b50a458456330,
0x194c616a233164c689d97d79af3a447a860aef9bd19194333027f854c3a264b04a801a1d4aabf52c11e99a7ee2c466983044617dd1f766e1a3c4fef647e59b600506377a2807591fbee123046b823d36234c93a56304779b35f62741a38684f2f50c15af78c8c46ca63589da78c11a61d4eb2131ffdedf689a7ea182fee4d96bed660dcb6be4711c4bc48c07f8c229ed7a860aae5f165afad7971631a61057d2878fc2fe9343c9cbd00bafd3a860a8f258254aff5e014c274b2437536e5f2f50c14732275f0a98723f50c154a9d601bd54b196bea6165f7f87d7e19a991b129a72cc39463d240492dbb41c2ee6cf2f50c142a98c3995f5dd55549eb72f50c156424d96bf16d7cb3385842de0d5c9158c60029b079c95d967986cc1789ccb9af50c1747f19365afab92d4c73964a887eee8f,
0x79cc18f88634643b96cde9bc767e9c9a392b15b1e4f3b1f24274fbe6bc898391c9d43059365afa601e52c845fecce0c915c8dfbcfef50c17f7c99365afc36aa9e4039bc46ae4b4463867fbe9baba15b58d1e3b3bbfe9f222a4a8b44d2926bad8f11607ef752faa4d21c7ae27a860b36480cb5f3bbfcf18c68511372042b8f6447a860a6a06ad26cb5f156abd320f18d5392774de3b1c035e8492212f51cf256dc9d4305fdb2d7e1b554f20de99dec92d1212d11cb2091dff7a860a4b34c34a84cd5196be2ac773c64c03448ecde38099c6bc365095a225e3cfef50c15ac62bf726cb5f30611c8de2d792212e1810ff74bcf889c61a61180c835ea182d3ebe30523bb34c11b26263188f6cb3ac35e8fba777a0bbbf88556a99c6bfa53489522713d430507d94c08a5193fe4d06f4dc909338ac003bbd4305,
0xdbdcc4af977a860ac18fd94acb3fb8725aec9b33eb7ab1a021fb735eb2cf7aae778ccd6147aafa7046bc99828098c3dd2cf247d9f27c3b93926528f67f4165effab1a0ab98918b2d577a860a6f65abad4cca9679514a3cffc120ceeaafa860a86087926ca6995ef79de51f50c157747652b03cea182a8b14aca41d2d4527fe09dd55f6c6ad6f2f38224a35e1ec50097a6c069d65d5e8a810e6b8d01272de5e70963a860a4f9365afd592eaed679fdc5e8f9231460c9c46706ac85030477df763d2f2cdb04e8346e467509c4c5d2a92c876b5280c814748d96bd1f61e2406c4ea05972d6f7f5243159fe7b04cbb8cfdc4bc793236bf99e4ea182c9b2d7cf29303926706485b3790c1e42c260d554d63566d8d91e768f713a3e4ef3c624b9fbd4305a7fee4d96be3143049906ad22c9
]

private def stream0 : List Nat :=
  (List.flatten [stream0_0, stream0_1]).map (decodeChunk 10 256)

private def exportData0 : List Nat := [
0x2415386601fc,
0x14515030ae00af,
0x73f024109008d,
0x2110a02112a062008e,
0x108c2018080f008f,
0x4a124708b20090,
0x2142220901d3,
0x284440204901d4,
0x30ec071d5,
0x334071e0,
0x913,
0x130242902109216199e1,
0xa17c0a286838ce1ff,
0xb48142244827f,
0x21008224442828f,
0x196902844682a3,
0x18c9a0222850281a2,
0x6c60082020d62a4,
0xf03452468a1281,
0x231340904502829b,
0x382ee02448093,
0x28a781a12444281f0,
0x284b2089a80,
0x50428e865aa8,
0x1e0f8123452b1,
0x138020a14850a2b3,
0x6784825122b2,
0x1f808911210450a2b5,
0x5700604a0429c670c5,
0x1c25121a8c231a0,
0x3058508c82b4,
0x66a0de28482b6,
0x1938ac0a0944482b7,
0x72700408882b8,
0x1f8144852b9,
0xe1d0040206261a12a440c32ba,
0xfc14d414a86672be,
0x18d2806809128480b4,
0xb09413410998b12bf,
0x381c02640822c2,
0xe1d00422130d09504040c32c3,
0xa6105818448892221044a33332c5,
0x84205a0921542c6,
0xb147145022c7,
0xf10829a347c04242294a50c72c8,
0x10a062b02c9,
0x630f025068066,
0x214504b00828682ca,
0x1e2424108468141,
0x8443270142,
0x1c01144333714e,
0x613b0509a10c,
0x3c24241021209a0f2,
0x16158161e02089211a08456104,
0x84e20244a242c3107,
0x3832c8090488166,
0x4a5f0124894d08a1975,
0x96804082c16124911685a19979,
0x11900d01412848065,
0x320686a0222643989d,
0x570020422a86671c6,
0x27c010641e3128680f8,
0xa32b812080839a3f,
0x61c01008848213,
0x19604e60128482cc,
0x1d008a41e32488918a2a6652bb,
0x18489e0485082d1,
0x6302844b2199ad2,
0xa24008144411214b,
0x62b814a117439894,
0x184c00850480bc,
0xb14e60250681bc,
0x1466901128681c5,
0x1130210094e87167,
0x89208e124192,
0x211814284881a1,
0x30b528ac250a0e0,
0x2208496b12298d4,
0x214123618089021641f8,
0x148422e161944924444488450a23a,
0x129090a852404164255,
0x4a40c29a5a,
0x842025822848a022a5,
0x10e8784852848832bd,
0x52840868c22bc,
0x24040e1309040848212c4,
0xc8020e810408a82cf,
0x212c8108e0fc,
0x4321904b20904174,
0x1c0c1a08848051,
0x2d04814140921641f1,
0xe602251a1c670dd,
0x21a341414250817d,
0x28206038286817f,
0x41921428488173,
0x21a3414142508203,
0x62d6028a020d8ba,
0x787c12345146,
0xf089425142485148,
0x281e0a2494528a4513f,
0x8116812c922211444e33317a,
0x4a8225071082811140fd,
0x2a050905a020b45105,
0x25215a04924894222252131f4,
0x410d04d8284a8a8058,
0x1900421004092061e044,
0x334808844d03060ce,
0x2818340b4590098,
0x11839030422110414267043,
0x26610099222882ce0a5,
0x90641a08b21950da,
0x28a1a0b9e01b,
0x507c0b4420481320cd8f6,
0x1820907d00b8,
0x64010d414222020d8ed,
0x828b410828a0888101,
0x708607844a82234169,
0x62780904b20cd97e,
0xa3d0650a80b6,
0x507c0108401021320cda00,
0x140c12044b0c401160f5,
0x4b902140a333713e,
0x34120d0959017c,
0x40268787208,
0x309209208220b,
0x48a4120990560b2,
0x3814d414886e70cb,
0x1c250640b068284409a,
0x68941a29216c0d7,
0x70e60250681c0,
0xa060d00421004088820f,
0xcb022b012868215,
0x1080c1028231,
0x19639012868190,
0x90a0680cd160f3,
0x304812d0e8174120e122,
0x39381741114c,
0x5ac80a2844681c9,
0x182405074084284a1424108,
0x4120085d010b,
0x3200809011320cda06,
0x1425a00201152606207,
0x286aa0251422448219,
0x143888245d0221,
0xc8021a81422020d8db,
0x1750089440c31bd,
0x103409468120d830be,
0x24020a515245292041,
0x51a1c4858904114a24164,
0x343c5389048805d,
0x184412152902854912350f9,
0x1844090740c3144480e5,
0x50308824420410502814f,
0xdc441211902606154,
0x6aa02514224481a3,
0x90aa0208108481be,
0x4520840904881ca,
0x1448f1212088480e8,
0x1b888132820d01089450a1237163,
0xc5f00c2488e1a1999,
0x7250684480e6,
0x208108212020a4,
0xec090488080,
0x45208409048811f,
0x70610d00419010204590c6099,
0x3e008320204102067147,
0x1c3621a052132090a124212060a2,
0x250a281050a131,
0x112f8020892b08a1989,
0xc1a00811105284211256128670ab,
0xa021a8281050a0c8,
0xc651b812350d2,
0x482ae0128a28680dc,
0x462d042008115260612f,
0x210a340891910,
0x10460d02f41450c814a,
0xc60d02f41450d090e155,
0x2219905344d005a,
0x54e4e0448193,
0x53070281050a1d0,
0xc1a088180c04904904d0e0f4,
0x1b06d138021450506710e,
0xb19b03828682850bb,
0x16338140e0a0a44404a,
0x50810e48ce07f,
0xc1a04b3008a111108e68c601f,
0xc1f02428680ee,
0xc02044a822140ef,
0x389060890c806e,
0x678b200891237c0bd,
0x230481259804528454cc086610ad,
0x69090904a3409a151,
0x82a1a020b40411048,
0x20a440422128968d191050,
0xe40a085022846085,
0x2f008a2a0a211408250e069,
0x18340b46a0a1152606039,
0x8301101028020,
0x714f028a4244803b,
0x26158220c3c0a152424029,
0x4c1f022533a044a50891084228e303d,
0x1c1f02083a04100864042,
0x18e198045041e0a1404111404d,
0x3c15501208848016,
0x6383e050228882942808208ce021,
0xe250120d8682844011,
0xa2122b05144013,
0x983e0e8241420810844954014,
0xf0a144850b4211a023,
0xd960b812404430018,
0xd960b8124110010022,
0x9947c0c5a1112d0105803,
0x249040a1800,
0xcc0a2848005,
0x1411320b101d,
0x18944048244800f,
0x1022a82c200e,
0x1928045320f0114282c03c,
0x1e1182822990f02041113c2c03f,
0x6110489c04618a242802b,
0x35f00204590c2038,
0x141259021009,
0xa481878a28a28a34034,
0x316021450200d,
0x4ba048128d0954017,
0x3c18a48d068019,
0x98305819809902101c,
0x492141801,
0x186de0513120a35002,
0x439440490448004,
0x665101451648a0a35006,
0xa1280c28700a,
0x2a1d0421a0841400b,
0x390828a0903094a2c94844506007,
0xa1a81c116008,
0x18be09044800c
]
private def exports0 : List (Nat × (Nat × Nat)) :=
  exportData0.map fun word =>
    (word &&& 1023,
      decodeExport 22 (word >>> 10) 0 (0, 0))

private def stream1_0 : List Nat := [
0x136f00588dc8ef03a8e3c659f949b906a6f05a072bef4e5298e06747780d039571e0b17445471ed38638c9377cd955269338638a9b76ed9538c3949b526d24c76e24cd03956f0706f7a76cdecb11c707530e52a836ca9713be3bf12620e4d9c51ca45c9334e18e322e839a072aedcb90eedeeef5f265bba2f92fb75febfbccb8cc90714194625524ea3badbd8f71468b312b24c25d490843f552e28c280c5493340e55491498a21493655bfb39c53bf681cabfcebef4edc8588ef8efc5286699c3d1cb20b49b2ef9b2a658ea35b2ecf50a7a13a7b7b37ec2648efdaed4eec53cd6c3a865d3dbe0fc8f50b4873abdb27f05a0398ef9b2aec8decdfcd9c61c345d721ddbe5de17c8ab9dea6b9fbba1622fb5efaff5fde526645c53d9716b2bb93bd6bfcea55458839cd8c3a82ac7dcef1a072bef4e8a98d61dddb40e569c2d0d101bef774,
0x4ab827bd394915014abb78ad0395c7e5e456e14182c33f9b95f229e3a9503bf3b70e837b4da0e2e47ae974065f6788d0395620f7a70b65057437c17493bc114aeed874cc99cb4dabd22b1d5ff419653a9364540553b6786d03958bb75059cb3fe6d5e9e0b40e559131f97910cde01adbfb39deefc710757f9c4b119405d06f1bd9d4994340e551e77f7a77827849b69c24c7046647866c8732f5d5b294f707707419d093340e564c942dce0c31d9283456786d0395738f7a70b17459045632e83295ce340e55633de9c2ccb44c29683738d03953abffde9c2cb11b91c7915ba85d075115915a0dc1340d929c1941bd7bdc9dc79a7340e55c11bd82c7405d21376444824c93a2534e3fd4999d0aeed4499a072a499ef4e1657295131721da9678cb7382723d44c67f92669cb4be74517784d0395c79150624c76e77c3bceaff,
0x1b99b37b298c3b2737f2e059e2e448490e5c920d38451a072b8fcbc8a66066b7167f96202285f2479dc843f576efd740e56e583ef4e58c9b075bdc5ca4a12b9cddda9a1d0e12712bae2451b2a420a4c525179a8ed3b37eade0e0ce08d99b392fd7655bda6ff5fd74eaff29e2aaafc84340e54b781255cf01ef3584b8211461e834d26cae73776a68754c43849c5f6b5c8c0af1ac1ea48421faa9714614062bfae81ca9f64494e167b8938460d3885880c86835704d03956ee2be9d0c9a737d756cf70b7b40e548a3de9cf70558fcaf6b9d43d2fa92de438230228d03956442281cd4251c93cec47e4ccfbd3dedd912f1bda97d495f36a98864a34bec35228d9578624c3ba3c9ef10f0936d38e08f18cc8f1c3a02e8f14e34499a072aecdef4e168ac95d067b852fae65b6432c3c7681cab8237b058e80ba4265249ac5408905776a78cd03,
0x244337767806fecee14ea4de0378501a072a499eef0873475937678bb641ca7a6576de24cd0395c7e5e442d499df8931e03e4cb2805f25b8b4e2eb91eb77a4065f624cd0395f5da609fee1655dc99a8ed31e79c38547456324615ac5c823677a49e49c77475ca0340e54959308a02c5a8f3a0d139400a2499a7ac7c02e8451a072a499ee16d7c3fa9143321403102ba1be32d0ba49e1ca30e58eb3653c5308acd9a0c83708fd7654ee8f7849b2803abfc840a79b91b6e3ccb0501a5005243a02e8de0501af1ca0c5bce0cd6dccd9bdb2c14c61ca0340e5715f7a73ba3ca01e126c8a0eaff29e6e46ddcb8f14b27228d2922281d01746f0228d0395620f7a70b37c574938ba14614af04757f9c70e9929e97cb2a6db28ace0441e2ba072a5254e170957a31c6fca33654ee8f2107842929b2281d01746f0280d9528e6f67662deab6f0706,
0x72bfab6c7bd385df6364c40ea44986f86fd272970f8ab8338417feb94f1e8106a0c2e8a5d678bc9a6c3bb70feba072a72def368d0a5da072a44842c16a68a0dae5c930920faa6c6dedb25318ae81e3f2f221992669dd1ed317de81cafea5007747df6cc8d124c3abfdb9315c777c7809b4d871e6be1934ccfd74b11361a3136340e55dbbde9f1ce69e124e6db21ccbd771029493340e54933ddaf86fb39a7843acb3cdc5db23d36e46de7f95d49afbd0395c7e5e456e133033b3df67521029eb9bef40e5636524a4defc99a8ed45d8f766c3a833781f6e087cd377da2b2b54c77de81cad06dedeeb59377daa62b512edbc5e5e4a0da072ac40ca1ee166fc501a072a77479267bd39d5fe588dc98ae3c894026c0665293d32554499ac17781d46f04d8d28068c280d03956e6f76ea3acc5740e571f97,
0x3de9c5aa839b297d93abfcf18b10fba9ea3071b64eb0e697422ee58cf5eceba016949e8dcf146340e55463dc9f1468e3d03951efd976ef738cf18b126b4f29ae53657396aefb29b07b3a7807743302c47cccb5a07ec8b550685276e64ef8f20f398f9365839a73eccdb2b9c71ee56331ccb271fd2ecaba6ac7ae03649695c08e23338d27a7f63f53c99d26ac9da06df42a2415d400c89679722f74f2765ce276d03956f2f7a70bb3a211cd65679b843327817b6cdf6530cac3bc9b4b59b2a37838523b599132e16ddfafbd03c79186d880931e01addf8ef38df70de9dd1f0d9262b53793b71d5fe53d72bbd1955437b2b6777eb4ceabb29e56ad0395e5dafdc2efb3bddb9110ebdb8f65888c07994ff8c367e07cca9941a8d28c13e437a4d84804ac6a8a99a474e45aaa70a71a072ade54e16efc88475cacf32c43c06646f2fbd,
0x76e5385d8658538d5d9507266a3a09e077c57cccc9176340e55bef08c9d36bb2ae9a8e827822a1df15d8f448538d039527b5ae97bd385fb2dfd9da2a7072c6f8ba8c40bccae8e72970f418e11dd1e00cc106db05faec1631c55e9db8790b6b94eb84b0a1ca88a69d7fb3a072a5a016c54c5cc60bd4bb0e4cefc6f4ff5d8d036faed16d761720cbbaf5d8d039554c0b38abd7327d0d9bd9671630f236c681cac8e8f3bd397e14b418e13251e02a629c6b2217e1d5fe58935a7a9c37c2a63843327817d97e68cc2a67cca99a072a798b56a741c8edf9cc1f7539fb1860de0ea36462bb3cc73a1982d944ff8f614e11817308e14615310994e3655dba472da782e44d69eef4b9455d4b0bd765f89951a5186cdecb39a09a73531963e63fa2722fcd3fc3c62724acfe9a7352f1328dea31a072b67ef4e16889db8f7ecb1014a63947f6740e551e7765a784,
0x538d3bad8d424cda072b8793dad748ee8f03de9c500d7640c08cc436c40ba8420bcc52d1cc72ceb74470430bacbd066981d030de4f226f8421a072bef4e168f18163e45e14666471686c840df0efc0e8196dbf8e4212737c3ba3e1b69021c49e4b8238218c0a0d60740e549509988702d03087340e57de9d1d851a1b62031c2968e421a77479f3437a072bef4e1688d0dad63327b24206f86fcc40ae926529cb61e839bc55c206608329e3aa8d5e8fa399f6740e551e77f7a7210b3b454e0c30a5e15dab514f16cea644c79086e1e83c55c215319294e340e57de9ca530c9aaeca818fd0395f7a70b444edd96a8316a2954e3858f3a90814f5c908681cab220d97c94832c1493b13c23b77b8586593b923a1099b47dc9df1e719222b0b131e5759e63f54e183725889e47565876e5d8538d5383abfca7977a32aa538d,
0x3cf531c23a9e61e3106d970e280d039564461e650294f7a70b28037c57444e2a2e8f04621368acaf5a9906753cc3b8edd74b40e55911d39d4bde9c2d9414e15d28e3842e86388acdfa9c681ca92614a7b859bf2ba227151545d1c215f3d720ecea5ca71a072b6357f3fbd38595215114718e28dbfb3b3288cc28e11e610795b872211e3365a2cce81cafb3ee16ccb0a798e11e31e6107ebb872bf3671cdf999d0395720f70bf5c559158fc85d199d7521bc6f8667d7f6740e562d78bde9c2ff5f646c94e302420c405292606699c39bf1be62a31b84106330ba453c638a32023e8c0e81ca9c92ab523b45cae72c31cdb201e823408e31ecad9cb6ad44194f28c998fa19008096e88e08e932974b40e57de9d1e11d85215ab40e54ee8f69664af7a70b69014086d4228d1b9e00cc1ae8f08ecc7de393c896c8712788e0861569069059df,
0xc48421ef4e16529401c112606651c5286f86fd62c8177a25b6cc8c78a9cb2c610736e10288879e61d54679cba4a6ca684b0501a43494492507ae9681cabb02837bd385a4910d20431331421fa064a31a3359631e819cc5e4cc6999d18ca39aa9930f405d147bb52e29e938bbb50c7a072a4fa3e1f4eca4638dfd9ce08f3199382d0395b0d94a476fc2d5f8eeb1dc80df8f320cf19c39b2cceb201512dd2ff10c11c76ec3e1d87a072a75538f70b382382d0395667de9c2ca011190f3cf534425d224c29437e44b6c83c54ee3b72023cc538280d039527d1c70a9cc71a2a7079878c41b65c3974b5477b2ba538d039543fdc2c930a50df91241e2ae1087e81ca8e151ceea9c2cf00c70d720c649bfb3a2115b387344ef6cded5d0ed1feefcaf45b1e45ca75c50e43e9687e81cab0f32829c7bd3859402ba2e90ba51cc71bf45657a,
0x4cf27de9c2d998a59392a22c22a732a69b2b37e397c9535d32663e63e2555431b95572532524ccc754d83c671c1de5c025425236a366d6c7d340e546cb03ef4e163e855461aba1d4780b2b0e398529fc1da2bb49c6401d1525ff1e0740e54a482c7415e8a326fc72f8fa6f24738ed0a48730ea53181d0395c0fbd385b551401dd9d91eec93d82ca8528499fb6dbc214a8acd83c9cc08ae5b1f45d85d45a06408dc9988694d0511758eaff155958f616c88f9b2820828ba0c947ea9a1ee29a6aeb1e61d575b5bc9b9976340e547207d36318d753dc2d760869fe7b84888308244b8fa681cab2214715c3721ec7bd385aec96db16a1f0295154465c4f1b2311f59d75176340e55750efbdc2c868911061048975d6d03954924a40ba5fd7ada0a2ea68f22e512212c2521a21aa0cea69a072bee535a21e4382d6de6f26f684c63d0395620,
0x7569a5e6d03959ab069c2ca48aa8ea9969a6664445e6d03954da30e9c2ecfc944429269a3aaed681caa1fbd385955186c124c5da4463cc5aa833f44421e065844a43d03955d6f7a70b2970f4194c2261d45d0a49159dc1bf5dad039392a3642eb681ca8e7727de9c2ca48ea5303987e87ec39ea688c87a072aa68dc9ef4e1688c939b2ab64c945542fd7e992ae3a8f62eb2c04d98332c3790eb0ab1f67dd5fe81caec67cd4e162c43d88888b08a47e82accb0513ee431d449c1ecd03954ae3bf7a70b4463e21cc7b0fb975b65636c164a30f92524755b245816215cefcff16cb64e2e86de43acc983b02ac7e87dc938b65b4bfaddd17d95db48c894927127340e55883de9c2c930dfb02a68dc888c3e836581d198cac648fd14d340e57023e9ef4e16c94ae8a68554618f01f30b11f462b871de294ed24e4a83208a981d0395,
0x14ee70752982c4c3b3514abd5a072b8f2249963ee16b709a9f2d6cc40d6065feabe4d3cbfc262d48acdf8fa2e4309922e23ac898b28ef8ebfaeabb0fa681cab267bd385996498bac1994a99c39641651d4a6b03672d9cd27862abb43c03ec898e9ebc03b827827715f03a072bc381a7afda606c9d31f43e6c791508a323057fa072a939ef4e16875fb251260f62eb14a99c398655459475292770b39cd62abb43ec3c08995fe9f41f30b12ed681cab257bd385a232ed0f622259b4d76e2c4753e23c8e647b3656476fece72c7343d855499e4b330f6681ca8f60ff4e528fb61f633e6c54588fa07b340e54379383d3a2a2252210f07323bc7d18a8f66af37ca663250ab2f9267935fb332eb0f657fa61955305333533c91d62923a9f726c1f6aec3d83d9a072b8f22998b7167afd5dabfd0395f7a70b4465e630d33c9666292444,
0xb4f40e57dc2d1305d0fb4563e66fe6c5891c25f6ea74f40e55d3f7a70b4461a0c7914d216ad4cf33f63f43aa567908c02d8341abd5faa691de9a5a072ac494e162d5a9d06799fb1fa2211d52b3c81d029a75b232220d0732b38894b3c511a0d039568c8edfd9ef6b947154e72c5b07454c89721834b654bc51a268646d03955eafd7de9dbfb3a691cd1cb0396d1d6f69ecbb452a670e3ec590c49a072a730531ef4e1638ce73f43e619045428ae413011b2a21a53afbfcfe86c5b4152dad1964acf19cfb2b23bbf2f516d7213c1deacf9ab05728b3a97876781c651a3e62684ac6592f0f1af69eda072b4e1688438c9a49ec5b4d2dd8cee92b5ead0395b3a70b444edda68ee8ea2c47907c5ccfeba072ae9fb85feabacbd5816b632da7a1316a45644c9b1d497d3b985d3d0395f7a72953387c096514d1d703a072b23b7f67,
0x31ef6a7447c96c9684fbde1540811e81c8aeb0f66b5b1965a44517b1d8d039591dbfa711ea62d47ecd3c7532ddf9152d88f40e56470b45617406e1344c3b03eec7119d5df847a072bef4e1688c885a98b51fb1fa1d52b3c81d016c1d8444e647b31e4518074340e549da9c2d18112a4e3d9a77b230ec681ca95553f24ab8680eb812c474d92bdf1561ce31c915d6c0e8eb0ea1f70e7681cafebef4e1688ce9eb330d0681ca8e60e77bd3859fa1fb39c73446c0ed7f811b2696266555a40500f9a372aa2cce49491d4ff0b1077abfd49c1a043b4f023d8bcd81d95b4d930559d35d64d2b3e05671330760fbe48eb1571f71d703a072b1b3e65daf71624586ea934f03ac776bd8ea2660eb1f72ce681cafb9861cd2670e5558a8fb2ed269681cae3f2f2249899969fb85adc7cb10726cebe45243e8754c25b272c4b87bc0f408,
0xd039529a298f7a7770295bfb38e83e67e87b17b15c3fefd740e547d8783dc2d13074340e545a05abde9c2d1191587b1bf31c74f40e54a63de9c2fdfc098e37f676e28dc5a05a915b03a072a7e87edef4e1632c39a2346fa061bc9c9511291507781b1683f6c0e81cab2046ec947b1ef4e162882d42d0a5c7b9673ab8e7be2331c3120fe4e4a80e78d8126022267a3bc8f124a9741a2f0afb3120c52fa072a6d06cd4e16f7a021dfa072a948984164344792aa096074fc0ff077847b175f93dacb330e231b2696c3c999949a40aa85039255c752c43fc1deaff40e55273de9c2f02eb118e83253a688c38cdfd9d109a2779cb0394a9ec75739f31fa0c822a3752e413011b1a31a54ffbfa8d1970549733a11e81ca8f63267bd394a658e8681ca8e60e87bd3858f608cc73e5881ad8cb5f22d232469e84c5a915a6d857225f500576,
0x63023cd0395939115398c1892ec8db6541e6dbc9b21b9088b40e569f47f74f41e0d0395c7e5e45c3171bdc2ece3209fcf00d45f2c40755f25f640640877ad4876c94202f863062c1d0d988d52886434cb64cc0e81cac6ecdbcbde9d1124d11bb745a63e9b58867a26a68456e52227ca5f40e551e16bfc3fe9ddd7ed54ca8d60570ecd893c9329749c222c0b2511e7be38c279392a22a2250c80f01fc09f40e55912afef4e165298e0663a0dfd9cb7b19f31cd2e42ed2a646c320276cded6e9158b684fa072a5a0167529ab991e49c9511511287908f340e5592bde9ca531c1d0b3aed1cd62a479a072ac88e9b8e059d7f529a9392a22a2250f2111681ca91e7bd385a261ea2250e349cfd0a51f674f40e5703ef4e1675222f7dd323c44c44a3ce4e7e8528fb6074780778fd08f340e54a682ee6e9feb2725445444a1e4222,
0x9f26aa44538cd9f2326ff1a251a5733713be42a16224646a0cf4ab0ac132479a072aca8d55ef4e176247853875b4c9813f8e71718742ce6003206fc638c44c4cc5080c8101dbbd324be10118b18c07434bc29f6e42da667026591434f0b5180681cac886f27f7a739a37eb391111b2de27013b37238a36e1885a7a072a5e1ef4e16ba088888c3cd999231e813b681ca93026a7bae31ce63a7f59db64ed4f97837216d33265e048a1a785a898340e57de9c2d111118808bc340e542d12916399ccc808f80b6b40e56369f9ef4e638c15c04e007e6d5b9b29119bc91124c9f148a3344a454e649db40e5591244379393fde9ce6ace44446cb789c0c1b998018815fc6b94539ec9817115616489607991591487c898340e54913de9c2d159150b79d3111098340e549fef4e163a06fc3c073457567da91b2e318e0c87caf92fb2032043bd076c92f840462c,
0x6f2f7a7934464448afb7a0f553ba9b6116246a162d039567af7d549f15715b81fd5740e5548a9c2f556842f860ae003e69d7154a036aba072b221bc9fde9cdf8e6ace4453d8f014e1d4c013d1742e653f1a2ae2888c8884ec4f83cc86089519cf7a072a1bcf67c1ef4f2fa64f9911911283edcee960164858b993f846a510f195d1517108399d48a7bd039527c25af755c3f8d03956e40cc37f7a744a458f1f322a9df1f32881241181a22ae1a332e7cda072a4b4474ef5ee68887468ccb9f3681ca86fef4e8aae878c3344644427c3e044a454e64f8363374aedd488ee8720f8340e54373aed7de9da8973974115f186688c8884f92feb72364067a072a1baefde9e7b3aed5a88b51739741ad91191109f27bd03950ddc53de9d119113b70cd3341ac93252c00b123515fc69dcb89355ca9ecd354a42c25a9ef40e5437f7a75d04f4,
0x3d03d416c7f9e50f31ca15cc6915776448e114a1f0681cafb85a2622b0ba6c7a072ade42c5ef4e176744644239a5ac260cacf36cd8a29e01514be4c1a37851ccad2fe81caab7ef4e1688cb584c162ca85f1b16b584c1a072adccdc9ef4e17e9ab7ebbfcf73631e639417416c44c4483bc2ba2ae643844194a2b7ac9c3b83cdad7c25203a1a072bef4e1688c885959e6e102c5a072b3bf4eefdc2c5887413f8e7171acf4be39bf1d615d3e8f2992906aa6a6b12b83a93052faf009a84f6ba39e4ae0aaa2f0ebb2d43ad2f811d8a0e97d0395910de4e4a819fbd3a231cd59c889110741d3115112b991d0d0395edcee96482d533994541d0d03951d023cf78be19ed3f8e7171933876a2b3a7d1d458b1d351e009f475dd2f811d8a0c58b40e56374bfbd3d0688d4be81ca9805398e2ec588cbc09145062c5a072b1b,
0x4ab220ba3ad32a16f3b37bd385b730e114a36ff6320cc9cd1cb5ee6dc19d8106102103817342d03954d2f7a70b27a3d133631746fe6ce88e59e122e7a14731c4fc1d475adaae061dd988927f07c133323422f419d1fa072bef4e529910ea1e8681ca9fe23fde9ca0064bd74ee297e4771d69d517c8f40f516326aff6748ba5a4dade1230d52d97d91fa418e11de1dd120136253277681cab2235ba722fbd3b0f0ba3ad14023ca51c26a67667fa3f4a40a72c534b40e562fde9c2ca70ff1c69153f8a5192cafd71dc7304483d03d42c6b3ea6ff770a7b2736b27e1452d9b248d199e319a4c67f9a072bef4e16a38811f7a5b6ba22e546648c0f9aa25a681ca9fe7bd3fae948528ea0ee1631fe68e1506774949a072a7ccdb5ef4e528ea39819145cff36831c23c03e6d0395910de4ecc9ef4e745365f0a3260d8dc7bd3f5f2b45044e17417e,
0x681caa8ceb4e16475676f24442f09331c3a264e9b20d6b96839923ad03956443964dcf70b9bb139ab8ef6474e1141b8736ff63207da9c20c51c919d2124ba2475a418cc3875067d0bd59991d11d6aa22a403f71e91c11d26511d6a06960f9aa3421f7a072a8ff7a70b519d4fb44cd8e6ce88e5a2f267a1719883bb23f40e54751d6b0f4e16b8049009a892027df71e81cadc7ef4e1652a7f5edc185a8d09b98fb448289914d58255ccd4bbb395027e53cfbd031743ec94f40f722e659861f7b2beb96f0b62c71de59fb75a8342d0395b8fddc6b0f418ba3833a932516f5ec709b98e68a419932ee3d03953426540b6f016a448b8fd74ee20ca52e3d03956e6f7a728dc64f1c2a39e729c0b61cd1de59ccb31cb8f40e54e4a5176dbfd9880c833336b197183f4b40b421aa5c7a072aa91ee1646083048c94571f46e3d03,
0x8dd9e4d12a9d11399154f38c9340e54662e50a72c9b936bb63c9f494fc2d9914d52d1d10fa09f1462e740e55be851e075d3cfba73225ca2b96ce6111292381998ff1df52740e55be8563ca829cc88a52b96f3f3244441feccd6418fd03951988dd9e4d71a9d1113f0e8a2b64e9b5ddc94824f15753c7f9700f701f23856cb9d03954d2260f7a70b5004f645edc6f1110c8ace5b388500d95cac649400e58e213726ec57658d35a7a8d3fee35ca4083e6a84704d8b1ca01a730577448cd3103b58d328fd9b2a35a072a324cc91bb3c9a8053a221d12ec83d18f7dbb4d4d9561581e5365fe4d8ae0ad8ab4efa80681ca91d2691307b8e11e68e9ec418c92801cb26e1cd4dd8bea5a971bfc8eb40e563767934f2a73a25cc7704449b26c8f8f6ff400500d3cc3c0d4d3db483cacff0ee88e13108d1f53c64ca6cbebba9d0678ce1cd93fc,
0xe58ea7bfec9f90e60e67f499a952965e7efe8ba0bf1f9145681b221c929dd6f14eaae2c7d13510a94717d9b7d4f44be8a4b829ed9bdaa52b01f04c920db13352a528212284d0328428a4cd20933d953ecc326d4e87d1a11448d501343cd03955caf70b1da45630cd6842f435404cbf340e57d71dc23aa491453cd5b272536a74b783e916854dacc7e81ca8446b4e16808bec7aebaa1634591d69d5fe8f37baa4596a16368e73d1d46483f22d41561d63d437eb8727e45d3cb1a93a3b9ebfa67a87b43a84d84ac95c8fd039547fbd385a2311d27f14aa00c40752fef62c4edd72648e1061872c2d5a9d8aee6d8f64e70e27d253f0bf0b6645355ca74440d2d461d189f1921dea6326f4b46941bc43e2883d4a294c12390f083273488b9d52a20c21248048643e9cd0fb5228f394a85b08310088492190f8a192d340e54a20f528a48a48ad0395,
0x5fbbb7bd395d22b475be9482690d83b51d5630a813c964079397a072aa4d4e754d2c3d6295f9cd8d745ef7f40e54f8171ae71dc31352ce4f780f96205f2f7f96a4cedd173d5bca735b91d27b0e10e773a072bebe563b9ee47549f67532841cd3f8f19b2475b41a77142681ca99719a53aef714209cf40e5663576f751c1cf40c95af5bc58e7eba522f527f1a15ed6fa064a7cc9fd7b6f44fc16a1cd7665bacfb76c1da3ce3dc4ac73d039539252e27687642ae295a51bdb3f9b2841cf40e5636757fce63a14e888de47c03df6f267988c04d8b98bbd195672f40e57978dfba234e6a4cedd173d50f3df6bd6fcb8bc3a7f5edc213f07329eeb2e27642ae450cfe6cc3284f7f5951289769ba532df7d72de2281dabd95727e3af97a072a4ac78594522b4dade29d61c7d13f947172353d1296cfbe474bbd19561427bfab7,
0x35e6f97a508474780a32a01f0d0395910de4ecc84207454f37ef9ae5209a5623607551b891971ca34b19a2847c0a50f70d09da8910ae92484082880d33fbfa072ba9a1fdc2d03908340e57dc2d06104abe685a42c434924669a072bee168308291925ad039555a56c0b6b207d0692588587c340e570f140652e593ccb82cb81900df1af3cc3ca23a33435caeab4b9878c3e0ff56c77c1f41a4a021835f4ab07c2ef3ee2b06cab82d312d0f8691c13625019a69de1dd59665da7987802885c5a072a540167804ccc80c791c10c2ad20d20b3be5c1a94093d15b1fb658d91de32a0d81506adfd77523bcb2ca1340e57de9d1e11cb2b5be81caac5293329539d5cd8f2917862b97b2b23d9fdf39a2df2c9f878a011d1d56fefe81cab9b329539e51e62390c511d68a40a01de0a06e56ca478c5fe97eb764e5da6d1574d56fa072b7b,
0x6e415632d160ab0a90700551be23c4fc3eebdb5fa072bcbf7a70b6fece199cd2234efb71504ac7094d0ff91286f2fb308b188e81cab5f11c79170cb3b6de01a78758aa8b52c5afd039564ae5fbd385b7f670cce6911a762a079ea67ed11d03953ab2505b5f8f22efcdb7806e469e4581d616a1c02aa1d86bf40e5797ef4e16dfd9c337cd63111af62ac762a07fcd7e81cab6c2db9116112855e5e81cafbd385a2322276edbdf7ca41349900ea65c4cca13dc3d8168f7f58789f87b291971503201561527248f0aba7675889e31e557e2b828db53e8f7f40e56e7dff7a75c6e594826926a32028f1c999a5acb29458efdaed992962b3a26dcda5133d044bd2e740e549f87b291970a032026e59f9726d7e3ac52932c33c03fc9b0ab173347cbd03953a20b9b37c2e06bcf30f289b0879569059069df6bf40e547c22fcbc73a2,
0x2548e9aff7a70b2904d235ceadbe59423756c6899371d8ba1cb1fd1ee498e3196634d7e81a562a03804a7e87b17b1c632ce6999284d039591dbfb3d3859cd5ec70111b6335f40c9ed7c9cd76bf40e571e45c33dd719352ce4f6bdb6f011793f96205f23d48e8ead6872536a74b783e98751c4fed4deca48eb58aa97a5f40e56fb1f0f70b9b6f6456c0b260e01561520ab67f1639c55ccb8475a2fc2e9099f75f7a072aa74b794e3e9168545a8beccc4d6d9fb6341e5c84603e1add46bb6c7c2fb1501c269e3d01563ee35f40e5763f70b9b44c1bc3d03146a28bbef40e547c0ebef4e168987a079a395518e0ec0f8681ca8e00e17bded3f87c340e56476fece9b94e16739633b35ef638088db19afa2a0d28381a072ac884f6a22d4f7a70b295ad86f8c89119a52376e271c6b4da9afa072b116bc2f1e45c32cedb780,
0xb3e64f207935df8b6901a072a7fdef4e167908846443c9cc88e888804dfd9d728e589889601dae1511718af8acd9879340e54ac0783dec4e693facf3d91b4f7a072a9a5ef4e164fafc6591cafbda9e41df0ab1e534a8948987dd27480294758cb2aa196d1ea3c9642406caa2f239375066df9d7239681caa1e7bd385a2519122a61135b38d033523969e68e5a48bda072bef4e6448a8ea21e6b0f8ceb8ebb40e4e4add49f947a7991184681cafbd385a2334d22237f673983962e045444a11cf2865b533e8da9843bf0395d108ff9a8985196d0395f7a7322454779ad0ffb6bf2b8aff40e56473984dc5c63888ad9ea9ec4ae970d45b5294c89471ad0a90778c2340e564e724add49b816b8d625a8d445299167ed6ce8888c5484bcdc4960964152e0d3c68dd6326435e36804ca934b31ad36a509a4c82d47d0e726825e36623ad03,
0xd49026dce9f29ab9ebb827e14d53e3c9a072a409ef4e164117b1e493b752e314a644bb6b49ab373ada08b493f0f21ad9bf4465ca7444093513213c1ab26fd10a96e26fb2a3c93d866df8f2681cafb9cd27f59e4f3d904681ca9269ef68bc358eb2c829a6b44cdcd7013827f5c6938391118d2401026cfe0f8266d93fe96915d2646b340e57de9ce6ace6013dc9e4cc71bc8cbc09df1de0b612740e542d12916060b993c89ef40e549fef4e175fcc4f34745e2aa2c8bdd8e1cdf8e6ad3b3ae318e0c83113133142042032103bd324cf101103265d515cc740e567bf7a70bbda392230f249dba8c21718a53226fecff2d68c4135a7ae526e2f93713a229c206967904d44c9cc93c1ab1344c4fd17d85a9a48197e892b6cb6840931d5fc1ac24a3f12740e5482081a9d6d881b50089905a8fa09a0d28d58d98af264d03950b44a1e4480458,
0x1ef4e1688c27dafcf38f00f301b6bf47e8720ef2bfd03956d92dc1b63f7a70b760edd5f1d590210d864113a072b8ee18edcefca4deede4ccbad605d51771f94a3873b653db27db8c2b429f1236a7a25d973a072a271d0b9f4eefdfa5daf49c4ce3c8b862c32e326a59c9ef015ffcb102f94c4ead68899358439221e6d60133a072bef4e168b09ba7e5ed3f913873181909b5f645440840626ad4aa022747a1d655c7903fc9be81cac6e63ef4f268b0d3488d7da2b4da2e12010e3e079075db598eb792c210ed29dd604558ab0fb875a63a072a32def4e759894858a6e9924cf69006448ab0533a06724add46448ab0493a072a49f7a70bbda667b44a6fd151b2047e651190087d85a8fa133a072b276ea49c5c69fd70079183736fcb5932408b94411faba699d03951f21eef70b456208d039540d2d24bdf8543a,
0xbb76aafd153ce70820206c5a1373ccee1228658c98ca0a0937d21220c486484286196d246492748e8a57ab409bab62a42ee33dc4bb937d039517411cfb244258f7a74765463544568319ee25d09bee2742dc14beac33bf3b73793a93b30b67dfb2ada173f79d14d89cbe15ba5daf2b66748fee740e57b74adb7ef4e17674804dda2528d95d9f422aec041cc7d284c8a8a97155a56c258a5f40e5497efa5c2d376d90f3627edc540709148a26451fd3ca6574d9fbf40e5494ae13816f0e582d9829e379674e46f044c6c8e11232e810fa072b23b7f67480a7139cd0e13651570e5da6fa072a4ad7b87364e6aceccc9b79604cb7663bc16ca5f40e54e494a5176d7b3272c739378a89d13dba569007d08aea6ec0419f94c7d284d71b5ccf8d88893efd03951903efdc2d06263a072bef4e1687086c811f7fa740e5763
]

private def stream1_1 : List Nat := [
0x27b1dc5ee83d21c831c23b8c552bd039577e76e526a76f231a665071c026d37d03953e0f7a70b4dc92896fece9004389df35dbb576e2a08a9063858ab841dc256798cb7a66284d6bab687481dd7cc740e55d705fdc2d063af52a53028856f656476fecee1c56c528f9b6598087d03956dfbd385ab643aed9939639a9b13f6e2a08a45145470b1544a276555b3a29b56f40e55c38ad8a53dc2e3f1bc66044c6746c8e110e539b21f40f1dc31df9499db9b717664cb76af975475a62070e2945f28fd981b2ed87ac7d8e129f0e649d03fbf1d37b96bca61980ad937d0342a6e0d925775fba679c7342d97b53858e5a8ccd37d665761b98c91d3d039570e2942b6f7bdc7f4f39a6ac93665bc9d98cb16c3bc24e81ca9dd1e03a97bd3858e437922238715b6677b8fce69ab24c1bd039591dbfb396ce58e684f4f7b53870e,
0x32235a2edd5193b84ae1d8bddc39879b29939a68c21e4dbc87db40e55883de9c2cdf0df95d0de8a262136af427e66835341926c9db507a078f23f7b3b26ec403d1b89d095b52fb2b8affa5e6236cc80c943c83d0773bcc3d426685287b8408bb1682441f620c664e8949a6c7f87c199263a072b67480a758e31a66420cd03954924a2f70bdffa281c409a072a3fc8547ca75a82ba3a62a8a8ba2d5106b403fda072bccf6feeb458a95d0ff2e513c1f6acc3fda072a72cb18b1def4e17372766438a1f031a2582ba062072054647db4d095b07c340e5564a01880ae0843de9c2d8d8df8df19939658c4669b16a590464e645d0a2c708e88aae910e418e151d3d94e07a340f1f979152676e1e46766203026670f57e1e4d32e58ec3d992945d8f2681cacc59dbde9c2d88137c737c37e574664e5a6c4ee00af5cca2224010e8a90695d0731d,
0x4edd65317bd0395a5e63ef4e1772c8036c4cd7b1443a9c76a794800e1c381878b42eccd1128d16750c8b3210218118d11f15d5910410282bb9d03954005a8f7a71551d8fcbd350e81caa64791372b8f7a70b67621062037c37e665ba8e596311991531a9b16a59069e3d8e651d23b19821cb8aefbd96422f3152e93173185ef5910a80f69422d07b89bedc9d4e3b570e5da24ee3809ed5fdce81cafbd385a2322b5f677d956fe6c1275c62089d03953bfbd38363ec9b9f02252008735d15bbee4b2ae740e559d937f7a70b37c57437e6e81551531031a9b75813b6d2b4df40f1e4492cec9bb10037a072a3d03ed41fb9dcf83f506cad8a51c3a3f6606746cb3273477d03956bebf74fdc1b3ce39c16c168538bdac72016660de81cac8edfd9d20087a713be68a8ff7ebad79077b5383ce3c020216c16a4021fed0395,
0x4ab645385cda2c18966649d9d90f3db3243e81ca9cb1cc7bd385cd9cd1c509e76575344567b938cc2221780b60cc681ca8ab10f4e59c5911f9e5703159fd5195988c1de94386634719d678ca7043e81ca996bbf7a70b21d11b55b3a401cd4edad342eb1c63225382c28dc7cb55d03956f2f7a70b444ccc8d85b0e735593d098c2e04d8373156e56807f55d03950b45444ae641bd9da9c34d0b6681cae3f2f22e18168c0efc888de599c998c4dac40fc2e513c13529121a4cf7134c21f4ee8874af40e57dce6acfaaa57aae81cafbd385a231964511de81cac6e3bf7a721ccb6f244493cccc626f5556898a2522a733aae9df1de0b610fa07272222364e05bc68c2764af40e563677581f7a76f244493ccc8d8c626f5556898a2522a7331dec57aaeaba4f919a914c759009986d8f68a813716ac3cebb53de2ba,
0x122e19ee16efcdb6e421c93419894d8ec0f422c22a76eb543f0b944f049ca2049d956662f271b1c674d1408c0938d38cc8d43a23d1b2b1b9da9c1c95f7268a83b1b2b99c6dd68b0ccd07a072ac88ca8ec4c94d3def4e16c3c2d509a2b2648a26d124b3124ce6cbac6f8b2093a65b5b605a785a88a276590ebd08ec16110fa0695eaa43e3c8b863bf2c31273315cefc66276a7078daae81cac6e9d111b91161998bbacc41d39b5881f824e5ca24e81cae67ef4e62536b103f0b94534d626a2783ca9f2b436fd12fa198d039521fde9dbfb3a4009ce59f3456762d859c5906351f9041e41d703159fcae951b334021f83c82324944b0dfc87d1c675e854e0b0a371f216cd0395198f7a70b21d111bc911b339316c3122369b06c72262adcab8ad00f90fa2acdc843925996ea75e85d35c023075c1767e35021f40e569d441439de9d3d03,
0x4a9cb1d153c5cc4237a794ca5aae9f11f80a21d740e55950ae3de9c2ec6e61fddef7aa9d76a574eb8d8e01dd119126bdce81cab2246cae1d8bde9c2cd761e4464c90f99a2237f6770c39639a3989da4e16514c67ecc1475c03222895d151128e209601d48145110897a37ad6c5945853b68c35f5127735c878de671bd3bc64a16a3d43d8e9487d039564476270c396f7a70b61e39a3984cceead271c70a619828eb808a944aed908947100e884b844a46be81cac6ecf41d3fae8891bd0395d57de9c2c922d843b6d11ace3b06b8a80e01cd366372841c6d5740e545b076192a9db7cb69e6ea16a310d8e6c5b3655bfb389d641630540473da1d8d03951d8f7a76fece9002739a4547087005b05b340e55b7cbf7a76e46ea454c426f631c21c016c1d87cc7a07637156c8b60b6681cabae83f7c54e6876340e571f97,
0x28943e81cab3b1c4b11c708402d057fbb62d05c47742d98ec10afcbc1d2f0d8105a3581886884d13a5d0395f7a70b37e37a37c6c9459970e4551988316cd03950ff0f3a8590e44842ca0cc0cc102d1ac4162360bb67629e3bcc3cf3d0395a1fde9c2d9d88418810a2d45c43603c877477d1b37c37e1689b665191c80e28ae79a2a419fe21740e54a88a382e3fa78aa7009bccc8b56cab7f360931215740e570f0b28eb11b01e48d9be4db3243ac628321740e5755c3ca53dc3f28eb11b01e46565d90646e6c87216a1db27347bc6bb3331906adcab8b40b5c4b143e81caa100aab19ef4e16cca0320d2d02934ce4a143a0a20715e63478a1f40e55be85a1d5c29d0189426705d051060af31a3c50fa072a2a9122d47bd385a0749d990c69b75262ba050aba072a930925ee172a93f17a0c10fa072bee534f48fcd7d03,
0x1dfa3a23b37f674f65ca6ce1c83eec55188e08d13105a35434f1bc76213ae522b0f26470bb73ecd7168b15d95e3273653e24d6315188e131129a55168d6ce6665a86db647993e24c5a34a38a517679e81cab7f37ee16db5bc3a239675a8bac9226229230ee7a4a517d89407089f1cef550e81cab101080b546fde9c2ec66cdf0df95e95d04ecc88e2e9cca3a24022b438e151d3d9f554854425842ee2a52877041d0fa072a36d4e857f97e79d0f366211b41cc72ff40e54a88a382d7fb0fa7eaaca4798cec71210edb10284556f816860816c37c2fd997202ff4511818868d10d4baf168de1b020a2681cafaf61d385b328c06f98ea1d95b16421b03cc5a0ef0f6b0f15065621cf79b242c44d43a10284dcaceccb3d2b834250fa072a731ef4e8cccc86046345750e81cab2261fcbc8ba83862697bb0f59eac979fa5d1da87f4dfee10a1,
0x2c48e131129a5550e81ca9c92a5617eba21499cb1cd4db65729378f18f20fbb126e5464c4238eff76a7e07c5a994740e55f5f7a77faa71b9b13947b7150efcf81009000f696936a2ac8e84c167689c4364aee388ab0afae81cab3b1c4edbdc2cdf95d1d96ccbfdfe81caa7b7bd385e56325dfb3b2bc1bf1da1be364a2e1c8a90651d03953e03bc5863ca5a4f7a7f5fbf2ba3a13020122ad1dab658571ceff40e55883e4f3754f7a76765f28fcf81533bc3ca156efd1d11d8981a29ec324805b56cb8e58b0accca9e8de284ee8a2a1db9ea1f72012a7a9ed4f8953d039542fbd3b3b1f00b446e6c4e2d8959e527b0ab77e3248e84c02d56768a2a41b0a53c58d4f7d6e35467d740e57b715016af7a70b454708a38a52c48321d166322440e43af58b6681caa4005a2915ca2a4c2d5a072bf279baa7bd3af94d45a12b3ca156,
0x1a072a3b9ef4ee1cd94f85c29b5bc3d4974365f625027d318d881742eca9c51c34dc6f40e54a28e497d97186484ccfc82d15855a6d6f1391388f52426ca9f2593660fa12e870a38bec7983d4a884af332a38ecabfce2776fe6ce30e19071339994e2754dad3d391ffa072b1b54c2ce29ec7102a1dbd9db68b0cc9e6ea83a9ec9f76a671d676389d93b23c471d0395e5df50b67638b103b2bfddb1446068da7b230656324ea5eb9da2155facecc9c2364d20d93af8de9234666a885d150edced8ec25f1bc6cadc4c7eb3648decab862c359c541b68007b42acfaecabeaa18dcd89eef16c42a7b33b0fd0c51f015b38747fdfc7eefd039554dffef4e168a238f122a15115b37558a2a58577ddfa3f5f12b670e1e228aa7a072ac41f279baa7b85af933b53e3f1e23e04544ccafe23f45785164eefc709426bae5364fb4f89358c30e546,
0x1a1c4ae053cbdfeb7ceb82ea3ba9c6a269c9756b97effd0395644762f7a70b97a761d41cd53e3d527b39890aa9e40eadcde48a0d9109df719a276eea44759a96495d088e3a072a71fbcb121fddf9f273169b077fbff6c4cf2aefbf40e56a3f9fbd3859d427a1cd49e9fb398b4d8389dbc87a9b211405d2fb1da17edddd78fc13f2508ccd70e3a072b3b80c7e6d8939ee173f99f1b86ed129ba8c887a9cf1b9fd0a81250fc1e217fa4904a4448785bbd0395a70b57257424851e81cab2206e3fe26ad3244419cbe9d201108c887a9ffa072bef4e7513b80cfeaa4cc4eba5d19f9f96173f40e544fef3662862d176ea39a91cbf40e579f2ff7a70b378bbf40e55d882d87933564bcfdca8f774b97f77e3c8b043fddf9499dba36de4ccc5dd6be5881d50f35f2676a7c7ff79c47087353e9ccf54ce9c5c610a71,
0x5dc766305b45e03243a9eb9ea0b6681ca8b451fdc2d129130c6083a3e8de0f10ea1e20b4681cabbe0bfbd385aab20319c41edbfacba8dc09f2ff40e54b3933f79577bd38c57f5d9d41cd49ece5faae0b46eee58759e35ca298b63791780398c2ffad903a85bc4e42fc7e02d9a44446ca9d3d2e926ba22d1acc5df99c45681a59752a7a072adbea69c2cd790190b09feff40e54372fce34fbb91111b0f02841777cce0d690190b37ff592e5e85fea4d25d6fea1d039585c023514e1688085d8ac1f04cbd8e3a072a1bfbd39d578d7281f05ddf35a33840672cf597fa072ab81ef4e17cfa8fe69e875073527b397f2f3169b076f26c8cad1405d2fb1da17eddd728b10fc09c8939dff39ae291467cfd03950df46bbf7a730f773aaf189c8306d160bfd0395fbfdcb121fddf9ed685852718e8cc58e6888acfcfd0395,
0x3d51bd3fa072affe7fbd385affdf9bf1cd2df2765d6ce751e7dde136623123102f0f1b646c6b9441c7e62de7d03950dfde9ceabc627f3c7eb940b9a6bcaae1b03bd52ccfa63f5a0a20d15e335826c8f3e81ca9622e03b3ef4fe705cc481e136f291b647a6add19906dbca4457d4aa079f40e567701a8a4e7bd394b1641e5154809ef97dfe819c92b327353b80d44a59ba8b21153caffa072bcf8fd7ff7a70ba8fe67347516793ea6ab9dfeee755e313ae514d5307a394926b2ecae6305e05b4405e9a2973f40e55bca9c2c751b23d3cac772334484502b92729e3766a548953d84d5316c2b25d98c53d269b7efcd78d1ad7eff40e54379b073bb793645f795a28427a072a1b9c753f7a7ddceabc6b940bbbeaac80c67107facbd0ba897d4f654bf5ca9b16c4c82b25d98c53d269b7e89b81a617b45ebba846a7b47292,
0x10fc4ff35723782cc91e86fb2c457ab1fbcab855cdfcfa072be7f7a70b89ba57f97f7e2d8751098e7e3310314edd131118753cfa072ba9858f7db9e50f12251f70c976fa072a27f70bf4d3d0c588345806c73dd4c7b06c649000fb878bd3d0395a70b458444f4fd73da3d41e2d4f40e567751f7a70b2c82cc49cdaa2c22534d03630488c898dc7585b340e56476fece162739a9dd45a68335342cc45444ada88e7d5dfe81cae871262def4e172f9befecf09f1e750d9a8b4d29a22c4bf40e5536bdc2ec4e69972775169a0cd4d0700fa8f09129a5eff40e564e724add47513ba8d3e598bf9646d73fe3dbfb389f9ed34381df9e47c8a61009851e23ee5ff40e55a699999a9fe7d54f62784d0c4bca8caa49656bf7fa072be9f76625207fe81caa6d7bd899114c1e79fa072ba1f74f0314322dacdd3e5a4271f2,
0x2eb17554ea30f0ffc63251fae514958b201ef7c555957017e676634980acaabc97519c52fe3a072ab805894e162d9bcadf1f802eeb9121995c6d741633eebc6a5d4325a072a3254e17a1c4ae01266f99fceeb0fb0b1bd16227830c58fde5761a2ae5bee561ccddd777a2ece6740e5555e943fa7150e6677519fc03f15be6627bed734ee674c50c59ba893a67c6e044c01d0395fbfde9c2cb0875b3f4785ca48066277d018ce085be3a072bccfbd3cd9d418b49f99d03955ffa5f7a75570f150f67993de5aa9b640f194918818a4d464b677512966b4f6740e57de9d6696c2fbe674ef0f29555575000f6955e974e25fae517fb63bc99e794525878b66aef4661f2fbf9bc61f2cc5ff40e571f97750f70b78dd61f89fe66f059923d096272d8fde55cb7d9bb310aaa80a6deb97e81caf9fde9c2dd41e375,
0x36168b1e7d1c2c3c4fa1d03952c0f74f429cd73fa072a4bcfd3f9e5e36dccc4dd3d2aaa2a01fe1ff1d0e66b8141ceea357adf72e3ac491c825e81cafbd3ad12cd1240eb2df507a58461d8e67a072a3fd3a3c23b42e0e391ba3c496462740e569c2ce3bfe5b0ac1340633821685f40e55912af75c173bfbd385c7f879131254ceb708f18edd482c3505d5d7b3d19855fa3527c02351a6946cd6b8266e11fe81ca8d46863ff7a79dd44a60a58a10b22c475b46b2c8f07d5273062dc2ecc4a3dc1b8cce695a1d0395a755422c4903362be17d03951923de3ecf7a75be23024a5a23462481a8d03956fe6c13f1f731424f8f13cb9d414b4efe3a072a09d0fbfc4c40a5bc6313a8f8e81ca82464bde77512982842c8de4eb87391e3e3a072bef4eb44b343a8325a072bccfbd385eef233783aa39a,
0x36566c12ca620c18c160a2cc65d039527b596605b05306328ba15c4766253654060e83cdb399d0395a70b53c53260ef59ac08fa072b35770a73120717ed03955c84f0a74eaf99aafa2e539a3317ad838cd85d3655bf9b04b098818a2e47cd9eef4be8a14e684fb077acce99740e55d323ddfde9c2cea8de1202eaea07503a09a527f193c7833fa13ccbc501551502bb2ae016258ef27e04ac23a501df10c7ae0bdc505a5fa072aea06714e1684080debe81caac453ac10bf0ba1f80a8681cab2fbd3adf2ab4d57282f5160eddf77a36065d0bd976dcce0baa2b0bf40e5454197dd5bbd75167720ecd81975b70fe2b0a99f7afabc9a66c0a2ccacba072a1b82eebae57bd3ab74d43f31251607772d4876c94102ea33e1a8a86b2e5d85d4ee41fe8186fe713e564198c03b792287ae2fc2e87787e03352fd0395,
0x2a5bfa900dd4cb091ff335c09fd719770733c5d12a9d766234e4bab5f374be5df40e55bfcc99f4ebbfdf9fa5f2e54aab56622ec40633883d77d0395174a74e64aa75bae93c55d6be6e97dcceb5a67eeb2ae174da799e3f838bf2e32e5456cf4812ea1ff40e5577a79afdeb9455c5a8cc4cbdff6a03c23c43be694970f53d74be262549a60ffa072b6f1fcafa9d6f8a54e66a8662222fd82ae52aa554c7aee28c82c4307b077c3dcbbeb511e6c4ab18774387e7f975165d0395588a7bed60a13a072a6314e625a35d95619fb2b360961f1a7427d68cc58c629ec1d0395fcde37587e9c2cdd0de984399e1612ba6826b19f9fcd4b0b8740e545fa70b6560f09494266a2fc52cb7d6760a6625ba60c536b5d83baf36ee1d0395174a760c4ea60a60cd4b3983b2adfb2b2ee669e02ff09490bfacbc25250917e65,
0x46e49c95740e54cf6c0a70784ce3b0f554520afc19a81f62554c7b5e68d489478af662ff81fa072a5a867b6053e8e13656c2c3d989ad8f0bfe4b897debcaab503cbb00fd039551ef75208cd7d5799740e54afa9c2f6a9ccb7cbb88d98b794bea94d0905b83b15b3d25c2efaebdc1b8cce694d9d03952b02c0f70bb15dcd53f9740e69abace6300f09e1eaab6547904a3243c97c698a95de81cab3105f4e1680843c97c698a96ce81cab7f3609154cff7939843751d41c83676b512cc3a465893b16e266a68ae1d95e14d21d027b0aeedfcdb598a375305af40e54134f6b31233fde6b273086ea3a86cd47ef2ae2d46b6e65659aeacc5211a9af40e573fef4f519daee8a99135a7df352d42ae5ca6b6662e65bedc52767651fd60977d6883c2e6740e569ffeb2838cdc43bd673d46f21be554ef89709892fbd734c,
0x267b396d369092c5b708a1458e81ca86f1f95f4f33e6e82c1149e75a582730560983a5f21813eebd0395b8dae97c1682c3567a2ea08e81ca86feea4007bad27ae36ba0b75e5d43565cdc0afd03952f6a725ebec94e64300703f655bf60b0740e569fef4fc207caa8ad4677356f844afb38d033558f32dc5dfe1eaab203362c670ea5e2604563fe81ca99fef4e0f099d261eaa8a46d4b5973b4657b5b23c2cc34d15fa072ad78c7d3a8f15ecc5ff2bf571a2b7fb3d1750459736608e81cac9ce7829a4ff5c6da98416b59c681adac7995966e268613ab537f40ce5d38b30e92ef9365866ab16e2e6783a072abbf7a7939d44aba072add4bbf7a70ba8cec0fb396ce38e401e552be5bedab317057737033e6df5b4184b883c0fd7bed74b841e34ad6f83a072b23b7f3530e66aa7b1e65609aeb0f1bc,
0x12fbf3d039578c7e66416dbea6633465228ce263d9e512b225237596f1d03954700b1b245889edc54889f25e3ad9bbc740e569c2d1b11106ca5fa4603a87a99bea5f0776ba911a64663fd039560a5f33153c5eb542ccff6960fa050b983a072b4e168648094bf599c3af5a689666c678674bcd5f40e56636df52166d0a44b1c667948e08b16592f42b15a5f70e81ca92e5ed74e178f22ea17589fe6f187cdd1df9841c93e57d1cd2c49ed68c14c1823b0733119e1b641ed7a072bf2b7019f7a70b1f483cdd8de0da983983182b156b4abd8e81cab5c4c74134bde9c2c9ec3c29e8b819999154676dd4c175adf58b313af1f95f4cfb54164b85df5bebccc1af40e5797cfe9c92eb2d9c71c803baf40e56ded814e0e71c576577d9881f6c4338406dafaf7f4b875e81cafbd394ab7ccc4ebc7eeb,
0x2c972bdba948102102b513a5f61e43caa92faa68d351340e81ca8f01587bd39d41cd2e827a49ece325adb0c427878d81de10f25f47e670a96dcd335bdd6cac148bf38cc67718fcd1bcf878d80d91de23712b6b7b2adfcdefecb8c6a3078eb34f0ab1f72001fb34b07ef32d7507c1fa072a3c1ee9e89fdadf8d738eb36acbe81cafbd3859916b6312bd0e10212dbd66704beb243bd499d15fa072a324561eeba04f92f1d632c750f535bd039504a747bf8d15dff40e549ff7a74553a16fbc6cc4b944fecae8e1fa8cecab9ad9ad3991cc1c683d7299889fb3a402c61ff13fa072b674e17879de1df0a31351ec25f1312d4d31019524fe81cab7f360997fbd98ae0c134d61e7782808b43148f4dd08dd07e81caaf12647833fef4ebc8dfcda7a1d42e80c949fc79fbc7f30eddc92f90a86abd10fe81cad385a1620313e35,
0x1621d60f01cd1d424045fc79f3ce1f4307aab2df0d66a324cf47168475e20d033ceaa90f13f5910a70ce09edbea7a25f435d03959dfbab7547859e93083bb5cbe8cc9b783f59113492f89ef78776b97d19936f51d05d793604be67a9de81cab096a7bd3f249f83e769d0580b7cd488ac9c62cc4a4057cabc3512dc45b92fb0cd18b0f88e8186e07fed27ad7b8a5f20d0d50c213c3c87955a8e81cae8fdf5b9dd4497b38d032f73215c44af322a7b7db887f2849de81ca96dbaa9d60b0f88c4740e564775ce629c2d481989023d657582c3e2215e81caa5b7b99c28e7afd7a07276ea7fbafa072aeb857ef4e16d80a40cc44ba044260f87b610a02aad6c43dcca5f34ab5a94fc1b136a4be95fc1954a71b129ecb815ef095ea4519af9b370740c95ba8c20c8b6bc175f78547a335f36695740e57f3f7a7,
0x15f99ee26d069868d756683c4c3c6f84e800b1dd74920941682ebba32c65ccafc67926d06cd17d3f0f35b5cd319c0f130f1be13a002c7a3d0395336a7ff83a157e65b582c3e6313cd7467c19a67275a49afb0fa3a8d1d4fd0395939c92b7527f19122a720ff5c618d3f4657c59e76a9f8995671a08cd7f06d09717306e23685445963c225626cc3cfc84eb1c5e819c9d233932c1e740e54e62ece340e60b2ce85b54caafe0da10cd9b88f0b0f98c4f17aee8610b91b58bd03956ba79196a3517257299896fb4658d1f93baedd4b8cc107d862ad52a8967938bc3c879556bd6f2138e72c717a9886bd19abd03951e0cffbd39e70e751276b56e55c55605daf5ac6bc2cf45e8d0809aad35e81b59ca02ebc9a78eab45e55f6bda8ab633d34235e81cab5fbd385d5c5b0930a5d4a71d407409f11dde02e9,
0x681ca8c7de9cafd1adf22a52dd5989d311afdc4bd8b93f7fbd039555a0b41691ed4dc95c0e2341fb88e9687ecb93af54a6148f40c3799db7416bd5509525b2e403ff6e9d2c65cc
]

private def stream1 : List Nat :=
  (List.flatten [stream1_0, stream1_1]).map (decodeChunk 10 256)

private def exportData1 : List Nat := [
0x286853c1503b9,
0x285a068463ba,
0x73e0904483bc,
0x170540904483be,
0x1c4021310109a291,
0x30222048244820d,
0x220881140848292,
0xe11022824483b6,
0xa060d02f41450c838e,
0xa02084050a3bf,
0x464049044683c1,
0xc10c6008906816e,
0x883a0d4090494314111145,
0xd064d029a2868113,
0x66028a1125,
0xd70d02141245,
0xd41a020b4041126b,
0x635e0441305028282,
0x84205a0920a0e326,
0x303014020a409424172,
0x30204a120941428b,
0x3810a40df04884504834d,
0x3160af81450882a5,
0x28a3481628380c9,
0x38e383c010a827010d,
0xcc0105028107,
0x22630142448132,
0x34042e026902b4,
0x38b1944850229b,
0x3c0f80a08a1f1,
0x138058319af001008455021285,
0x72180305042828212e8,
0x1c2404509590184,
0x14060686414d1212161c0,
0x1a1100402049010212e9,
0x540902d0a100408882eb,
0xe18a4120888129,
0x305c024e8299,
0x5805190580b02ba,
0xb861012106824d,
0xa061d018a41208882ea,
0x2251a1465265,
0xa153029450882ec,
0x5805190580b00f9,
0x4c16901424482f4,
0xf0ce200850482f5,
0x1f8144850cf,
0x91ac0a1320cce0e6,
0x140c3a0ec1208880f5,
0x17d01085d0d6027,
0x3a0a448224e8092,
0x291640224e80d9,
0x36d02845906705e,
0xe03050d05020c7,
0x3204868b830ef,
0x120420c12f025068110,
0x240a0c6a04a04341711a,
0x150240820c82890a698716c,
0x20903d037c177,
0x1208a0a123511d,
0xc1a05a35025068181,
0x638030347c120c81fb,
0x1148210208108480b0,
0xd0a430a18e7,
0x707c010840b413a0e0f2,
0xd03088345901e8,
0x600804810930631f2,
0x2e1f404893063251,
0x2d0820105a68,
0x34e0208320082241e7,
0xe4c020408509a0b8,
0xd14287891a286816b,
0xc8851029a084827a,
0x1404520d45c09a048191,
0x1e1428220984b0244,
0x54a0862241bc38b14482092604138a14259,
0x121a08a0a81449a063c38a1421e,
0x1c17813010425320e02b,
0xa2d02a21042081010d82e,
0x50be05110942808ce079,
0xac0542c13013e,
0x26512020408509a17d,
0xd03088010020840e185,
0x1e0105068061b806038104,
0x10c2f81450c8144,
0x51902084824480d0,
0x582be06844809f,
0xcd128145d0028,
0xc57c04a1214194f,
0x1034050520a0a45153,
0x4414f029a0848170,
0x95f0242448196,
0x11414168805012c,
0x668605c099021199,
0x48286880501a0,
0x345c305020f,
0x4f00c254c9040a1819,
0x298907d0022,
0xc4810435025068026,
0x1b09e0485080df,
0x30d60508c8114,
0x6d08c01c020895084811c,
0x2c24d0a108e141,
0xe0a10502c7c08921048151,
0x468368a42049254520882196f,
0x6ac12250084b408a141fe,
0x860e8141094d04083183,
0x26dc0a09081d6,
0xd3824190044421d,
0x90821e34322e,
0x1cfc09044823f,
0xca14813050a1254468131,
0x5801068d0cf0b8102,
0x110448104250485048061,
0x1210811a4140d5,
0x60e0208e806f,
0x1214131c0c101b,
0x3c2206a071c0c103,
0x986103421063c7020,
0x14404452121063c702c,
0x3a0883459002f,
0x89068150038,
0xb868520900c2f018f0380ca,
0x1e815050a331f022140bd,
0xa42422145a80f7,
0x482810504282821101,
0x204487382056,
0x6c2480c54253244618ca170fe,
0x76050488684201d,
0xe8220120508c802d,
0x1231298144842448077,
0x9e031895325a165099846,
0xdbf02c807016404e,
0xe845029a2990670a4,
0x2aa052424480a8,
0xd50340b45900b6,
0x51d004120a94d0a0dc,
0x1c78c6814040905281008610970cb,
0x7e014592904ca29816,
0x48515c04a088803b,
0x20ad80a42448072,
0x686414d12242c0ac,
0xb41a3413468210b1,
0x1d8090420a5,
0xa0c01b00a1,
0x1b211406240893811421052,
0x2412a86210b2,
0x68d0a83b022824480b4,
0xc48ba0318a0888095,
0x58283a01061d0222844805c,
0x12a0282448080,
0x112141811,
0x58498021,
0x1680106f821028039,
0x7e06dc781284803a,
0x8901060831850,
0x1088189c0209a044,
0x3104058319886,
0x341c046850234109c,
0xe6028a040c6e30b3,
0x2408204a40a284b06362300b,
0x120420c1270508c80ba,
0x1f02409270a4723051468ce0af,
0x5412250308924813138201e,
0x122908042a29023251835,
0x88905414248a54037,
0xc812044402128503160b7,
0x7c09025a2d022128503160bb,
0x9025a0888142212850b020bc,
0x1f024082168110944103160a9,
0xc5818509a03c,
0x9450304e08e,
0xa14c022d0b458318b5,
0x968041628444a5142a1282042,
0x4d16c04450680c1,
0x415b016844809e,
0xcca2942811410c6,
0xb07c05d04490480d1,
0x1310128a0920820d2,
0xa40640905d0ce0c8,
0xb0ec0e584490480d3,
0x10b0b81d06582492a29145020a6,
0xcb81c0a0cd0a128480d4,
0x9140c610e01c,
0x14251a04518e4,
0x686414a084a2424008,
0x5c1a0c81b0d818,
0xa81204b4590024,
0x704278241529450209d,
0x21238e38d0514914502075,
0x120a81a0a81250a8480a7,
0xa81408d0a28480ab,
0x1046013821820be,
0x99c0540a0a0944280c2,
0x244a04a84a28808581f,
0x9214808a0428902017,
0x2a0682a02508a848025,
0x222844b010d894,
0x848408b0b8e0b9,
0x2690124894d08a18c3,
0x5a1902844222222a115184d80c,
0x25080e0888941095403e,
0x168886c2950a1405a,
0x128490540b4115407e,
0x43402050920a11408d,
0x20402043060b209250205f,
0x68058050101406151250a21c5802,
0x2123c6c174124003,
0x6020248083828f088945164006,
0x70124041c12044444a5164007,
0x14242c11a0a284800e,
0x48268e2b0012,
0xa48208e16044234124014,
0x2c85850b0445021512401a,
0x52180c7812950ce023,
0x48320684103982a,
0xbd024841039834,
0xe0208104702030222128a8a888cdb9830,
0x68284824174124041,
0x190508884444b12889cccd845,
0xf0142810450a051,
0x193008504805b,
0x9e088829c211129209cccd862,
0x9f01a19028442222212889cccd853,
0x1c049094044946439863,
0x5a2470902491411124064,
0x41090b81249451512406b,
0xda242a0a1294a54066,
0x441a023c28a10444049,
0x408060704843412403d,
0x728a06045a15042204043,
0x161424128a504220404c,
0x1700e284b2141800,
0x385010a50810a34004,
0x4f80d108111084b2909250cd801,
0x6104082c0c2244491110844846e300a,
0x368840988844b225124958d805,
0x7c010641e312950ce009,
0x1d00810c81c2592444b8889266e300f,
0x18632045068010,
0x420a1891a8a088a0a84a68410d813,
0x80838420a192214033,
0x5a2478283131108964b5124958d80d
]
private def exports1 : List (Nat × (Nat × Nat)) :=
  exportData1.map fun word =>
    (word &&& 1023,
      decodeExport 26 (word >>> 10) 0 (0, 0))

private def stream2_0 : List Nat := [
0x17b89a52e56be857d372d65cadc5593be2d729b09f91c48a10957309ebb6aa5885ba5825b67dc7d04dcb7893162371564f24afc99f94e2db53d40160b9e508f50b74d54494fb9ecf6e77cb05acbcb04fd1b591ad932d37eb05b8ab2a00fc44b0158265a51e6fd60b633014cbdab277ad832932f2c232d6b9038f3296e2acd7dfc182554fa500c9f84a738f010864dffc51b9a2b05b8ab3ee09f1e3ad82711d14be719cf91b4d33c1553eb1877273f802daa632d5479f99f81a19939f719c90c9b995237156600226554f8c4a738efd5c991c024072903282d41f867efe8538b6cca54fd8d6a6a5b1ee2ac85b5a5f1c876a935449cdab2731fb1c5e4da595c8f43e30ba1b2be77fb1ee2acbf01cbc44dfc4849609e88ef95bd8f715675535239548daa8072b5949b2d2b96c7f1672754352d5b06525aeaa6a4ca5afa101d01da508528bb7ea7ea,
0x13da0016d13e3535c33e41e77e57c21e21c3b421edc5597d4afc0929c9ae2105c6eba796e2826e53913c96c9e1aceb18b48af952d4ba9b49e96769adc5592de25c79ed0016d0afb6bd7ad932d6ac13f316512ecbc5e6c4b11a6fe8d2ccf960b49765d2a92ab7156413e330c6c4c7d19873c717d72bf359e5f7cc63b52665b4a7b283ea20e1f712f312ca7cf7156413e30a92da29ac0a89633c98718653d839fac13c73ab28f48eca0cbd2fa636d42bafcca90cbd4bafdc6b05a59898917aa46e2ac827c69fb3c1552d827113cc3a6b9fc0153d522471fdd11f5b6a98ccbdaa855419479ee22f3620aec023f92da60d020f9643ff1bd523715657fbb757164a738e2370e7126c427ec7238fea90b0455513e7b822c461d728a59695281734abd6d7a1d2f90610086bb1ebe82e63fd02eff0cb5a0f8277a96b36eb99b8ab2b944a73ff54a,
0xc30c3b46b08cb043dab352b6ee742b10b08ead19c5d369692e3d790f10f6e2acbe772729912f9482d46d59416d16135ec13b85fa9771567dc13e338c3a291f3da702b6357a96471fe5f3002fc60a643e6b0896c500b60c919fbeb35d3442636d42bae9b200df0b61ea2646e2ac9cac2005ce1a30ed1f3d7cdb696cb10ead19d4b1f6aa2c81a93e6d133a640bf1fbd8684879a6aa5df5f5e9151fdc5596aa5b275625392c8b8f6aca08443527e5f2be0acda0cfa2e43cefcf54999ea3aa0f110f6e2acf8d2509dbd6f9ad921150e991b5278d0e8d3589b22f678fb9e24c2ca26741baa2646e2acb501c8056123fad94e78931a79a95d5a67b8a4c54bae24f8c96db8ab24a738e8007e0ca119ee2ac827c6f68f8c798cdd5b1ee74352b2834d6d50025f8bc7d3cbaf4b66aa21ea977156494e5081089d76aadc5592ca2539c7,
0xb212a89f3689ed481399ed802f4499a556e2ac8ee0f4129ce39db2192669cdb8ab29c04a7252cbc840b055fb8d38371565e09ef094e4cdbd7bfa101645c64ba706e2acb203286394adb3af9faecb68a88af82b4c8b5d008cf9df9638770ed9ce13339cdc55959426c253975ea7ad42702c42733284da9045cbf1ed104a4d5c95c0870bc3715642d6a93b9e6aa57b025398fcc316a1380a409b1bf64005d6126d5736a48917932f0540572f88d610b21b1e10db1226e2ac9ce219cbbd50e9ccb0c67c489879dc1df1db2b6489acbd33dc59a8d19903489163875bd73c2584dc55921e25393a238c42c9be72fac2686e5651cfa01887b71564a409b0e76b4f5a87726505b4594dc5595aa4ee7b03979a5a822458e58a1d6584dc55921e253968a58ca88f261861d9fd3d6d962197947887b71566c4e487a471fdf33002fc4c821edc55921e2539,
0x489b8a16ab87fc5e04f9647dfeb3542f0dc55933e25f5d0e5e059086a41b525cd90bc349f5495c1ce6e2acfae87392c84327f6ac986c852177bbf5a6b1cf1039c3ac493de2f0dc5592590f129ca551c91d145ce716a1940bc087b71566a5254f04aad7a879600bd13d055e739b8ab2164a729d152dce85900a5e09d72da0ad0d008d50bc36af3c3fb7e5f85e1a660678a9354dc559f59641c93e984dbb4de2002f44999786e2acc8c87894912e7425e073923c5d2a8d519799a8cd961ae32c85debe68c8253d90f6aca84a56d9e0b3f5d99b15117d2c350e990db3545882ca65a8ce4d398b91639e18d53715654317650640c7392295b63fe75deb9765b500c5f4b496b99f2733bf2c72556e2ac9ce27012b7e954cbccd4f7866d07dc6590bb92e68d3d95f29058b231511e4e737a307c66b0db8ab252b6c4af059f99b3de1517ae0f4c8,
0x2f1f8bea9466cf78b04f75eb2d62c825ccdb742f509f87a07a1b8ab2ab8b684b35d1aaf3452c157d372d64e0d591fdbf300d0bd41e80664f14f40ad1e85dac71333c31e86e2ac9a93b7129cad410f1a60b94ad57ff8373a1afa7e16b0be43dab23f9dedf97e1a96e2acaae2da12ccfc1d0aaf27757e3f17cb5887b71564878952d9c489fdf9222db27732f3069e5e0f909f9235888cd481479940d48cda0f2c89567b368eff566471fdf08bc35779f9401226e2acbf214a129cc8cc30635a86502448bba549f7ec81714125a458875f7fb8ab2e2452b6c8144a738eeb9ff7acb206a4f9b425f32f62a405e850177ac21492b96d61729058e57c1ceefcf43bfd2446c821ea79492c43e1466f1137f168bd11081785c667346244d354295b655c694dffd7b539c4c236424bbf1eb1786ad52773d81223ae5e0c80cbd7199ff659068cd08353628ce2f,
0x3e2768769aca09a8b48d0c9b171ebee6e95064f24b008a8d26a6bab2e569333232ca69db26b3232c26ac90f1db6869eb109c123a733a6930c89f121edc55939c7056e600b392352736bab2da3282706e2acbd8129e4c38edb591899935b4243db8ab2738eb505f8ca0c083faa330375ea9b8b0419f16441fdfe9ab3620573ee1c15dc5590af7e4a7313e79d11c910f45c2ba4f25b891ab6ac90f3893822701ab0fedf866600bb7a82841e81b058e3c074fd33b621ed54a7b217d399ed0d59ea07a1639671edbd37a2356d5aa33607ddf3562e27ba356d4fc4ee60aa56aae2da68d82b949dd734e6dc559294352393cad420514aae02e9c1b71e0cce5745bd627a1661d96417020502b4d28ccb527a1b8ab2b549dc4aeb82f7355c55e4debe5ac66db8ab243c4a66cedc9e03fe84a19761993c53c87b71565028f4138094e56a93b81f,
0x5d25946b849e53a4ae83fd7a92c841c1af7faca09a8bad4f5d80cddd17761a4f24f6bcd34314e58a6a6e2ac9de71da6d585f98f4f44628bd82b3028d624c2586e2acfc402729308a088dba360cd4a626bb8ab209b39c310f0feb78b7dfaaeb53d761622d377460a0a232577ebb8ab24a7283df7cc46a59095db61b282d21a12ee674c6446db8dae6b961ebd8586796acfd7f5dc5595cecfe6a4a72ba4538d7162b48d0dd7a9d41e5903541c41ed4d87b8a09f1da6618b51276504aeb5ee288c67d619ae58ddf07fada18b223f4b077e3b44cff520c444fd75119a2911b71564cc9508957020f6df5b2c84101aa576daf714ae33e35cb0ddf8ed133009062232236e2acb221ce3829da6b2326510f6e2ac92e39ba1b949ecfdfac22e710f305749651ae29eb10eac9c1238fe768a38a3df7f7fb8ab29a87939c7b165c2a205696,
0xc8c70d9f44e6edc0610f60ee5175d6d8d2796917608314c176bf5d57c5801c849edc5596dcc71c8564d8f71564cc8db094e71cdf9952ce6185f8994b48c08c0c57ebd8213590ff7d942e361deaebd0e5905995f9c36e2ac8fe77e397e1c6852b9b91996e2ac93dad6f0e71cdb16fbf58bc8ba522ac217e2e253d8116217092b9940ccaf5b8febb8ab2738e6f46f03f944bf0db3715649ffa9ce395cdc8dd10b675842fca78feb106109c1a1fd771565b6b1d11bf538637eb3febb8ab23f9deee45f84b8f4f28ab33d80d624c2252190b17ebb8ab2ef44a738eff9b1856222374b721b81b670f9fdf93c975759427658e6b7364aeff71567bf2539c76be1cfb9cdc1653379aa25621b81dc89b16a0c20637b06c08cd7819422f738faf32a313b2112f43be19d124831333b857c32fbfdc559efce71caf2243fa9bf0fe960b9d35,
0x3cd3d814e0de0df1ef1ea1f41f6ba5ab2a75579f446546594646bbe03a158851a4d65aa8ce2e0b1f4ae5c075c02590f40f44f54b81b8ab2c7d1b2b96ec62eaeb109a8ea8a387319a4c33947eaf43c42a1e6184483c47a8b81a71c7216705d58da2951b714aed4872071d6751ad77275e80ddeb1b45407511946950947003f17a2446d598bba52c26869e9c0b10a85b8ab296c4a7231a9d6e2acbaa26a129ce3b3924c3da55e618878d388539051cdc55991c7f3bddc894bf28f4f288c6f60a3401f8bd128d6e2aca6a63a4c61e358878a35b8ab2d18e704a738e770860865eca6a6e295da9115b69119350e38e42ce88dab23f9deee5472fca79441dec12c3635b629c65eb16862d22c4afb2f179b126a6e2ac9c363acb21e0ee61eaf4961b8ab377e394e1c32cb21e0ed0ee61e781b1e8d60eb2bd1c36e2acb062ff70ce71ff5594,
0x26bb1a5b27c1626e2acd5b2412ec63fa7f3b01e46c1ec1261a82cef2472057d8f71566dfb1929c94351cf2f60a84e70d4086486167f64333be1e8d8f5d36ae4981b0542d7645dd894e53c33b3b5024c0d93a7579e16c7b8ab2a744a7356c91b1a5827f2da51d941439df0eeccd60b127b2c4dc5591fcef7722fca3d3dc101ca24f8f60574b0b129c4b0dc559d0929cbd81e4c313c01cae720ee451d8f63dc559fd4944688cb9d355d0542ab4b64f8446d53aab446446dc55991929ce3fea233565c05ce9aae82ca35aa155c5f6d2d96c0911949929353e2f44420ba87dc7e0fccb81ab323c5dd294696d1c61af1f581f7fe60454b296e2acaa1129ce3a5b2d832932526a7c5e88841750fb8fc1f9950b566478bba528d2c235e53d62194b574994992b5657699213524754251a542d00fc5e899235749d3b94c82a21bcd53c21565dad,
0x60e8494e52d8c30a11bfb13902aa42f25f09e23e23dbd11d97a63a8b14589b8ab3235fc27929c96277e96c3acb9d352445d04fc5b64ee91c7f6fd97a9ea3c5e0b049bd7df9a2cb78d81f81f62019f79750ce93511b933688eb6e2ac929c9863a537e720a3885f8bd126d7a6b14b1cad9dc124aa87587513f075b5670ee95b4dad59ab6482c49aaed26a48f1754a4da5d9626e2ac9a928e1cc5dd29610bf34373369e8589b8ab2b81fa929621cb38945eaf3eca888d352782665dfebb8a88ccb44f04cd1f8bedd0f60cb8ec09a0f2c57446d772790706de47a9cf0f39973742f602faa114e59dba2ef65277265adc5594462539d0dca7f3740feee4f2071e6657590796446dc5590092bd12cd3d055eca9b8ab2d40ec18ee7941a1d3296e2a6927715d50b7156494e4c313c01cae720718fe88dae911febfaee2ac93dad11895d272d172c4,
0x78e3c8d81510f11de1dc1df2b6729a88db1ec7ab323aed26a24c6a645cba6544379aa7842ac88daba5b1ee2ac9ca129cbb03396c7176a43849330c3b63c8d85c9510f11de1dc1df2b6729a9a9b1bc87eaf6079d8f71413e31d630c3cd1dec1622e5d59ba1941a91049b1887363dc55991c7f3bdd79dcb6b8e9a85f94f29a1d628bd80ba0d60b62211df0f01ca6e2ace3a1e0f01ea1ef0ba0ba6e2aca6a63a210b67ae7903b8b6ccbc4584945a5faee2fbc9c1ce5075b71567f56e42561f7118eb1ab38955e7e0272495517d093c1332ed1187b009d83d01e655f01d7947882c4dc55991aca2a3129ce866b77aa154b015888fd44194190157203b8ab2d64a723ac724e08955172c4d8d2d93f96e8a187f6fcbc2c4c31f60aab3f4c667a65e51c1a0f8a4c34517875b71565d90e5f78929069c81c7147371566ad9236339b4de2363dc559,
0xf44a3965927638cdf99008fbabe9bb285c4fe8ff0d1a6d0a480898729a42442097db1ebdb26a3c43aa74a2fdeb9ef1e11e41ca149251161201681ca6e2ac9181121681cbf312320b1b432e729b8ab21756c907284a7335d8d2613510ca2ece552d3ee5621748a8ac4be86c0789472a5d5963e50e7ea94798cd6d8be94819799aac4d518f83f6a59171cf6d046d4ba5b8ab2af4722fc89489d3689dab26a4ec0ce472917a969f73a15885c03c8d815128e0f11ca6e2ac929ca902883282e06e2aca85ec2a530e4d64eec793b138664c3ea1dc43643ef4ea5d790fd6a5394dc5593947c62539c75b018d92973a6ac18488ba088d23c5f94e12c64ca70aa9e396516109190c9b98e1354706b2173d4594d7fe4c404d37362584d3bc3b83be56d4737156535094e71fe2f44420ba87dc7e0fcc88dab356c9072935498d8dd813522ed4870926b09734f588,
0x187ddb909e954e084b529c911145ea5dc5590b4b628425395bab17e62aa5b8594da9d235837e729fb5ce5b667a5d04dcd88919d50849750fb888b7156646738e708c3eedc952a5b2b82e74d49117416d93b997a9e6bcbfe2f44d151cb2c93b1c66ba8fccb049bd7cfb0fb8d826e01912917a4e5fab323b7ea00b65b535f5d50f78f397a6a3a6e10cdd2fd5950c5d52b965f6293126b64a3db52467e64dd610daa5fb8ab2170b929cabe21b7ae6bb7811112539c2174bd03104947a339365607ddf53852e3464c083c820831f49ed0aa5fb8ab24a72618df9ca45e4d74be2a38ae0280ae1aea87bc79a4c2e912310d19f19c57d74b715658f82d70233778754253951065041254f5f71b0ccf96d9d7a1c8595f10d9bc06d9358a029fc92ca1aa972601041063e88aae96a962971312976a272bd2b87ae931aa39579ea1f41ef1f67bdb8ab21672873f1,
0xfe960f619f9e4a710b8e134719ab94e371566c4e49f13229f69a176e2acbbb63a063d81e49f2c4a707711095ebb742ad1c6790f64f50f63a540cdc5594aa2579659a5901c6384dc559610bf76e47044aa25393928b9af56c90f2c588864b206a4e99afb8ab2f8c5084a72b7562b045546b8f7f13b040c38430c6fcd7d5ce2445d05b650065e4df6a984ca728420a934640cdc5595d439c73ee394dc559253930c38459039465eafa6f71fed4036a984caa1d717da342230384dc55929c72304be6540235454b6e68c729b8ab27098ecbc4955f4dcef95eae3d8d0ac347f0c3c709b8ab2c7ce24ef0554b6c538f9f9c228e1df48fa57043d42304be652ce402b5cd50d19b7384dc559d8c91b1cff92f81f384d7887c2e49c232f57ee3fd9aeec0f6c4946beadb14fede092fa2f65418384da95828e12a5dc5594b64f825222dc559,
0x3f5dc5593bcbf0e325c71d62895c5d10e05b110a3b1e051c4b0d5991cef6daed5a6709b8ab2708738e017a27a042e8cd609f99620fbaef6502beb5ec3b8bd202667c6c4430431a99bd547cd50b226285db8ab2c7c9a8ec04a72bb46bb397ea6183ac709ab2a191e2e994d48b489ad27a12fa35db6ea8b10018cde89e83af7aa6aa2c8a974788f78d7dc5596b2597d4ac2c6b9cb11145ead920e12ce3acd40e78a2c3fa582e73062e83252c12e93d83cd1e4a710ba5fb4fb95d25703c96516f32eba5b8ab2eac4aba8ab4e45f7a833256e2ac92add27d2b86d56e174b560992cba9b8ccf99795c37156413e3b7a2021d0bf34aae0577763ec730f60c1855a6a784378854b94ab4ca0468a2ca2db8a09f1d9ce90ed9c136b73a15b85983063ecf60558f086f10a972bfeca0eb8565b4ae1a470478b045ac855b8ab27084a738e576a442a59a432760538,
0x164ef27c17ca71e99509b657611d6b3da6b44b9cc18ba0c94de5a95b25b8daa656e2fb2798df34513b0ee2337b8eb37459db31739831b89741bc9929419450971bedc559b79e4129ca191e46e2ac9de7244b8eb34864c3ee6a4d5c954e9a066acdbdd80e48f21cf0f090a8fb40c43ab1b393b36c0ee1e169ec1ea74a855ab27d8e35bd0e89f1ec2ce2faa12066e2ac8df0ab5bc95a289d8771b63dc759ba2ced98b9cc18f359fa1d3712e80e32c33791e11642153912ad1e16e2acd88df0f110c129c93e186206038df6e2acdbdce1a80e6ce860819ecaa11df0ee1e469c254a2ac760791579c969de1f455e709b8ab2e70738e778861ecd4bb8ab2d484a724431b8ab3232539c7546646a948607ffd402497a27a03de5550b92c05b1768e10f61328fb9441f9bf5d224226342b0d32b71564ef2546e46c6fd2c3564ef4d45dab4cbf0e112c07599cbf5,
0x1df0c535f22f225215bf2ba7c3821e4c42a5dc559a94950bbf559e6aef4ff5dc559fd494e5b2acf16af4d41945bdd3e16c07a28e47c538610b69a3fd7715030e40aea2db8b4f4caf76ce5b05b423e506dc5593c83902539c71c02ba1a215d98c308b07a16d932b715658fadee70d404a7270167432430390f64ae77ce09d2a061e40c53673df32b4dc5f2446d7c8bc8543470a5187e099cd355c42edc5594ee251e84f040cdc5594fc251e84fe3c8dc55980928df7eab34e20c352ee2acf6f578d8129ce3a7f27c21e30fba781c83050a619fae9d81de0ab0df6e2acd4a4a738e86501dc55980929ce3c44d5a5ee25579ffd48622e37c017a27a0654556af61f73cc5904aa1eee50b8f095c2333f03f64b022497ee2ac9ce3a011f73201e16ac9e12060fe99479038ca7037c37da37c85437daf60995624ecc98bb75e4cadc5,
0x32554bb8ab23604ab74434b04a284f962bb29c514da7e8617b9286b15da0a12557cf62e32465a99e28a6aa426232a0a6e2ac98854b6f25391b0414380b3db601ece875419832e72832e868746538d98dc4dec434a28ab41104cb1aa5d2662785da836e2ac8bf0f45bc9e09d89742dbd1aa103d9dd990e88b2fb49455e21a414dc561f77b63c840cd09886e2acbb71295d853f96eb42434a78a7c0fe0d0258d52ee2acdbe02e70d404a7367432430f64ef87716d89009295696ea6c7a833fd771566dee24e1dfa929c8ff528e03572b736f0b47aed950bc76885ee0f6759a4f85b0230a3ad518415d7386c9741259c8ac34044146f61c0dc5593103bdb28946facff4c87e650b93e16c07a28e48047c61098c380381b8ac2dfa312176e2acf6e361579de4b8e878508b749f051f730c4425d9252db1886e2ac9df6f80b9c35021812d9d0cbd9,
0x2a55b04f83082103cae73065f6ba067c728ca15dc55961f721839295b68b8f41422eddc95701777d43aa5dc5592539c75ba3c8f47eab60610420c18c1c7e0c24c29faee2acb0fb92ffc335b61fd028901529578b39dffd771566de3804a73579ffd5452a56ae56e6de538f4fd76ca4408ec7f442f7b38397e1802e70d915d740a19928859bd9258b1ac325d068703715654f0e48c1c89259012c3286d6df525bd7dee2acd4a72d95678b40ed10fcc8ee13c1885f63fa1714e5894351c33b4ece0eb9cc18ba0c94495c2a6303e0bbbe83952ee2ac98853ce47f42e7720cd7398301eceba08c4c945724a4c623ebed019073537dee2acb1f5bdde13f16d0c4094e41c8fafb3805ca41c5b88d9752678621b8ab36f1be25a95ab9b7966a3bf5fdd10945371567b7abedf52a1e1c8fe512fc5ce60c5145d0506d0e8cc00a70aec2384b4488443567,
0xd4ffeb1c42c6a86787e16bea7a3d050da1278d4f71566dee24e1c4a73f17a268d9615d4d6c13e08428e610b9cc18ba0728ba9667e0b04c97e6b8cfb18598798682bb8ab2c24a72b21e9b652cf23737fa9ee2ac854e62c6297f8ef8f03b7ecea7b1a30302057715645f862aa52185822539c724a31021034a4f81e84c45b629c65b383b671f72343480c56e2b085fba011fa39b3bf7a9a56e2aca5f2d863b2c5ec3ee804830e086a83fdf6791c9310dc559fd494e71c9008416e8fc07a1312d75e4d2aa5dc5593484be2539c754dae7e1faee2acdbea5390a9df1e07b249d4fd3d8d1807ffd49192f92908f8133fab39c82c715c2bb8ab21528625a3a7c05771587dd030a1b715669e72153be3c0f6493a9ec68c03ffea48c97c47cb68d9cf7deeeb552ee2ac929ce3aaf1f811f2f297dfaee2acfeaef04a72b0449415,
0x71b6d35d1e9e5f84f851b7ef2ce587b6f1d922523610faaee2ac854e7e20146a4726ca16ab7ee2aca6a63a1e0b60b51d605771564d5886094e71e2e38015abcfb24005e8b553cc59a1ed87dc999643424f8b549dc42c2fb7124536de70832d377234a9b3365dcfb355dc559abfb7d4ce49e355b7a3523910d2d10c515d0b678e154a4ec92962db79c48a766b8eabb1fd4abb79c6e2a9771565ba1670e47f2fca977156494e4c38c3342a0c385b8ac3ee694cd1aaad6e38fee53bb55dc559e9492968894e4d292511a91c87a07090a618315b8ab36f18a25398fd6e94d8fc07a1852a561247246a60eb3dba16707f2897e5bf7ef1acc4b209e37156587dd638959a3fe42c0f8277adc6b5a97715649d89e0974377e8ddc95781fc1a04b1862b715675339c721a35433033c65b5cfbb53dc5593482539c75ba55a61f7,
0x1729ad1bea5b38738910ff17a214818a1467e61c0a94fb3b83dc24623c4be35823021f7155f07b1404d84d63d6f7a7ed5f32a5dc559b124b8912a6b17c1dc53fdcfb7cc3d6da8e06c66314421b1a5f1dc2a4fb49c57c0318adb124ad21dc1061f6af8315b8ab243ba1143638c51de21b21f45ea6cb03815290fb8ab38e86c87de99436acb1f1c9709ab1de1d848f172466a47424be7d07402388dd2b2a5dc5597f225c752043e436f4cef0700703715671d0f90d89088c92f8d61f288eb6a7d4381a314e84315b8ab2e118e87c86de99d81c26a679b2c588c52ec701fb89188c92f8d609e1373f418adc5598cc949e14812f89087037156542b80723198649a2531c4d91c46eb58315a3903bcf60c983a87d5a9ee2ac8a876e361579f31ee1e312e3ed4a92374d62f832fdd0d887dc55997929ce3c4f9faa88dd2c18bfc700dc86ed238feee457,
0x1172186a49190eea91bd5e7c02c90f44f40aad4b19bf314e6a62811dabe10fb8ab25384a725ddee3ac8d8afc8e0e903dad226b1ea439a174ee45f43ca9163664c1ed5b656ccd8b0c539acc4cd0f9459071dab2f159776e2acbd2129cc5e6f2c82ca66429cf71d646c4707486d951624a737156599b1cff82f360366dab327ad3194e6e2ac8a01254272af88b88b4b1b9e6a7ef1fa3717749ea7a4f06a899d4bb8ab2e244bf17a2688c53f354be99f68b87702811beb7833910f579f8dc02f40f455790fb1b94e1881231bcef0ee07308e12b237d2c67402383623386dcc434da0cf1b72c6d5950c664f06a8539eb5862864b81d61c0dabc521115150edb4bc29cd3543bcf5ac314e25c0f16d4a88faae4761ec0a734a89633c9516e2ac8e01aa12e3a1b21f7ad61b532c85209ec9f36829cdc5f7f18eb2a228f75e381b578a83381e33806d4a9237,
0x34cc0d19b7190dc5598cc94840475ba5b0354ddd87dfd67703151ba8f2972b67d9030fa24123d0c824223e12a0c56e293112f12c2420c969030fa23d0c94368aea7b8ab3a992e39bde8851acb2b6ddca113e16e80fdcd20c40f1893192cbd291e2331ac4dbbe7f46fd6f06722b63487e62b6dc55931034839c73eef761453a61260c60e348dc55931039c73ee402b8ccfc1344348d2102c635423854b6e688621b8ab2e1d19929082dd2d81aa14e7ad4b9478adb48187d12191ea1b29cd03e0f33c238d1b63544bef593e59036db8ab3637792b9729075f3d9640db68f6418e5d1be9276311f71564e4894e71cdfbb94227c2dd30fbb8214338408fd2a181e33b10db1bf71565bc19cb1d10bdc7596c14ea6af1ce806204707d9bc918d80f508f0dfb8ab22a1dbd5ebf9f1738c73c6efce499d110855982bdcf53552223ef773dcd4f56647,
0x6efeb6f067251e4421d62c4dc561f72c47547b691b7812f6e2acb8725b389128c50ffe9f8b45e8acb2b64f825e919a43f37a771564ef616fd179189d20adb71567d27795b12c36a749f0b9cc19235d04d47e63941acc49e105a2caa86f19f99d9268873d3b8ab277b085fbb7e76c4a6194f2f08b2aa2b62584322b6dc55986dfb1c38d59de094e71d9a2465089f4cfdb54304bc24c2b6d3928092c1316e2ac9de4bde95fc71225c761f76fe5eb7461876dbbb7a26a21b3a7e9dc5593bd6c14e8971c979739830fc174175097b71567ef9892a8f25c3a36d497b71565bf610b25748438258dc5593792bb07c5a2f4428d658c51881a4436fcc4b123614f818adc55923c2539f71d646e470714258dc55966220666839c766aafa6ebc06c0688bc4bc9715ea3ec7391e6e2ace39fa1ff03e40db8ab232058c738ea965b5cfba1b,
0xe86e2ac9df7b25c73f06142c461230c60e60cbdeba31476aaa854844ce00b2c398589b8ab24706a84b7bf5a8f5ef5d18a37bdaaaa1aa25c6b77bdc5593926722539c74421d630c1bc7006763ec558f5097b71564ef6fcd49842fdcc0095e590e10c9d3234dc5599792f129ce39623b01c91a130b48ce58d221b27834607b3b5032939e18321d2e730611a2e81f62ea4bf71566332527855a348d2a04d41d87006763ec558f50d0b5ec0a82e4a837156402bf84a738ef40f45dfd5f52b054be3386ccc19511b3777e63ee2267ac358342b5e5fb8ac3ee478661b8ab24bcec04a738e7245890d93c19830b48cd18e5875ace618d40b9cc18e78ba0874ba84687d8589b8ab26898ee78d3087c68db8ab2d40738ec3c860498784c30c34689b8ab2fccde8ce44a738e7dc884c283acc24618c1cc18661b8ab2c7cbf9dfc664b8ec144f0b752f354,
0x6ee540378ebc71ed4ae549731fbd367fb8ab2c26a4df929802383a77bdc5593bc8d0559da8971ef6c2d23cfce58bf17398317407421b2785d439464b2ea4fb2cec3cbb61aa3b6dd9cff7156494e71d5689e0fc17507435a81c1acebb54f58f9d19bf1d65d9116d5b6534f21998f51e21ed2a79febb9066bbcfcf55deac9de540de89a83a05f8378cece002ac7d07a87d8ab6e2acdecef76a25c7616919cb2dd4364f05d0618b9cc18ba0728ba8c93ecb396234c1a12213d81ea498e98d91e25ef59f86f09f19db54558d0b71565d18758780976a53cf20498b3438c7b4788a99746e2ac9a2129ce3a191626e2ac9deef0de89a84abf83a17befcc321b7e65ce60c2783945d0bdee2ac9de511d6c73ee3fc40299c783715658f8ef1d0778bd929862e52fe13c2e730677eba8ba17bdc5597461d6c7daa211525cc7ec986041995c740780ba0ee30f,
0x3b773a3c43a83da7602bf9d7635987ef335266f3ee2acb502a64b675ba86cb109e153dc5592a06f44d439c773c74cbf07591088715c2b8d610fb3567e28274f71564e6d338f0f1acd3ba3b215c15cd73a74c21f71564ef1564b67782521e46b745089f10dd8b0fbb7efb09e0cd0618c14ba60ee2ac9dede89a84a4bc4b09f031cd5e01938a0887d2aa280b1156d76037d5cbcdfae2496c6f37ee2aca86478b90c3a51cb5248fd22acc90017a27a0556af46e16a5801ec99935b43e9dc55950b8925b1cfc4ed8c31e8983ca06af8b01e98ab6fa5d53d3b9f70edaefa6f6540791d8700a0c9c9e3343e9dc559253930c30e67cb9bde980686e4c3ddf71565bc142e2496c738e76c618c167c7806585b46962aa7006f81ac3e27423b823a436242358232f4ee2ac90fe92539abcfcbc7fcfc02c90f40f4557aaa9617b59a,
0x1579cdf0163f4f08d413337f24f0a079f715656c8e4bf1812f38f9f034b7a765ed7c24cc7aa265fb8ab2c7c5fba446548b646d89d8738ebc166e7b933cbf17998117a3eff599c16719d2f32fdc5597602539c7568564cfe5fe730cabd06545e7d6be14d62661c897ee2acbcc129cd06619e7d6f87003e0182cff71564d5b6a739ffa583e7ab00cbd921e89e807f0feaf156a54b073c3cac3c7b2fc38ed32821e02bddee6cdc4c1d591567124b618af88fef44d1b2cadbce44523f3eac9bc7f2b6f3a9d3a7e7d18a37ee2ac9ca2523022f15c57075873cad190ee15bf3ee2ac9bce47f60d590e468c2d2321854da61cf3ce3ac5f9879e51d91e70a830771564e71d1090fbcebb1be3b2de63bc3cf52b9c6959e7cfa364e99eb87ee2acbb41c93e1c769d3d2bdc55925c74361c64f03027b017e3bdc54ae3b,
0x7560c3765fe3802bb0c8e3fbb936d1c74f25e7e8e4f85f853cb74eb28eedd30f9865ffc4023deaa8d48e47642d4c1dc5592539c756e2ff5543c4306ca16a2ff457079b55dc559abc6b31d0f0bfdc5596f4c73ac5661d45ff715665e4304b8edd0adcbfeed59aafe9458913377b8ab38ead4495d2adb21e3a976ebfefc402aed2fdc5596f4c756af3eeabbb5fd831111ba61f60c5fee1f9e5eee42a93cbf60e99970e6e4cc2aeb597ef305fee2acfa71cdea5e4f25d5c3f58dd66793314d3d82265fb8ab273699844d87fb2fe12823d5132fdc57980fc552bc772f97ee2acad11cac31c6970c09eb1577150b1b2b9b9477b8ab3f12fce71ed39b308009501bcf257bd9b92143fdc5595783973c45037ebaccf28229abbcbfdc5594d4c773c568f4ee2acc8f174574a2bcbfce4f
]

private def stream2_1 : List Nat := [
0xc33de4d139121cf277b8ab2a15be3afa3724ee27cf3805bebb01ef3394ef3e5f8c4eb8eaba59de97e3c4d60d145fee2aca8794e71f426185345e83bd228746f02fd2743e2ff71564f7894be07899e277b8ab2a1e5e3ade27cfdd9c81c77bc89d23aa49ceac8c5c899cb45a154676e5aa2f21e275051c4342165beb823fddb86c1470789ac1a28ebb8ab2a12bc99d26ef71564e4097dd6c13e06c0f2aecaf047ca7cabdd1bedffaec07bcb73cd6fa4f25d5d3f27ee2acadd4272d60d149fb3c0c6d7ee53467ac4288466fec4f082497ca95bee2ac8f1286c4e71cbe877aef5885105ba29c676bdc6c3ebccfa8775cd90135bb5e7db8063f75b643e17e1e443a9b38e4d6311788916fb8ab2a151ec75be84bd2450e85fa6343e72652a5282645bea602d82971064103e88aadf71565de094e71d7f3bf60a60cedfeb7,
0x2ca4fcb92ef1577b7abc868fa8a1950092955dc55950adf1e7713e79c072f7671c72123ee2a8065e2a0aecb34b4449554868f5bfe42cb7dc5594ce25f8b822bc2bb3ffd35901577156676738e31e5afa37270c55cf807bf8ecbf18118189e18208e0e70b20da0cf35b9dee2acabb4bd688e4e34cd813bfdc5595b0252f86786d925620ab1472333c8be998d5250ac0abae22aeacced422ae7c022a1624951c3e815c6ddde5f53bd63ef8ac446699bd513c15719e2a4573565432397d17a6852bd68a6b0150dc559508aa72c2dc031fc59e1470922aee2aca8455396786d92562147233557e2999eb2d124849fde8dc8408444482aeac97ea151c557e27acc8c9f97a72dde390b108b8538cc83055dc559144248a02853f396b045645c6bf88b47a653461865c9b1c17fb8ab2a13de393cc92280d60d149fb3c35fc463,
0x3ddb939639b3c36cab0f22fa690e7b8ab2a14f05ba582c73efb738442a210f4c8c0fd09291521721a5a21cf4b19962f36a2ca6de9eb447de9231252f93f6626b4c2edf5d8055cfaa669079ac176e7dfb22c42d5cb15771564e110a887c7f4c8c0fb5aa43a913ef54f1b7d49b51e7a48c3c458c984534d15835ae84b68d7013162d3cc58b97222d4be9dbb4bcaaec8a43b5dbe9d71d574a2d5ab0453d73a121f9491ac4b1930b06b52da35c04cf3d5950af92569e162be973a121f9648c58c985835a96d1ae0262c5b8ac3eea98b12bd20610e79a2739e7ae890a9e9c22150e310fbdbd5e3607d49a450c3d02c5b8ab24a9e0b75a1b95555e8929500a5b7d4bc11b52a7b8ab2a18d95f766edcbeff715645525394ce18e8e792ac1577156587dc94555ba6786d9561e45f4d215755558257a24a5406df526d440c4f0356be1,
0x2fac3f71566176b2a44ee25fd97a4e7b8ab2a1616a4c8f1fbf140899c01c872fdc51055cf8e6304b449a1a1e648695795681fc1a530a06abc2bb0ed733b8ab3473c8d812abc2bb0ed2da11f2ad29e2c15f6305b8ab253c4ba14fe1cf7156533894e5fe31d1c55dc5592559e59ae67d33da144dc55915542304398073eb34c3eedc995ac872fe2778af42804914444829a68a1681ed8e09e19a19888188dae3140d18a8cd608fb1ef71565348e63f38cbaa6f2bdf89de109124cf130bd6315b8ab24ab749e0b05a1b93ede09988a59aba5dc55950a24e4bb13e28e792ac182dc561f76e4e5a259e1b65582f9e534913b8ab2a14f05bac75823ed989a5b1e5f7cab1125904f011409ff5c6e68c34c3c89d4fdacb2130a2f69771473009c27b27d557f4aaecaf5ee39ee2ac8e6a1392ec4f83cd1cab073dc561,
0x1642c92f6c72f1169ddeb80494fcc48c83080458c359dee2aca7e724938de20ebb8ab3175bd5c5aff27fcbedb594d53ceb13e7f7e720fff71445bee2aca84aa99e0e79261831b2c2e049b0fb9d4bfa4c8e76494b20ec10b8d001a242220b47a6c08c70315f7996cd475d57a58e85cbfd5405b629d4fed301e0a77ab29c2c7fed6dabe9b9b112317eec075dc55914050e3ade7713e79c077fcb38e39091f71443a8aa9a0b45a1e648696a9569d396fb8ab33b50bb01c9ef37861f9f9ccc33d9939de9aed1454539ee2ac8d97b2a19cce4c324f57ef231e59d77b3b8ab25482a18e399639fa1d25723bceabb2cb55f57ee2ace3ab521f72c542c477b946cb71587ddb932b57a58ee5ce739ee2ac8d8284e71c6361f76e443643ee5e1eaf526618d7c29f97d0ef61fa6bb3c0d86acce6a191d3f6461de,
0x1f9bd3399da872da1653fb45fa7b8ab24a73ff55e05ddf50e85f68edb4fe73dc559255ba4fe4f0582f7fd3a48aab71ecee2acbf31cced438b2a2f92feca30ab89bfa7b8ab24bb2f17e39b219c1fe7ae77b8ab27516825392bfbb724ec50397169f95535f24a68c317029e85f4e922aadc1d771564f799cb1fb74d47b643c16cf4f7156494e4633086786d8b46e2fbb7216c503973ba4c8d6e8e905542aab21a6f3bd6524cd4ad019f1250aba7bd3b1553f9dee2accedad8f3929a33ed35887888cc4718a27815771565b68e71d87ddb9050396758b4fcaa9af92534b814f2fd6089295016db52804a1cb70fed4980c3aeb3c0d836e92558a002f8a06e2ac8a012d2646b749e0b047d8aab447521ad49de1df219201d74bf6b24a27820615771564f78ea733b6b29aa797e1fda62fcae8f11f1140dc5,
0x68e63f30e66a7ed74f29aa0f71566efb18b24a8e1ce38e61f72013285c4af873353339c33e338af8e66e2acad11c90b1c6b5536d3c38db8ab313e792fb29e0b3cdd5ecee2ac9d4971dd53791c6a4c8d4016e0ab16e8e929fd4b25950a58c67ccc49ba614587e4f07f1bcee2acc6cb6659cbf32c428745b2827ed7f130c51c42ba6804e6438db19ae00df58c5926ef51c1bcf8a6692035989571ce15e67065ea7e554d7f1e493c28e25f1090df6c5925473e299a480d662594379b8ab3bc92d2646a00b705589e0b74cba9a7cb18cf9689988e18bf4c2240249f46f3b8ab3bc9ce3ac43f345f6c6814393f6bf8a8e2bd3a6c08804894459bce9092610a825f7dee9eae0466364a38424494fcaa92f9af924f1bcefc5335a21b2dc559253918cc2273c3f7156587dce4094e910becce70bac17a7491556e3d9dc559,
0x1645431ec41bbbd701608731f99351d81b60f78928919008b189e01bdc5595885c08cf1cd23424f095c470a78739ebf4cda0d692e1351d82872242266d8f5c1b64467243c19625a20c7b0c911d09701bd52852a25c19647e196dc559c7374e58a858fb377ae02c10e63db3b01ef1251232db1496347ef05ecee2acac4129cc66b80a20b756993c6848e1448bd13b8e723f36833c2a4290d6fd3a1d351ed9e21d51cf3d706c890898770f799c85fbd95961ec20c7e0c889509718d91e11d8663d9d52852a25419a480f6753300924ef3d3dc559c3c9587ddb9397ecce675e7c4ce90e421742ac17a7495b850065d4b26e62f99f16b26e75d3ab3c3b058c592779a49562800be75d58851c8cfe299a7e920379311a9ce15719c15fbcee2acfb24bbc9d6837608b24ddeb80b0439949919d22783822c819f99ad00e36a5925645b4ca1ecea1a6e6d4aac480853bc1c61c6,
0x657ee691c78ec2c149c588bf3966edc32bb021e64f02c5b8a2c4b645349d8db2badc1e799ad458b71565d809402b343b1a438b10b16b2ea4cfb33dc559198caf1d60b33c4b6e8e5343a8573ed6889e19899ab5280595ee2ac929d20e613c1033313350ea69f658c856519a1ccd5b850064ea5963fb8cb18cf96b99ee2ac9a44664ac24f1ff3a423877f12dba394d0e313b657ef8be855ae8c85e865b415e57a9845904f8e36e2acadc2801cbbe15d0e2fda69ed368540877f4571a28a8bd9d35db762ec049009de1f40ae0ae6e2ac929ce3986037ee0f27e3e9231150b12fad0dde5e8b10578cd4409e14f1553d34d476022667243c06f71567d9198252bb0837499194f2dd5cac11f6cc4cd571a1b241bdc559f649693234f05bae96e56090a334cac92c6b8d98bd9d435564dc66b7156463cbc7382198dc5,
0x3d84dccf07918a24a750a437f1d76e4a6ac7d339c33c1ecdfcea2ca11993c11c0b125c75e57d62534cf1722c5b8ab252052c4a73f9d44c31941702333a9d75af3e4dc3b5b8ab252072754e4162dab8be49554abb8ab24f04709704a73ebebccf1048e701ec5d653569e84c21e2084af36fe3aee2acadcea4b8f579f16289f3ce039639caab0595b0fb9d21c821476a923cd896dd1c9d85f1ea43ccd6fb5f4dcb587ab58f960896b70a00c9cce3f17cb59371e6d1507e69db6cb2876b71564510e71c76b2ba493c0f31f72dc36ca6b42b68bce0d30b2bd65ccc9316616a4949846b43c44607b03cda2a0fccdb1e22ca51c8bc9721a3381dadcae92ab0cba933ccaf5f98541b63c4594a391790d19e657b8ab24a738eabc0daad30ffe1705db7473f02381c6f599e1584ab2aee0c1f35e06f715641b2539c7f669323,
0x3f3dc5598cd70094e49e08e0e73dfd099e0c6581ebb0d4ba8720d3014a8820ebabf8b777a47adf715649e72b73bbc5af5a86c41da4e42903abf30fa49b211c67bf46ae2f0efec52df9d4655e57eefdadf5efc4dccf34b25d978bcb78ce3a3d1d296fcea23f0f943d858c67bde594f7ee2ac8fa129ce3e1f1373a592f178fc4ecce0d91893f3f5f44dc18b2fb6281f4d2ca2cca5d2f49765e2f3621f8dc5592962539fcea2ca03e957172a8c6d6941fbb313f83e81637eed72be1f4dc5591ec2539b933c630ffdce29f290a58d3b7bcb287d371564a696a896c5d72f44b8076622c6b5e2f2b81ecdc55916225393ac5e4d908e33dc7b13a3fef680bab92092af10e44d121cf0ebb8ab3f9d4495942337ca412238ebd2e07b36af0e529f9ae04aa2c5b8ab2751622539c49d11d242fffb4e6e26eb9c532946685278,
0x596ad8e40c9229296214831fa54c5240aceba75b1218dc5595b02539c775cd08f620f524861a996d10014814647043438debebddc14f1048af176e821c008c50f66bdb3aa0f410e6d89ce19e7a6ec03c44390d6e2acaf20bd864a6b4820df8baac10c6d47d91ec518f66e2ac93c129ce3a001f803f835e4d6883371566add70543424e44a7362b687971641e5e4d305cd72c3e095d0f66fb319ad813c7477156494e56e8c31442a2576118f422a0b8162a32fa05a8ee2acd4494e6e463f765639ae8a8db587b24d0b62c8c410fedf175a51c74ea3af6cd40d242d8411b8ab2f792e382e7ed6193c1600f66aae2a93423dfab3cb996ca1199d5e209e08e2c62ef9c825d1dc5596b02539b13aa8ea231e87956d3f35e4176f9ad547717dd9596b13d342d0852ab80bd477156494e463d097d2da02b8b1a685424,
0x314425798a3596a39496a66cc1925265221f63ae9043db3aa10e2149205f9a9964a92431a67943facd6883dc5590be5e9740055c55e238b8cce57482563171c64fcb80722f37b421218a73051c146b2c8b292e58d4c3243d0a4c3fc3ec8509104a83f5ad40f6c458391b8ab31b2de86e56d0e4c1a9742c99f810411c0055b18a1c6770f596f7d3b133c39c56f45f3c93505fb1991c2b63915121af6471a92df0bcdaaa3acf139d89671ce19e7ae8735a1c8da5ea339b3c589ce19e7acd6a874c0a49ae378ec0adeacf2e43438debebddc104a2ef100118aa8ee2ac85f2f515ba39a498628835352e7552040051e848e1571b5ae333a164cb01048822c7f638c9fde631428d658c92961063f43fc65484c4a875dc55905d7925c73f635a33cf5d2fab3cb9d486170233650fdb58687df2384fdf392f93007190489fa5e2e668f1133de7f118a76c730146,
0x4c0a4996ec07bc3bc87c8742fdc9dc559fd929ce3ad436227214455c5a71137507eecac524fed4940038a42c99047c5d351cfdee2ac9d4971eae2e834fd32a961f76566686624c2fde1dc59c910006bfbdc559ab8b2d225c77f6b5d0014810486bc99562e698e48a304d57154a67a495d2807eff7b8ab387929ce3c5c63c3b8b2002097dea94c254ee2aca5f2d8129ce3b0fbb2b1cd36816cb38b40fc03b7d70ecf09927d0498f50851c5e9215aae2801a610e466f31a018a1461925265221f64cee2ac85f2f4bdaeda080082517a8e1d9e132f68c7a8e92ab8abca01338e40d03980c51160f40a40a30c92930ff0fb21424412a16f567976d05ba520e4caaa355c99c723e234042477829028c324a4ca583fd51dc55920c28c28e2539c71ec61f765639a3a85f51519c816e731fa2ce3f023820df539c27c3bb14a255c4124fe33177b4218,
0x3aee2ac92e3a0011c1ce19e7aee36223a95db11f58c8d90055d8ebb8ab34e1592b7420815eab12260ce19276a2f5c5b077116233b8ab38e6fcad4a31e87600af715669c971cc31483425a943aac45e44baa5ee18d45eb9120b60ee22c32249d466fcfaee2ac929ce39ba37420858657aac256a93aaa330b30e310175183499d7715656f1ed31d6f97097115da5e3b8ea8e34a9dc559f4f1dd515907887a0858ef8ebb8bfb6be1cf8ed37027f164d54ff2533eecc4cd07507d02699c9dc55925c74001a93c1a662b4396536f375203aee2aca6727f87929cc5e4c636da67060fa1126771565d58971d049002e3618d66266943965267715656c094e71fdd95b934b9681f836c8e0b38e7083e4ee2acb592e3a4820041e73841f25b65c498059d33d255706f146ec0361c9dc5592c02d025c7b8a902ae66ea3,
0xd4d26861d8f560c5f3ae9c81f6a36fee2acadc21e3b4f26e853fc0ef7076238deb33c7708be9e59583d39ce533c43f5d7ee3c1ee2ac8a827a2d61ce3d8a8c972b865015c2c8ebf94fba33b8ab25b58e4bd7d288cd0ffbd6bceac9d7effce92d4cab1175e45f1ea35025d972d63aee2aca8794e6c6557d0c3171a4cf353c51b6edad2740e5c8f58e32f3bf98a805edb2de2ca65ff3dc559fcc94e4c33f3d64b7ee3fbf71565f98540e6c5961071943f351fe7b8ab25b4b684a738e4bb26bea34a2350334d6fd7495543fef664e61875d4c9dde2d78ed1481440b126779231e5b722fa1d5af3edc09fad845a6533b8ab2757d494e71d3886360a98b081f830930a1d746bf7cc49e1c930f31dc559ab75c27825c77164007d7715656c094e6add71079a98eabcb2802e69b121ae586c4dc12ba,
0x8a3e2a389be9552ca1091233b01d7715656c12f9be72c3eecac98059cda1497f6b938a42c9b471041147c5472e76e537afb9a1712a928d650919d3760b9dc55955c5b6c7519ff4ab01973b8ab2518510752539c72788ce8e92d4d83b9b98c7eecaccc47f459081d1ee2acdc6e2c4a72cc4b52daf7ccf43ef8c66a017b2e5bd83dc5592787e62539c7d1dc99e594cba04b78fe82f65618f47b8ab2e2cd60b584a725b4cada1bbf463196505ecb96f68f6be4b82669d19dc5593ab7ce56c187ddb9195a33494c0a0ccfbbe73b1306e5c187675d65d499e37f71565f9b1e32df33d620b28b398909765e2f05cb88cf0d918a3d6c587e519dc5595ac63ce71c97afd89651641a719a5df3982feb6583ee6fec64cf5882ca5192eaa519d5ac6b05e497bbcb2a33b8ab2eb9a1393afbb2b2f260df7c6692df,
0x1da2904e42881f4ab6b69338838a9babee2acac161f1daf873e3b49fb704593553fa38be93eecac735578c8cecc46998a83f7d9fd66f39ada32c28de2092999081de55f715646a81c73fa19f715642db92afb55824906f9cf2db7becda8af3379cd469a0cb0875f19ee27dc834852081a824a667ac77909d96324a4ca443ed57dc5595b025398c8c739dcefb2d6c55978bf71567464a738f19b918fdd959988d922f39c34c3fa3ec05f47b39dcefb48eb9dc54905b06defbf76564b4cde73519392687299fa35aa1a8249eb28e10b68f5bb08207387910ab25a3dc559d1929cd5c594d27f41dcc65373cd24c306329261f76566624c2658bd6e0d30d424c1f7343902fd46480494ec036442477987da39e70e5ad7d8f532e66879dc55963c94e71f0e61831b0fbb2b3311b245e6980f9fd2a91d546b50714859368e208,
0x53c4a723f99fa15ba5828bc9765f5b41633f593f796d45fb8ab2ab18e4f07f84beccedb9a77aeb7b47a794f1df4542ef6d94f53ccf2728ff71564634939c775b5e2a077b15827e69da0b15c1645af71ebccf8ff1b7b1dc5592906c42533e3f75e24bd0c081dd7b8ab22a04a736377b6d4416eb9eca05856bd877133e75e8784eb7732c83640092422778b2cf4877d22422658a5bee2acaaa6393c1fe427403f1249de53fa9a82e844d73dc5595b929ce3d5d1f0913b621b72fa45d324dc5254fa397a55f6aca289a12ba3a6749e99abbc463cb5826e43bb535cdaf3f4fc5f57dc559ab8b253918d6c13f8c9e4efb8ab3a36a62539b9c7e31dcf74719278b8d6b9999768f7156582df5b05f2c3aac2fa7c85f174ac32573cf47a3d46a04bb2e5ad87dc559ab9c9ddaf7e65a86c4,
0x5105fab8daf61b499f13c50eab14fdc528ca7fbe9985739a078b0bdb6d614975e51c8d60a2fc3c5ee2acdcc94e5041079562d7c095e5b913d8b5193952646b04cbc5e4bc5ee2acdcc94e504156107a97b0e8749291ee2aca046a1149225c73f62dadfee7b8ab23f9df62ee4ebc4a519491506461f829a885af61dc4cfa8784dcd6e0124a3610f17b8ab277afe58e1e4ac3eedfc8e2d7f93fe5b59d218673d9e2c771564ef3527721da256be19cf376bd3f1983a4e7c8e26b04fcc3f082c5708317191ee2ac929ca883281615af61dc4cf96d8cf2242164d451c24c4f5631638790cfdc5593beaf3f6992e397e1a9146c78f97f9f136bccfe59bb15ce397d1d5b15b96e89315614d09e2c771564cf3b9ce25b67194d15f4269ac145e4bb6ecbeb656067ee2ac92aad7fc1b04e7f2da34f7156473,
0xc709809690b0bc98c18baefd28c288d0a8d6d04fb8ab209f1a3f1d6084e3137c9398605e3d587ccd1fb8ab25184ba18bcbe82fc3d258f5886d89f7156413e37d6334aeab410c727d943afb8d8667c8fa1c62715b86a637c5b493e86ef30c29817d1fb8ab2518b658ebad275d83727742147ee2ac8cc129ce39461441bf1ba2eb6854657215d877441d193c20f20320e6a7dfd650b0caf80fe09ae68f715657f1d22388929ce3f0cde97d0df8e02cfcf8bf497e0063b38cdff1a7eac86ec08c0c4f0c1156b04570591d7c5ee2aca5712a08587d7bae59157ab35791c7fb14789dde9aa2c77149f63175787b0fbb771cd3c6c771564ef7725a64dc6be2daf3edc1879cd7bc5eac9de6a45f987945d722c63cb19875e5f45f66e851d3f46b0517b8b4fa3b6d330ae9bd13f7e9fb8ab24a738e53,
0x1669edb44a738e5718cc2313476d93b2c62fd7ec2d4974bb813409de231e1cdf97755b4bbd4c3d68440f272f6e1dc58d9c5471d9b91cc41f131ee1f0318326250baee2f8e37cbbafe6a35b4bbd1e7edcbdc504f8d61a334a04b270247cf683cf09f997b214e620f898f70f818c1931287e7b8ac7c096e8b383fe661073107addc186a1b993372c71afcf4958938c48c587ba0fd59898f81291947e7b8a6385292810218a44f7156412dd0cc18ec38be85ed2730661ef5c1ec4171b110c771564660971ce09982ebc39be8546b6977a3cfd9e3ab05a9c389f7d7079ce1ad23f715641f05ce542aefd5864b24a09ecb68af8af5dd0f43a4bcfd3dd719817d17dbdf6e847b123133155deb043d599e1c634928c28813e85c5bf3a7ee2acbea4a738e83c82161afd5af7105da4cf84f438c4e2b70b69a1bbdd607c88098531a,
0x6e2ac929ce3a881fb02f89dc5595868cf1f52dba011b057f3fbeb4a24c227c97a4bcf94770ee2acf0929cb661f6bd6a28ed79f26c30818f12d7b8ab25104a738e2388a721b873d943d31da9f299266f8947dc5
]

private def stream2 : List Nat :=
  (List.flatten [stream2_0, stream2_1]).map (decodeChunk 11 256)

private def exportData2 : List Nat := [
0x185808a0d032e,
0x182350609a0504b42e5,
0xc8105220a9a042a3,
0xf0f0a140902c0,
0x2c14a251490a042c3,
0x882cd07145090a134278,
0x24481144e0354,
0x150e848a119013c,
0x88a112c14325a,
0xf0d82e822280,
0x190280205094081c31ce,
0x17c0a508d0719c263,
0x707811468a13431f,
0x883c78a11902c2,
0x20ac2d08901a9,
0x41901294252a0a3254,
0x302118142a1cd,
0x1142830a1c121,
0x21e01140851204177,
0x38ec0d0841a8,
0x2d0281c116891e112419a,
0x1890a51208901e7,
0x3838a241528448453204,
0x2d10816808141c2a4,
0xb42280c31aa,
0x44481a0250850a826f,
0x190509e804128b41c3272,
0x1120d02a02e4,
0x488282042040b10e,
0x51340904420501d9,
0x98e28a190195,
0x120d010b828a04256,
0x284280c1c013,
0x52050a428d0841b5,
0x17008a1468442198,
0x824044010a090269,
0x688c0a941089028c,
0x1410846843022a2,
0x121910290a0902b0,
0x16c05a104061b323,
0x20040408080822a0,
0x2830440bd0290a09026c,
0x60b008a0d00ea,
0x1980c81507c15042041b222,
0x2851028a8a09028d,
0xe14c29448214682c1,
0xea051112109061862c9,
0x1505414248a04142df,
0x71d40a222420901ee,
0x4c088804784881a089024b,
0x2880c5808252010448296,
0xa40a1114208143110,
0x580041900a01c9,
0xc382888a148a1342b7,
0x1602888908238780ac,
0x4114420ee0257,
0x70be808920901c1,
0xb05024044044508901c8,
0x70a30814a1190214,
0x2e8643411468a1341e0,
0x502090110104090040,
0x30180b5011020a81e3,
0x667044609025a808920a9488264,
0x4904a021c2282,
0x30105220a9a04209,
0x78d07824208114,
0x12120a16808248106,
0x5130a851340901a4,
0xe0b828a0413b,
0x48840920882083020e0,
0x190241a290220850850078,
0x40504a408820425a061b081,
0x20e068168b20142,
0xf0a482878228a08880df,
0xa250470234150,
0x70ba0892090162,
0x1a18161685228a0410f,
0xb448ca2e0614428a04176,
0x18e10c0b08101430c2,
0x61e0082a0f0a41410430d9,
0x2d122425e2c25211170894530da,
0x861610409011b,
0x381240924062c13014d,
0x1c0381f0b09250890187,
0x1604812480c583890a040b7,
0xd8514420658a600c8,
0xb1a0a04508900c7,
0x1d0b1d044508900c9,
0x2d01010700a0102,
0x2d122c1c0209468a04311d,
0x6818441c560088812b,
0x14090139f81114220888130,
0x83a0e58220088815a,
0xa2c2c1c0209468a043197,
0x112542865a314f,
0xa24010284422428a041a3,
0x135c321a08a0d00ef,
0xee004120590f868228d1428161,
0x570141112940871c1a0,
0x2470b40940890a0400c,
0x3e012008246428a040e7,
0x1208e80411a04ca0403f,
0x12250084b4082628046,
0xd0a43c3047,
0x11141409a30aa,
0xb81e06811a80840d5,
0x72c48aa02224a090014,
0x1615808a0500a4,
0x1046028508409d,
0x1a0020284841050024,
0x3e0084200804061b02a,
0x94148108484104381803c,
0x170aa04810a8cb8072,
0x144283012,
0x410280c3000,
0x3c06812022a0428a1686037,
0xb816011219003a,
0x884211a11c30a7,
0x70a0d02478a0a8,
0xd86340b40820e04209209009e,
0xb81604850f00ae,
0x38ea051108202062c0b1,
0x1f04414f089025444208086280af,
0xd90920291a0500b4,
0x40961a0a0920900b2,
0xe160781541302410081430a9,
0x12c24808449050a3040b8,
0x18a54120868494530bf,
0x6780650604812a22129820945301d,
0x5a041204a8884104104ca040c1,
0xa07c0283848212121b0c4,
0xa0981a0106822244208914a309b0ce,
0xd02948288821900a1,
0x1a828a448104580bc,
0x3c0a0409011110409636860c0,
0x1505020a8281051c580c3,
0x1602888908258480d7,
0x160080491080920900a6,
0x200404220080888186042,
0x70101028884a62584809f,
0x380b218302a140900a5,
0x28f40892020a140b3,
0xd010cd018210a09003d,
0x2081338480d0,
0x268900829a3424140d4,
0x51e8104020a140d6,
0x6fc0283e02830d8,
0x1610c0e112a211212430dc,
0x16064394545141190430dd,
0x2181ca22250a1890430de,
0x1210228611430e8,
0x904c1e82888908a284a1130db,
0x7e06b0821a31c30bb,
0x204a1d0183852948294280ca,
0x404021c0f00cb,
0xa4043020522100cc,
0xf4144448410c2d94530ad,
0x7a0a222420860994530c6,
0x493130785202192084071,
0x281070ba088a040e2,
0x44985849054449050a3040e5,
0x96891e0a09112210448a113040e9,
0x1b020a140900e4,
0x340a52050884881c30eb,
0x538b01121900b6,
0x4a243c14089242298860994530c5,
0x2c80e054281328580f2,
0xc700404b40f4,
0x88d03873064,
0x28a48f0230ec,
0x981c289d00fb,
0x334150250a0407a,
0x29090e8291a2468a06a,
0x9024a12b20103,
0x289024144448410c51453055,
0x2a12360942428a04105,
0x340821ca2210411c6d465310c,
0x9025a0c80cd810d,
0x9021060604075,
0x1f01042c20868d94530bd,
0x481290820702e00e3,
0x308a0e121020900ff,
0x4a9c44314265063944a3841045099b043,
0x1502404484116914102300d,
0x2a0480890822c501023010,
0x504220dca29044986061b04a,
0x1a05e828a1184cd806e,
0x54244c0204081304305c,
0x1c38102083142804e,
0x330c6a0a134050,
0x2a870434081022854250406c,
0x249c68d9022141a2c07d,
0x19c7410409007f,
0x163870081110076,
0xa8385872888908d08418603b,
0x78214120427850c600a,
0x3c1220a8a08c309482016,
0x245439426005d,
0xd2120920d04b400f,
0xe1444090440838213011,
0x10e00680229aa023007,
0x16c0410d1861b01e,
0xa0850d19024428a04025,
0x1b8099066b81190028,
0xc2101284a5384708400e,
0x449084229c21c301a,
0x891a3890602d,
0xc39e134090053,
0x282143414146428a04060,
0xd63102a134065,
0x89008041041404134068,
0x84049108092020c98017,
0x489163c341408228201b,
0x28114a441c249210214082282033,
0x2600229aa023002,
0x68a48914e5142428a04004,
0x15602465414502245142a005,
0x8c72942140448a015,
0x12a620a28226282610913019,
0xfe0094c4144629820e153009,
0x4ad071508884d0212a2a018,
0xa878cc0a14021,
0x46709454142a02b,
0x6c38a9a08504b402f,
0x4300c33703360922048,
0x9080e09712a48d08400b,
0xfe0094f408c5354153001,
0x514242c53003,
0x19c2d0105a04006,
0x2568348224990008,
0x48a4c050341401c
]
private def exports2 : List (Nat × (Nat × Nat)) :=
  exportData2.map fun word =>
    (word &&& 2047,
      decodeExport 25 (word >>> 11) 0 (0, 0))

private def stream3_0 : List Nat := [
0x8176028ed412185a87687ce3e96164400704d02558b3833a7942625c3100ef1e625a1251220f01ee1566a0a5c25d12225c6b887c61b21d21b9d190e397035744886cd86c6f8e526e75287cc63d63e86486fd31de552bdfb9c2b4366d5c9a9a49b79b9bf3bc0fb2202246061b350485961c01fd30e5ca4ac898088768744578e86cfbce627fe8a7214e0560234e30f98c7ae0f19caf21db50486af0e4de0ddc0edf87419dd19ce0a68ea8e63a30e5a8243220edf7cce68ea1030e9ad5c55887050c51debe89874396c3e7185a318b0e62fac3966e57c5592ac5e9dc559b01055c81872d710f8b7c43512b1373540db2aa71d0e1b5719a2766f83906a81be53c376b2c7f8df90e1b42011d321ab504849a0990982441dbe4fab92972ddf0cc8a5d87550d9667786a54a826b9c136ba93a66b7f79994376a090a2afb43403b7ce60eabd2c41179a84bf6f86c,
0x6e0e4bbc3a342141369eace8f510dbc740412e30a4f45644cebde3b4df9aa155808d52680a676b7bd46bc74366fcd50aabc76b0be34566cc1fa1be37278ed412171080a07f4dbcd3149b4db86f9498dc87e95545637e230230d412167067a91078d9751742670f4764e3beec972ef61687482449e6ee3c268e55e4ba5462bc34d57b76adba2b3776ba342141a30b6a090d9e0e93c97494c5796f75d1d1123d2abdb2ac5e9e49bcf7cc4a492eb4f710fbaff5a24226067aaa5a6ba943e8987b9a2355e2acd412186291076fd39de51dbb2fd1ea750c0d79f25011f3cce8cda26f50bf5e754628ed41216568a7ee075b88e1917f0d62099af849489405f8083bc367a4a399d9bb9e3a1d2bf3fba31564be72d57b7a04d32bc4dc0a9476a0b2b783eb818324b897e178ab34a3b961da1f38aa318c79fd6a946493128edab93535766edb5462ac28e286,
0x4b8cfcd1d7796b30b0261d1511d706addc7845f5a8242b755e91076fd39dfbcb5e8f3d54eb0e8f13b5fa2fae3e1d27faf82e651bcea9817d388437010c297d6b9d30637a436c2a881bf77e5f5a8242cabf86b00fbcc3a15759cff5f39697d7e8d35d65ce4565d20a95e6f3a8242ff8df3aa2aed78e3ba9833a0d61fdac2f6aa55d0db0adf0c846fddfd96d11bc87e2fc6d85f5efa492a57ef0653853dc9de7504851d8a514da47d76f31aa597d2652e1289500779ef4e01e643243024a2fad4b42faf497d6c0c31b3123741191e646c6fc55d0b9576987067eb85ed456ebfd6630a61a3ec32c969c97787f08424b4d412127d3ecf91077dc49254a4766161fc1c137a4be9be0df8c415193239cd11df837aaba6970a603bc3cc8648604948eda8988add7bee6a0d39decec6f86fc16d11df8bf22643f83310546d5793738024b87dc1de1e62fa43224a2fad280,
0x13722403f9c6f12e94a9272a54de4f27bea5d818860f4a6f27927740c6a090b1003a5124e45f0c1a8242f78260e9449389dd17a776a09094022403f9d2e9de12720d01f818d415ac0531b3123745bc7305d1478fb153624d6b25678e86fe26fcaa929c81bb0df3c76b1b3123d40df0e62923c76b88137437f18086d8d412191072eac3b271dd579ba21bf8b211bf07e79a0e34ec2e39cc84abdadb039cd7ca81a850496b23b6a090a1b4533d4883b7cba8ba2f5bbd13e767e33877e1d1339d1a009ff1dfd476f4aa342c25a6d5df1a94e3bfa648629eb4b4d415abd323b1ab2b32b225a18b4294feeb88eda8242f7ccf0b00e63893d4b82e53c969a82425240f0b0bf49b893c9ba3b695b1493a91496a9e13742c7a5518beb504856391076fef2b3c5f4d7a3cf533a336c3ceda779d412168a91076fb3833d17417546e8fefa64cfaf5,
0x9f57bbc97379d412128e91076fd5c5aae15612ef1e589ff34359e3463385a268a2ea67a2e8c3a66374747625c55e6e868c86d9092b77da396931fe3e74205462fa1bc85851256656431621249e49c6ea82a25f50486450290415377f504877991076be167c25db2d7a3c9594eb0e5d48f077ceddf5fa17f9295c95919afcfe6504be93736c39d3747c61b80877f50484971be2fbbeb7693bd7f0d61181e3be30db7c1dcdf990aa50fc65894f36881be44a952f13651b65bfd24ba6f40c1ce14d25a6d497d41218bebf220e941031b0308a06349e5e762044e83225c672bc25f5048662f7827220edf43e3103a2bdd2ca692822f818d26e280f7d4ab50485c418901d9d9183d28c1a82420e590c49f186dbe0df990865894f36886ca36cb7c0c54be952a4de8028744b4da8d75529ca9753b9140c6a0d3cf0910e889deb87629452ad41216e2,
0x1a42ce09a41b4107a1d1329337d4a30a3350485e27743a5363909107bcdf52be3677c7a0ec0d3a39c620b69a090b2d22c48fcb4b50487ddba1be39c5f49ec2886d4e00f13be6e4c91f92c1627a42dd215121d203b6a7848f1a8243ee5440eb3c5d5c325a30693f86b3c544e395f97d3743661881968ecd1895bbe825a8243220e81c838959886b5f0e717d690fbbda5c6545a8243ee0edf33e5bdd7870c84c04c84fabddfca5d45d90cc8abf8170e8cec591bffdfe9fdfbe664778046aa2a26205fae3ca3b504856a86223e7b454883b7d6c167af533e8999e027796bcf97514712f12e79eaee910e8eb8bf4789d1dabb01883a54c58f5b85b42d0a947d07cbe280c82499ef3a824289bbde50962441dbf9bba443a3ae2fd1e27476aec0620e953163d6e16d0b42a51f41f2f8a0320926651da8242df4f64fa74ea5d412191072ec2dc850,
0x161226efb7bdb3442dd6f8dabe2874d99158cd2859f99096fb50485ba1be39c5f49ec2886d4e00f13be6ed20e70e8c574c7e04dab61d1ba8e4a1790e3a3079433486c2d1c91c96a0909c103b5724f24b745d821789f3924401f41f043a36e688d6e81ce2fa62a1fe392d8746f07467d702560705a8242bd19f6e86f8e717d1f837b5962908f07044d4724cd99bf9fd30e9caa8d0ec291a77276f493e6666fc71deba3c6a090d5edf26625264627d3de277e1acf34519f1511e5c70a391d9511a5ce2019d1b0257557ebd91463740cc36618814768e41b935f0ba1466a090fb94737cef412460250bbebf44add70d6f967af5478476abd0e9b33c6518334a167e642abf4a322bd1ce68c4addf43ad6e81ce2faabcda9e2775446920243a4387d6afd412187480e91da9e134ea3c0cc2da36678ca3066942cfcc848f1a8242bd0b3906c711220edf25e2b144438536,
0x33e4765446745c8da8d5258eeb56ed3cd0c700239fd05aa211a11922e2506a090c883b7cba8ef5fc5483de2362124a03bad6be62a1ef79d41211ce174f7076f9751761ded14bf816b73de3ec6766daf4a9d1081091dd71f0fa9855fa8243efbc83d5ed7c39f25225017d6e96f8ef68a5fce5add4b913779641c105c230a47c5a48df897bf2fa41e148d21f75fe2d4f3b447c5be19b1d36cc52e25f4b43368285d28ee4d50dd57e552ed86a2786a874ad412166c6f8f774dd281cee4d557196e5686794410edd2b40241e0b66cd1744020b6ca794d6c8208d8c71e5350486441d28126933760794d6f66d80b6ca4addf74ad4625061be6f6d17e8adb635048495be3dc1cdf9d36d050c3a33620876e959c820f1dc2d4d8d4a1bbd2cd9a8242b76886e8076f8e60bf0ba1bf1ef1f60ae2a670cd11a8242a40df74cfc1a2347305d0e3a2bd2a22d6,
0x86db3393cbfcda295490cd09678ba9338747643aede1d015551d1a00833e4ea090c1203a4f24b745b7458edf50487dd636fd3f93dbacf34519f5c7874cb2723b2e033a2a22e32e46d609125b93a8242774b74a0073bd7f15219d16f82d4b8a7dbf6fa82426a4bc5220fe9edc8690290406d9d349c4a45faedf45f8476860b2325445bed4121f73100717e2ea4a0c39dcf54a0d4121e4e1d938be9be793ba971b62df2cf34519f16b21d02793a8242775275bb702da03fa4ef5fc38cd482d6fb45003fbaadcdf8eeb50487dc1cbb0ba82cef5fc68a3ba3525b9dc4752e36c3fef48df140413725141de1d1b93a95bbea5dac9ca0c37c775a2fc2e8d0ca0c8047711ce0047d4121f76e8076f9dd3c797f9acf34519f1751e557b0e8ec4e552aa330b42c3751df3b054ba8242b1b7f79a78bf0ba55e77479c3b8e42ec9cb80774a059e68a5c6,
0x13e0b58e33b82498a08852350487df1265ada03b7ce33102daf4c5d23f3ea26404fe668565e8c79e6a04ba8243ee2900f5716ab8559c96be125cb2fe30de66d98c844af13bb43327345224bab93a350bf8d14b7bab4354a6f9dfa4e36505e67a8243ee0e5945d416874351a8242bd0dd00edf4a03bd7f1a2aeb57b4e31535f1f81ef35a597eb9dda1993b3344b52597a824239c2e82fdee575bdd4731be5b46fc7d835157e90fbf24972af55486db3190bc64af13bb433272fb345226e3e4ea090b7431503b7d280ef5fc68a630674e59ef05ac636c590aa9a8243ee0e5945d4f6d8755e67e4a0d4121f7abc1e1b4a068a2ca2ea0b43aabf4eeb96b774ea55fc49c6740b4a0d412111c1d4b8b20ff86f92737c64a6fd52ea090ada48839753a7a8243eedd00f578e772cba9a2aafd4121f755c2794d4a0edf190,
0x27d27a44db6852350487df93cb83b7e374eaf84a29039d5c365d4595874cb58c81c6d99db8a01f67748047fcb3cdb5a9a3b37c1a92ffc9d74c641b33b71ccfb6465063b8e7a831767c2c86f274f504846409ed7c37049107edd678660fb2ea4025063fe814a3a25b68ee5ac4c471827d26a439ea0909fc03a56801dbea0908a47bc5eae2cba8b29d3c3a668e4f6b38c73272ccd5c95d1679bf95ebb7148d41215bdd5bf199ddad0a005892bccc128187d47de67a8242a906a40e425e953accf50485ae2441dbe7e47c4d90e9ea090af42da0e74883b7c731823edba0fc9bd0f8a36cf86bea62c452d0c6f87d5ff5fc12cec39ea08a445cb20b29bc8523504849ed6dfe1acf3a6290c8cf13b9301a827c7a45d1bd052350485d336607789dc990d30d407bf4b5f37a3a7ad68c80e9ea090fbd960edf74ee33ee8f02889,
0x2d65e8f59c25e7f860fc94f62dc7681bc39f4bc927f1dcb2b504847f61ab8b2e87de6f97512e35953f77a64958eeabc7d0591754fe1bc53c2184cd359338f3a0f2c8d41213566f9ca3b2178563b98de30b1f7196418999de3b01646a090c883b7cf40e6a090cbd41211fd9e8d29bf564bcfb793476a96370e9e4cc4c8f1fcd3f9e90b223ff27f06b9966f06bea090c883b7d000f88cb6be2c8d41211fd6a86223e7b453b548ad60a46abc91c96e35e7fce5d44bc4b089148d4121610916fa8044db697c8da05b05235048497076f95f92d92fdaf4793029d08c520cdb97e4ea090fb93003b7c47cf14833a89afd26616405a3a35fc4951479459330ca9e0a46bf03921646a0908e60f99859aa1ad16c983504841cd20d30b799ea0908e7220e4a84a157872ea1cf49ed64d156cb439ea09088f9f220edf344,
0x2d9a8242d79ff3c88392f12c175224d7d41211fdfb9be67d1b67a2c6cfbd941e0cc0c816e0cd44d0f4003937216238442216c25f506efa73bcd62efdbbd9e8d2aaf3ede43308bcd1c321dbb665dfa82423fad6361b9ac12ea708dc5bc8d8ae54fb9fbe6b9291755df5fe6e7192b2cf2ba1dd1d8b73e2430a243e8aec99577ea0908de0e848a1010c6a09086eb384bcfc2a0cc70cd601dda1a38b7163bd20958c2583bb0b4241e11e8745d81026003e43e881881cc85e99afa8336c24bd5c5c365945d05d4a204b899c3dde4ac7755e6485121bc53c26e218858f4a6b1aeb7bab872c7e725f504866d679be8ec99cd1907a6693c6bea08a41af4e779ac0a46a0908fe6bc6cd60b20b2aad1b8b7a9e6bea090c88397517451cb2b504847f2c8d5615a9281292377be5945d577e6f5f9c64ac9ec771bc4fe2c8dbaf0cd5b851d8e3d4121,
0xccc5a62431ad18cc02d9a824347076f92a2e02e35cdba13d93d074217efce02e7b0db210b621d7e64bd73f3a9e33a32eb90ac8635310cc849981a32e7a824352839b623a1e7f137e16cd4121f74cd5c5bd534503ace1a42cf46c2cd5bf325e1b64251050e2124ccc5ad3f5c1e57892d81da9ea0a46a09083b7d3d13d93e95325f5a29af2fc982efd4121e4c883b7e4f2777b5ed92fd1ea744b8e6b5423e7ad619d6aad844d7e8520b28ba89529fe4ea090eec979f766076fc665b8b14afdefe25e996116363e6da273aecb82e548644b7007adb0c6b0c291a82423fd3b2945a60d6a451d0d896a847cf58a6be189ad612a2d12fd6aabf53fefac229e16a32eb4865cb0c4bea0908fe29122dfbbd6a86223e7ad63452cf6a92e6b96e2145b066086236f4d7ac4eefd4121072c61903f8eddbf376218d41212ca67c91072d02ea6e6,
0x1c51e59c41ef87e1e109435048596441d369ce0e60860bf75463ca61f6b6ae3464961c8e67796218d7d60f3082961f218d412165cfc3259f220e6751988f13a148053c2e258e9f2d99e698176f66a61c80a05d0302d670bea090ad62cf2b74883b7d970ce8cd8bf75489c05629d90cf2cb59ada992586b0d33ac219a2bf2cb13b2c92c60a4694c14f0ce11334b2f552f305feb8c67e332e2d0ddfa8243099220edfe4cbe134970653a33859e33a6482beef77dcdaf2fc982e7a8243ef73704250076f9313232ce13dae8e4d08c05d85d5f9c6f97676b2c123303208007f0a14408420934999080f2078173db2d911902cbd4121f7ab8b55cb8dbe87874c8a416b2b35cd9f09ed7472805ce5d45d65d88245da4962bc6dee7a82420edf33e476b990c37412ee109e90bfe6994c849b8ac84250f86773d86c5b19094b8f343a21238045c238874564,
0x597b5324b0e677be9733479663ebf19cb0369fa3e6e4ac549ac0c17bcb1316a09090c17f220eea965ed4c91132c399def6bcfd2e668f2c4b44a0e20ed479436033d7e51d8d3320c384254df88cd1c31c85e64a1a82429592295d5fa249dabfd412121891076f9cd1cc39c10c6a090afd48b7e1760675d977967cc86350484a79bfd13aad4aef61c2fa8243220e6c05185db6577b634c2d96016835b8a4d6335fe1a01c03703721ac15c1504066dea0b290c12812a43a39c1d5467a35f29829a9ef46db2e46dea09097f22ea8db2e425454c71a73891b1f0084a9a8925444660499cc9095350485f99f69ac245b6920900a9923f7dce2cb8045fa292a5cf29b7a8242ca5b2500787434c738b79d51d257c9434bf7542507da254604324b0e67250d5e881a30c45287e168cf44c40b5b8714f48fa29615fa249d8953486cee34900a9923,
0x34d8512b915d7388043008098812a55c5bf314139f68c9536c7857767c667b8b1bcb184684d373c310d41213009107b1e15d9b13272c6eb71480666a610236afcfee685b4e234cb79806a09096348d5c59c6fcc504901a371466a6102366227342d9806a090b2ab43d53a64024883ace39c1313bf1cc1d52b72fd45fd19fecdb38ca0a78ad8b701b1e15a05dbacd89635a4b7b8a1d63083965a7a8242b9d2389c89b1145240b20a90e37382e82fcb798fb1e183e7b64e45258f425d9a82420edf3aa3988bc172ba3a45d25d62e8d8bc3b271c7aea8c7c1efa98619843e5bda67cd5636bcf92d16e6a090c883a7026d278204b2350485d90b0244bf754b2f6a64866133d2e618f2c8aaa62fd3852562260499387c0668dd0e18500b1b50485d301dbe4c4e71008730754531d12c0d216dc4dd909524ed485485810e84c5008e70c7b6f4bf754,
0x41216bc4e8f2dc91071482549395db73b91bd823324838e14dc814285a1a53746dea09096303b521c6db80bd816238e14db68fe90112b6dea090d8af37083b272ac2c7a1f7d850a08bb0d98d12010c4202f6c58c6985b2c6d41214564602a986cdbb5bda2b1a26fee1d156a011ce20196b96c8b1893017266a6c3c8738a2ecd248046d901893a8242f6ce280e758404536da9ccfe8b1b50484bb0952464ca26c5013446d96355c5bf314139f68c95350485682c78576a888f922c9cca9a12e428273a3445a43601ac9cd028d1350485c9984a446d9028d83504861f1a839861841a128b3b530a689ad4dfa9a1690931719e6b6c862ae2ce3454968a2d6e80a88ddc352a02c6d4121b4e449511580aa61c658d63c2c9cc28b1e849535048515916dd5c59c64b495cd6bf47b96798422ba824363c322c9c7b967ac6610619a1,
0x2da2a438dd221d0bf754b2f6a6486614bccea908964e7806f419a8167e856f50487dd957763c2bec8fca900e91cf64c285054f77656dce098a011d227fafad71941954c7058de8b64ae072d0d8c90c82033be8207f9a9df616a88154541ee1dc2401ec1da3d84be42ce655bd414c04c42441eed412165874913442fd2b8ef8135e5149153d77d8fd1f83742b62e8d347d83b898c47c48886c9803d8ade8f40f70ee1ed0ee690fb92a44dd258c5b454871ba443a17eea965ed4c90cc29799d52112c9cf00de833502cfd04a9b63c2bb3d5ec97d963548f7d850a08b19dd9d227fafad71954c7058de8b643203244977cdc0b1b504856a96715a16325a7e628287445645b6eec68895cfc477cbf4de809af2e80611d2ab62b88a90fbbe0f40ee0f72171636a090fbbdb1a903c8c5a1a5b15db2613912e2a428d38e3e911b2a612a690fb96216d38e34ba8242878394d2b6da3fa168d,
0x1b579f7b21442e019819a7507b839437478214623ed41211fc7b246c62c5108f8669f69e01dc8b90643c68938641e75053c1fe70c43c1ecd412176a6fba80d823f1703b946f08c7e8288289a8242ad0335220edf77277a33e190f19c320f3a836f29e1282663fc87860c31af3c156c75428877eb5c8fb5850a0896b46d64e4a90a88eec15b8f32b40b48fc4ed4dbca40a3c4643d9a540e60e8c53dcce90c9cae4a8ad8adc8e266a4f6cade90ab7eef6dcc8ed0f65896d34af00ee4de8334adea090bf312d30a1414883b5a4068ddd9531f495208d9d21bd14b96ba1b1907e23fc5b21ecdabcfbd93fa58bda0ed6a090fbae01dc1c76ac785764e48d0a90fa5ccbe130a2d72a611b37a291297436320bc87f87f4b645bd4df18ff98106d982399dd0d5f32330f90c10c09cce90fb96d16251dacf250957cc8cc41c2c6c4cf90c08f20f38c103b5af74dd1cce90fbba55b,
0x429fbe248c7fa136254cb79314213f812a6a09092a48d8c58de1dcb00bf754b2f6a6486614bcce61ca90f2c489024a98379a8242508541220f9b8cd2402a63a87be4c4ff4ff1f160470c3863241bc754a5a8c3bf2b60de6a4914268ca1350485ba1c7a45f515308d9f593c8a8350484a08969851f9a4746d6900a98925ccd2e7b3bc161803bf2b612a6ba7c648163165805fbaa597b5330a5cc39520911da9c7a37240d1f019a772244d412128225a61491d1b5939732eec480fc5058ed4e2095dfa9bdcd890350485961d01dce1d19df8e615b17e9b729e5a02c65a4240d456452604e676af3ef65625805fbc840b3743b53bd0d878f504864c7f28c89b144dd247c3d9e36147e664e25a2826bd19772a22a41723bb5c42bcc8a21261b6fdf89019e81b790518288d15b1df8a3a5176a9cdb79e7901857051350486c62cb42441c511d40669dc9debc683de3,
0x224b18c19acc421d2171d18c3a0089534c2186a0692d1810c4351511120f308d300874a5c1a05e60daea9d79806b0b40743a22a17f034ea858da8242540f540ed2b8e2ce0592941b1ad224953d2f9cdd0fd03344a9aee4518334dd0541b579f6f228aff0de40a1dd5b61664687480e2fe058e49d50c306f35fd12092102fd3998de6bd91dd85a1d2038bf86675430c56f6c785767ab231dca3ab54db97b8336f5048595eb2441db667dcb2dc56ca23792389a472a31a92481b12ed129fdbca81938eea94d60fb5579f2c634ce60bf7546dea090a1f22b37c0f87ce90b1b49533754a3b9506e0cde0999227fa82424b1220edf71c7721c819a1b03e2254d25a64e6b3bf32a946f240d4121240913621bcabcff8cee4a89fac6540c4cbb2c68742627fa1bcd3442fdd52cb2c6d25c4926b02a0dcdeac979f800b154a87480e2fdd520693fd41,
0x35b6b4383d8d7da44988163359886b5a38f46e541a8242ca4a8ad05400f0e8e7055cefd5f56c3a434c35ab792a69801de1503101872a412234b3b546e541b9b95038e58b8217e4a47b102503cfc85b89fea4a78a835ce0b78f6346333087cef350485ce13f914ae457504873ede5e30748453e482f4a931a641c5bda50af7d61d0bf816254d212b8de35e8fccceb02cb66ac379a8243eecabf83784a85b563c2bb25a7e658f9948e548378454d98ee759e928282c7764aebedf88fc0fb1ba05d06f35048733070b35a3acd4121874b3076fcfee8472c6f1a82428a856c080edfb339683231440a2ba82428a9234b37a571b3690fbb0225a2a22f21695cfa445046cdd0fc03f46e88aea090bed0392a30a12d359e799454eec9c8948ef4e666b4164a9a8ad2e7b616444c3a2ba82430e9226890487888a89fa2bb63170284a87726c,
0xbe35e40c307c0dd0dc85005a8e18be36c6ae7786aca7057dbcc315b85a1f01f419a510372bcc7a350485ba1c79bec21e99f72b7a8242d146b0bf80f6706df989695b6b2fcd139958c788ee3d04a8e3cc6cf50d6c6b5e9b3e8c80fd3b912a6af434535bd514138872ddd9f887a35529248debb29e1e2d8743782ae56f6af3ede4f64513bab6c8da306f6c62c950eec8da32a00fc668bfb3e7e059e42cfa82430e80edf2aeafc667f29a396e887fa8243673002fc1cc40f60b68f69afe27d470d0b43e1313743764f20fe472283ef538dd880df8db1009061e6ade0dc2e3f87be5f090167d21b3aa62630363d03c5efa5b037a870879079f56a090c9a9e1c31ba1bb03ea60d8b510b48f1b9bf2011b620c5bde691e8be13187a07987890d0bd88e81bd236afa5c0ef0f321917c11d17c69323c87bf4f43c81a87d3c9d96203dad4121308914fe0692ba0f790,
0x2e23ac35a336b7ab63d0621c36bf8b491be3431bd77e5c5b170db2754b699b67c4df0dfbbf310d58d4c202185b4f4b66ac176f1e856cb8a2e1b60c510efc6b0df963f89716a0d3b649a14e3e23e86fc6f4a21df9716a090c3a37dce0ea8e92be3d1a8242ca559cf1888e441d5716795a95b9a2af533670665c6cc4d628b6ec96730027c3bc57e5865841bcd60dc97159f50485b6cb67910797c2692d157a99c35f3b3ac7396db7b677acb3e89f96d14281ad305b8379676bd1f99da65f8f432717c3f312d35f32b1facc40500b6c186ac3596f51056e1bb3ea090b1c038d61ad5bd5b6f81901fa140374140d86626853863cc0a025b455c518a1c70703f5372310dd0e7d632f8d4121b18b073002f81e8cf96de40d6a05adf0143d1a82ca1bc3a5a6e713b3aa362afdbce92d3d4121300073bc1e82d9ad5bd5b19a2f86b2503ea85a,
0x35f0f9c5f2a00ffe2d24df0600d5cd0d529dd32177e3ecd942fc6d88811de6e37c5996f1de4a44ae7d63bd19d3f08a7925114e52e3bda8243ef8df48a402f15bd1ebd2a8c33a5c0ef0f32182191250df6a09095e14a13548c3b7dea8c95de9a7e15a3bd8ec8cb86d7c24a42fc3807e7b0601e93bc352624f8b491be54a6fcd98aa9c810d5e69bcaae929666c49f169237c37a37eefcf636ae2d938f68f614c2d387dba1a59ea21785d08c94908cb5ade38970f6b504861d0ab87a01dbee70e8d3fd7ecd758e62c36aa34c2ab9c578ba47b1a824257653ac078ed5b21d15c1d18e59f59fd101520e35d9bb477b1dc59c6c9c6edc2bb5f658ed37566e8f4ef2d351dec3769da7a43eed485a935376d4121f7e183b7daf849485f3766e86d83f03e66be6788edad0f791e07006d8b523bdf8b491be1bf54aaaf7e6ecd94dec166eda8242cbbb47b641f33,
0xd62441d7f16eaa9de3b2b8ef32313413568d76d7e73762c4a7f370b382e584687ce4a16a1707fb63f897d26683caaed5c58ef2c767cd479a1d1d187d89715229f668a09f8ef6e8d76c2c6ec891f6d41215303440787faf30e43ed547d8798af1ba1ad347bcb293411092697a479b50484799bedd0d69bc8ba36d1f60fb6b0b0dc262c9eb1b4332153cf31f66ca4500bc19d80f36a090f5feb9131a37d2cf13afd4121ab6be16f92d12e1bb19f2dd579ba3e30db4354ac8479b651b6059a91627a5d9077b63bab8b1de58ecf2321e6d1aedf70d10a721fd5617a3bd49225ca79196a090c3a03b7caba7fafd99cb4be69afd2eb15e2e72e90f36a090ab435f092d12e48b7c5f2a03460ffe30db4354ac84798fb1b60df2b643f0ec968631316c2f5a2827915e79f02e1c53c95de9a5e9f2921ded43ebdfaca18c606a37da8243c326a64686491,
0xd4121570076f9cb16f504862e55823e78c645beab8b3cad4adc66c674b44e0ccb8b15cbc4dd9195b2d127b5c66600afc778b08b0ccba42ca6a5265b27d5ee49719750485e41be5ba7554641b593f2372dea090a1e0f1b94d55d41211fc9e5c8a90cb8e77aa6f9a753f9eb384e4b3d4e600ebc9f89e8778a990d1b453ea0908cd0c821e0e6e45321a2124d2295a829f50484c00978ef09614da4513896a038a55186fa96f50485af3e4bca6c584dfb9d19c56996a0a60a78a686765d4121a7653bc502441db6378d30aacbe134968abd4ce1af9d9d639cb6dbd412165556e41c9f5760bb829e2c6d7a3db3c399c763bddbe535a33627edead8f40cb7c61f68638eb0cc6081955d4121650dce37ac480079d8ef16dc40cda1b196f8b430ef69ab39d5bdba07a0c4077b484ae6ec75871f6e3bd4121652e233e,
0x1021625b51dea090d5c59c722df46454258f996c26043145e6673a24ae82c8ef5955366656a47ab64bdeb0b723b1e65c03bba5e89d18818869e420a13a997504855c1df81f5b07e108ed171172086b4864fcb9a948def1811b08c3206d211bc93f2e6a5231de7905427b27f2b15fe1e6d21f72bba616dd227f2a45482da5d8ef6a090f4a0e5fbc826a2a143ef6461d8c0b7ae169da8ef20686c1f53ce7727a24ce26708e2c379a8242ae0efd220edf73839ae975af3e8c8a9ea090d5c592d3f32a148b5ac71d9ddd29109152761435291c77a824271c8b7d22a26504eeda3548648542b44c330544a5c9f972dc160fd25737a5f67d87e02e91dea090c5d22245bf1dab83bf1cd52e97a8243078fd37dda887fd45430f1ac8ee4ce5cd8fb88b23bd4121455bd20b0e11be3b9d2a641f71213f611e0ea212477a8242de8cf0df1743eca7,
0xd65c56e2e2d41218bb5e8f6cb7cd20d324f9720676424a74c8687384d23aa05e2f9fcca0a834929862ae2ce358d4c1156541af0a495a8242d79f2ce91536b917dd4a1f27644831844fdf07a551256a090ced7388b2441dbed79f33a536206a1ce30fa5a58663133bebc2a551521036a090b0c48d5c59c6b1aa6305951ce195b8560422cd41216be1cfbd503b7d4d967081a87b99d51cc2b47462f6d9eb14e2eb2e91036b2c50f43ea090b0237d960ea82b64d8640da42ccca9ab523d5b25e694cecf585b927e98ed700ee3cdcb90353bf02840cc0fc2a1477ad694edb54fae985b7bc82a206d1e6206ab8b4887e61e6d2fde40991c119193a9f0135150b133181c28c2d1036ba610d3a30f36a090c7723d28ef55c59c68c8a85ccac6c0905896895cbcc77a5fbc813226a2a143340b3a83b50ef690fb95f978ec778990bf7904d4542866,
0x1c2e0ca79769247738d153b4d41213de5b8bf22df3b46185c8ab8b58e6ac13f05c03bae211968d76c2c7cc7509f8bfa8242ad0c165438c1dbe7bc8a9d51cc17470b1782eb9c159941f86a090b5f0c8b7d4d91a2e45f3e6d6d3f3a817f504841dbe7547311782fd129a3e6d56a2e23ded4121f72bf2f173686f9da1ec2dd6795a8cd96005a0eeafc7b54eb9cba0ba87bd564c8ae5355746166fe7623c2760a7d41215e85683d82c24962d654291076f8b42ddb253b53445d8b8d5a8cdbfe9691667aed66ecdc776162be76298f46178f7b50486091e4246e3ab3dad2792cb085a369dd905a0b106429f58622d4c0d106b0f9d71ec6dea68c9ff1ead5e956c5bba616df59fc33548fbee746890769a82425c4b7618078b34c58cef3560aca2871fad7c39f2c2368d412174691076f9cd32e6982e64c68da824366dfe3ef5,
0x3ca3b55bc83fb26a3c62763a626fe51dea0b0b3358aecbf58dfd89729f56cae948a614f4be53d7477a3587d3529f504866d84aef6468869c5faa11a837fd2352826147dc4565447764549520b012de8788fa17d9f60ba0b536325e26012732ea090c5d9645bf1dc7f2f84d24b88d21678ce8ce159b772bf2e6d02d066cc30d7d5aae1ed24b21ed5591130c50c49978ff50484a819d8d29bf274e2fc7ed7c39f53646838c3f72969314005bab52aa3e0dac9f91bc7fa8242631220f079e770a81f394f7453c8ee54961a573ea801a768b73fc3fe56a59ec58fdce13f3f48ff6aec158cffb4cf9aac67f9a8a996719801de3dfa932629e05cfd34fd0990fca3f6708ff6ae2cf558fdf572e155d1811bf92d0fd350485e40990c001d5c8f395d15e2148c99d8173a2f05d740a68fcb504858601eae2d4c0d11631ac3f3560a9b42f1db53c17
]

private def stream3_1 : List Nat := [
0x764cba6a1234027482a4596a458ec4d434856bbdeae2d850a095089696c9632dad1bbb3ba4c6de83210daf21fb2016a090c5c9396ec3122dfe3e2d5b1635702dac9cd3eb3f83ecace8c6381981e574774ce8cd40b68973d27d8de83210daf21dd1fc127690134d35f1f66a0909a548b7cea2cdff1d1b8fe3f4d193fe3cd2b504860a9959be7449b9896a090c5cd3a45bead8ae05b39a9fdd19f507e0a8c71508ef56de44c8c7a3153c93b50485af47839a6477a82c31d9275f65fd3b3325a0cf62bb7f634458d158972ae9ecaa847799ca81796b43b85463c4f4bc637a3534c6cbafc03f0a10541a7b4d48588f314e9a8a85473ccc5e32acaea139fd899067810546f48cfa8243eead4b3c0edf3362c42da3da5c03b9e5709858cb3c27606ee6fe8b57426457224ed5bf0e2d4c0d106b0f9d75f7a8336c24a69d4e5fab52a24765885b547,
0x11f0cec3efdfde30e91631669661640ca26732234276a29c37529dfa824336c2694df11993499a42b62b83bf74a734ff80feb6b805b5363b65c827b58558217135bd41218baa669c5b8f5922df56c570e94e69701d18868d2b446b73503fe3fce199355c5b2b3a32c6695c7ac9892b670a5b07cc9b71d720d18d29700eeb88a94c2d4fd192e1a56a090b0b2a1c6dfe16e382a4dd799561568ec3ef78c3a432858c59a59059834ad5df07ad9d81a36a090cdb0b7ce68ea15c0d190269ab62263b01931a50571cf08c9b5048585af873e6d0a6cdf24e42e39a81d43753a61a327e81955738e91d81758a69748d4350485d1b5bfbc1dbeefc730748ad8bac6987731a3327d5738e8a0c974902538ec06a1b57b925c24ed41219b619395f976f9b44767fc7f8ca7bc49cb542334e56c5702d9cd03f3fbeab98e8c6a0b94b807774ae216641f22e31fa35ae78c5b2,
0x2a14c6adec8f58f3877899205a558bfd2ed48b4bd51bd2f504860f7902a0549ed4ced88ed49a0dfab8b3bc75cc5cd9632f0fd70f7726a83ee15506350513a935262829b078d5e4152d887b556eb488414da59ddd2820f215716910fcd4bd41214ea918284ec410d41213a891a59ddd26c9e94667ca49083e7ae7cc404d41212fc6f113246ae2ce354248a46458d159f98a82265e0ed54b6a6a5ea090a5a488f31a871ebcbc81ed4124cea8d5716bec95c779e958e0b0ea3504855081eacf3877903e9546e3f6628aa6a4121a86ae01dc79bd2a8cbca7e9d43cda8242d7a3e3b6fb332c563b64da0ff8f623332e57e34ad4121e788e441dbeb08674b0ce45133bc5fa75ccb8cbb504866d84f79bfadb5e8f8ecd3b1c46d93683486183fe3fc93ab8b38e3358d15b8fdfe14e61799561568ef74c54c9deb7a824277cdb2b1a737d37,
0x63a824275c0e76cdbf44c3875b50486168e2ea8661220f3130df53ce3c270a75e7e01f41f23f6a0f504866d846295a967b14d20d324f1cda05a0ff0b68e33f27384fcfd062b504866d6e3147fc7f87b0c318e85ab8b54458c6b0fa4a1db42f53c17e170689decc9a687ac7a92f89189208f130875a837e01f48f8c56b1b0d6109213507a8242771233fa574ad06a64a69ecfb3a8336c2d79f36824e53642e3c3e714b431898c1febe14f39013ce813bb870c52c96653e95d813321e0f4c59263251330d82671b9c40c56a090bf00fa7c41ca66dc6fc79926692e15e68c783504864c7fe145e6483ce29e918bf4f451607a8ccb4697df7a9513712311e2552612a00eb0f017e1790c512643752c7c62b58d90a06b09334847a89313087ab50484a9139245f54aa404d41219b6662fe9cb71eb15356a56c54404a169680896926828774184d4,
0x990964475ebd41210eec57722fecb1a2b2a412e55be953c8cbd6a84450772a050878838c7b3cd2b16248a664fa2267246cf0c8abf60ee0ea26411d1212f021565717d4121e955c2441dbeb80734e8c4352fd41218dc5e45beaf91fbc44fcb3de56a59e33a666338fce4e57e5c628da05a0cd894b117fa967b4b80690795c256697eee5004d4b9d5716ba892c5ad7b5d82bc5da8ff50485941df81428a6364315a82420edf4f44fa1b265d41212c491a396d52f50484b0a468f71eb7a3ad2f87ce356ab8eca4b21d2fa956431c97ecbd91b472fd1d618ea090c2e18048bb11e13b0205518cf7649ab760ec0f217b17a11e4bf504862f1fc8b7c632f84d25c18ce8f79678ce3772bf2e6d02d11db0c1ed55a4b1615c7b53caa223b47fa824336c2cadfd6cd2a96314b542318ad62b52cf2b719b19d2d863c4cda05a2141e40759a8283,
0x206a7f5048496441e4f07cbb5f0e7d4d8e30f98c25a41e499313ce6e8400e15038e598c6d4fa6695cc5441040423d3fb353fc53c6bcff9d4d89f98c3fc298c41fe3d3583564292ea090add72ead1220eb798356c6be1cfa9b2333501c7d263096907cc5000f3b85c742a05010b30ef4f9992577dfcbe9da30c2171ead5111f1646b0ff0aa6d0bd83f6551b07ab7467cd4b71d90ff16f09c94f16fe96bf3dcbb729b1de624fa2872fa82424fb90724e6bd1f1d9a463c99671033b245f504869cbf4b47ac54cb72441d511130d390aa356c35867693f48f378c778d40e3e3d1922d7958d1592ba0b0d3d412111c883bd62a65b869c8f56c97d397ea88898858b9beae2df99509158d1078a0f29e3b9a69f9c678c9152713f5faf5e40c006f2068ee9d46fd4121ab8b344282614917e6e651916329ed1a452497acdee91dc82c,
0x54ec1519161e33d2eed31b7a37e3208147f481da98cfa8242661233d98a2f2760a8cf19e977698dbd1bf19040a3fa40ed4c67d6bc2b6f5e90fbd3a5a0cf628ac0d9a22a12f2540788a8cdd1e998de11e1885a5fa8243eb05c1dbe2f9a669d4e968ad8a888287507793394185421d6ab7b27ea98a373b51eb1e70d61063322fea090df72f0756c3489332635217c5fd41216bd1f220edf34834e935bb345f719d5c59c70e8b196d22bef9f82f370a730ab077aad02fa82422391076f9a723d5b0d3a7f5d5c5aa13f31a22c68ac5409107776a38c6b122ae33e889ce6f0d318ae1df2032f326789ebda72fcdefed63ebd212bfae9f5a45a005c94d39332617d9da9fd41217ac54cb701e5e69cad869ea090876d7a3e3b0734e348c75bc990345e1d1d921a1ce1348ea97e81785c17d412134c1d6f17f1d3ed7a3e3b348c79324a,
0xa7f5cdd8e0d63f5ea09096252e458f2dac09e4aea6f50486c579976df55825c55aa79a6e8900c07bc60567b58c3c033459a590598c1e90fbd5c5aa126ea8d2340261474a457af504865fee0ed7a3cd396ecd17dc671671c3a2c65b4cadefaf31bd561ba156bd669eff2fd19286ea53ba3f837e9d71d826e69ea090fac1dbe75c40407bc614cf016327359a3fa5986da590f5ed9e9b9d87ade33d7a3210daf21dd1fc02fa8336dd0404531ac9cf0f4083f80491328f7af487de5fc35bfaefb8b6e887458d958d18673b9c6c9c5b5fb5f6de45f85d08d8e3916055860a7b3f80cc8397e8fb34212e53c67d86ceeaa536eedfd7a8243ee0e69cad92f874746f5d5836de5630854b2c42da63cf3812ba97ea090aa123237e0abd65b57e58a58858273819c993df63dd2023e9546f5e90fbc5c173f32c65b4bcdfb55855a19d37,
0xff01f779395134b51a59621e4a67b0316c8c750485c10f6a441dbeb383134833eb99c61f933fc78c5444b42da3c232d1d9c20810660fe063bcf89b925475048716441dbe698b15bb9ec1a43664cf68b6a965883ac71b8e42d1474c785ddf56aa27eb5ac5b06cbc84280c5a8283ddf504862349ddd86245bf57719611e5b80b5a7704867c92c09daaa2447504843b2be28399c1a6545e2b158e67cd99dcbdd93d6494e79397e99773d5f89f3d7a4f8bb479f2fd4121e5c269f36891073fe3fc17e4f2f5aa119a723d5b3d70e983ab8b5423443c43be5e69fd7907a254274c4c76b07ae8debc1ab872e61cf6fa99816dd95c05c85c4f5ea090fb9fe55c5ad72d903a323f322b4f6764f187948a74c4d00b97d4121c1c8d5c5aa12323f322b2c6541cbb742453d730a48f07ae989c1672fafecf21630513783d346,
0xb40d5a6ac13928829e03c9f39c8cea090b0224c48e7eec88ed3b3628ced86529983afebd496e1577b5f5266071d410ddb2d7d449a233ab8b7dc34458c6a785eff0ae70d9d4121e1cfc8dc654871b5718024b70a779a9a8ea09086f516c9fe13455c5bee1a22c70f8d4f0a17925abf199fd767804b96fa7c171ab70b268aeee7786d8516c6f86ba6cea09086e8f6c9fe13455c5bee1a22c70f8d4f0a17925abf199fd767804b96fa7c171ab70b268aeee7719286d853ba64237e40e17ea8eb7411b6f3bbea09086ed7c39fb8c625ad6f356362936cc5e1c9719f9579ba21b43aa94db9b3ad5c6004a492db54b488e6fca7248743e0d98d9d26ae14eef799844760513231d4121a7cf7a441dbeb3cad467469cadd2f16836818bc44ff999c19f49ca88628b10f34771c54629a851082691c61f78cd8dd891daae5fa824311,
0x776faa503f0849f9d12e22e41cea090c98feb50de2d766ac4b8725e00db996a6776c064854a56c23457039a2387823e291cee87fde958315b353d9cc6b30f40806f50484376be1cfbd55c6312d6b79ab49c3a0ab3a31c7873bc0141a3fe0ab69c112922455b4e325244644f6fa82421beed1e112688ccff2ae2ce358dd7b8fdf5e6fdaac2ad465370af6f266acc18723593997820461e11d410dd153c4672c1dbe2f8a8d64e73b40ae5fc6445879dfdbe9c27ea438c6714439e3d44a4480bcefddffef4483286a6c3c8708738ae5f50485829989da9a301e1341a8bea090b3917837ce900f296c1bb51064e635881183d19219086cdb0eeb0f40cc1ea090a2632b22b4883b7ce69d775f5048785917383c28cea090ad4376be1cf83dc6719523781c4af08fae32bb9cc36e3181e6547493bb79b1047504856b1993,
0x8cfa538d5b122ae3395d8fe8b10e88acf6e8d05419fdef18748650b18b34b20b3011d89ad52d71412d93bb125c9887c3ce28e746afb983d410dd86022f205fa266d61f3c230c8289ecc013a98fb13bb2a2c611d41210dc220f83393bba4d70d895b2def44efc6c8e8c9fc8d13823a8243d2c67220ead9a135e2d42d089c9bfa1cea090aa14883b7ee37da4883bf4aad86bd1374839a7cd03c199d130a78ca1b703c63c1ea090d8af32ee441dbeb1baeab04b8ab54f08f4ac9cf64ad91935e0ac4de29161d30a08e6a4ddd8d08d81451849c985705a901823abd07774ace2a55ccb712210423f2f80ac223fe047504843711addb2111563fce1d5c5ac6ebe0ee318e1ce32d63bdbd858d5a1d24db3a8242b55e65d83aac12e2ad53c7f87474639e94e38ca2aad89b854e63068b16f9ee2e19ce6359fabbe4047106e42e983d41215c0,
0x27b0bc3378c39d06d6317dade72eeca882a073aed50d8c81b61b82d51256b96c887d41210dc2a0e8b009b7836c24a28c142d44940a9398e1d0543504862f220edf6de150fd5028e6a6304ea090ae72c844dbeba4b28bac7480da2ba9c99ce8d5159510952deed45e00db2750485f99f6a46c6e308ea09086e11076bd1e6bd19cece7c6a84f2057d8aedd6b194130a0fe36c0140af5d01a4e1d1158068042bf50437218b8d8511257a3e0ae15fa82095aa431e4af0aa6e52c07a29d215fa8242899eb916fb2782579ce3e6515f795faccca89171b01ac51e38422614637415cd74e2f8d08d823e5bd1eb0f38439438c16af1ea090e1eae2df98a09509222441dbeb1e0ee31fdd71b6009253740a935b28745464556b8e616a9c088994530fe5fc673ae4cd4c43e1e7143fea0ad43708d5c5aa13f32c64b58348875cee15,
0x5a85b5a1933974a083d13c83a33bf4211cea3932329c1ab53f46db8c2de984a39d41215abd903d8b255b3a52fde40c0205a068c31da8f3a1f85a1b04cd511dc8e1ade28c2a9f7327504843774e071b035e772649caf50d63a846e95c4d02894868193a425a04c927137f439d41210dcb50b697a86b1d424c5892b89a041ab5bd93a8242b50dc22910a840e7717ee338de43a556c35e649cdbcbc205226e90734f9a059799ca79b733032a18c0f17f504851f22f222b8bd4358361134ae3740a7722521a039d3d4969127915064ea09086ebbb15f60758cf564f4aad86bc722a02f9e5dd9d20130e96f9306d849da98294236c80c2fe8255111602a09d41215ce56860ae970bd548838be57aeb1af4041b89afb3b53050c830f1b60bfa42f205e05056f89aa22380564de2a1d0543504870e43839c94117844ede6a8a892615874458,
0x12733f0797d73103e1f3283a49ddbcd8b77a8242d90dc1cb705f6be1cfdc6a844b4118b4883b95e6bc6c4ad88fb7f4a5acc9d1fa49785fd2be033b3964825ce201a010afd4121916fbe7c199d79328b0f5503ca5813ba34493b1ce9802a46b07998596c7ea593a57c4dd21b71aaa5d50c90ef2672bf50486441dbe734f9f06675e4a78adba2dba24a58cc0ca80f6df485ff0285ac4a56f3569387474682a8302bf46b07aa4fa8c518f98bff50484af0dc5f0780a3cd785fd412117c1ead927735c56c7fd8aecbe191946e917f484e413a151ba5ff0299bb0b2a523919726ae101c60d034ffd7a241074679084277e51e8c5859fe65d3d5c1529e40c02069ffaa1268b7bfd46d286c9095e97fe90aa223835049f2a874857a09911f11a94f1632d074dbd1f9bc9a083d11b2244705ffbd209d412191,
0x27f2aa9ef6c78576a88c9c7fcd2eb17dce201950a0127b0aced1637fd5b88eea4d02fe90fbc59c771b2770b7eebfdaa21771ff1fe0be235befe954cc9fbde0ced1f009bfcc6178fe43836c650708445bfeefe3f90e1940c7f7effad4471471cc1c43d87a240ffabd0449bfba33821810c62765c870e38c90c88e2887b7fd5f69191b0ba22c4c73d9b9066405c1dde5af864247a8242b38ad0bcc4b4a84cc80f2f5584dc2a3517d51a470147ceca087f2ecf5c8706d96a8df0899e1145263e5c6317f5161d1a7b98f82ef52391eb740c93463bedfe866f19c177698dba1bf68c77f83a8242b9de95d2075d606d98945383b564bcfa3e2a21fe685a40f3a9ddd23ecc8c07e9eb19b4d8ade02e70e8c5443b45491363e051f5c095801fa6010f8d4c31b3a8242b50dc5f2792eaec17ac3fe24e53c11adf77c28f256b8f0e5485a071,
0x2a324727ebb54a77e4ea1aaa57932453c754a7d5c592d53f48777270b7b603cf2753bba577dfcb715082257b5f092d151458c5fe4a50e8897468028347fc3ceaa20546b0e83ecff88b857eefeb7dff49e49cbbeefed7c22ac544312bc9497744ba340141a3fe6ffb164b8abcdd08750dd4ad9857e92934821d34954ad98bbe8be7f88f8a8917fb7461f619c9713f5ddff0a7b776fc6408d9afb7fd4121874917dcdae0cf0bf7a43effbdfee32a4e0bd616e2a115ed67980e73850c06770087300c79d7462ba63f02a1d11add861ac9fe0b9c05f3b80439806e0eba376e880fa85fa8242eb90e922600d5c784779a9e8ed4c9382819da3dd90e4a59c2947be2dd0179c23560e40e03277075838708830af82fd25244b4812b1287076af72c124e256e553c9da3e624f9374f6e98dd50fd86e14a3c385f16e86ac1c027f7ef328804,
0xd78d88eaad885abcfa8f438947ec4ea090a4448bed2451d75069e750df7f36254219c225f8d5511371af866725a3bc8b754a7ea0908770e9d2ad203b9c3a32b62d01cc1ad63b023ce26e7450253c11d412180a3c1cd6b1d819812c34dc99c67dabcfa3e2a2685208f5c7b16c96001eb9dbfec3a0f439c2eb1f32e901fb6f42ab63d07503cbfabcfbd940b3c81d755098100f7908b25ae649500fd6be1f892d458cd1801c31c81981925e607ea09086e8f0735e9dc05ff9ff1c6675d4121542486071f8514528c3dffa82421bae035e770735c56ca79b13a5ff579f6f228b232a268db2c2d0e94fd5424887e67dab18bddb233a341568dfed6752dbbf2e427eb8856cffd412183c6a7d45309680f3131ce89e663c230ff10b2961ba0e31d7504861d1d72446a95c7a881ddea3e3327bec2cffd41b7a16366c9e9,
0x1ba1a6a9fd692f8b431be1bd77f89d41218b38d15910764e2eae14f392abdf75afd40229e13732fa329e3184acb8baf6ac979f268a7e9096e3d653e4f12a3abcfd3f626ac5c113d0a414678f0123eb1db7a16c67701bbec7495eca276211e955b1d39d411e91fb4763a82425fbc840b365d513a2441dda9e58c920e8f4023a8242b39739107a7cd78d895b11f6f7a2e95ec9d19ce1f62c4c36cd3fa82421baa103a8ede85e0845228962690da354847e0a8571b33076a0be955b145182a473ec5a905947a82423f03f5220e838f0817b878d628e46f4a90e32e42f0d1f07504858191f220e6bd019d8446b07d873385679011d5a42185a008ea090b971ab4883efe6c4b49d2c4d6815b1466b501c721851e8d552a889b9c33394f1985ef7fd412108f4a0e3d8ad98e6b4a3d41216bcee4b220ee9,
0x74833ea090c883b7ce60e69ce1efd5fa85d97d412191074aa8047383ca3ce3d68bc67d4121356079351b04ff97753c47cec6735ac7a7fe2df0a2c99b751e739c28f546cbe3cfe15dc5ef6be10b3002520a9de1cb893eae8c880a3d8b25625c04e118c41941da82f494bdfc4b8f3740bf45615d412108fa5120ea8c8af0a79defa054f3dfd5a48745a02ae74603e7fafae71944ffa824267cd4ff3ceec9224e4c9dc2b9c8903ee2955c2b9c057a8243220e6b41156ce96e2cbbded7c2099801291de2252a9f574644065f504856eb0ead116bec4b849ca8522b788aa552b668c46b7e15df9d1bdf1be26e53c876f4b87027b7147c8cf86ca987e15157bf66a7f9e776453ce17d209bde9cccbec66c9cd7166792912c68fd24ec11d54c1e35318b8ea0908ce8f9dbb2039ad63bae9f17daf12e98de1008a3d71e,
0x10befb5e25ad11f1b92e12945fbfad90c84068fdf8e261b692c4edd56ec846fcd9479e277868f8a8917b587f130bdef92e1432efdfd6156f0db211bf3651e789d5e8ddd8d9ba1d7246425efe99f353fcf3a9e35f0f0b31294286b5f8773f3fcf397867fa8242eb0dcd8ade85f7d691ef1e85a093e08cea98900c0ce70fb0c19a98c42e9bbaf486e2a319e4d5b22c6bf8e251e110ac13f7c949a4b470d50104ddefe98862713a8243efb2f22719882487a7dfd4121e0c883aa639c3ec1e51e31eb45e33ea090b067f9156d2024f82a3d2151dbd0a33c98f42b7719ffdf76475b0c35fc712d248f0892940468d1e9d7a4f608cb1ff2eea79f147b7c1c71bf1885e63e8871eb87e7fd9daee15b2e621e9f7d23bdfd6186b0ab2fa421d92ab47067633bb23035c5691ef5a065c9f72c1b38254f35373883a,
0x58657e58475ead52b43adeaa02b3879e7bd60a41e75775de7dd69ec91f1d41d7a824260122779719521c46b33a6e2ef4f26004f8778afcb0cb0879d412125b06454f2e36e42a4389e748613cb3c95ec56e23a7bad701af3baee4b26bb8745a47465a0d1e3e241f7d4c6ac7504841dbe72c744819557e9d825f5ce29a5d65d2c4e9577bfa364647e8b232d1ec0107eb88b91efedc7dfc4b0c459a22982c70f91942f2ef47aa94e2ef50484376b07c4dbd1ff1bab491293211bf1dd46e2fc83989d412186eeab7910764237e3ba17e3cd072eba8242a84e3cdd122dff4ccf8fb9995bb2f68e0492992ab02e8c4706348fd412147b8238f4883b7dba1672e7232521cc8dc73b127c095441047046c63989d41218b9125c1cc1cec4a5510411b3eb18e48f7e38986da491fa8243755bb211bf48838bf1e683d89dc7,
0x1afd412160bd603a9e73db9151925903b54d8bae92f3f19a3e68743a8242b80d79ddd2b38316fae12ee67c23bab2323dad04a8e7f858c23d36a43a6cc6426d047ea090adc6317877aa9127225c59cb9cd5acd11858f68f0aebaabcdd10da1d3212df4864e545579f6f2189fe2a230b3488f504869f7107496daa5a2a226c3847c5be1459335dea090ad7141ccd8ce1629e3493caef1ccfa033b73c9d3f3f98813435fc5a49be0de8dfbbf3cea090e8dbf0133e5dd77cb5dea090d5e7cc00f6a441cff0ef39726a70fa9e81e13b052ee1061c3e43e8e1480dcbd412125c898016d1de14738e425f532cf09d829770830e1f0e5ea1c22143f09d4161b8c6271a3b2ed77a82434fb89c644a92e3d1ea090ad626b540eec8f4cb5879c733e80bad82f596753ce7c9b723ac2a339c204f38f3a290601cf3bc27c,
0x2090e1e441e2d6e4e44b9356b296163da5523d03c2556e8c2f61f50485672e6c8cb780edf47add19f19c35a093c82a161f50485670a901dbeeb33833e18a270f9f6f233c9b0c01e4104a080c31d7aed86792c30b7e6bfc0619fa8242b38ad18756a6fcbcf2c8c67c8947b5a094122a122755a22f0eb738d5a89e09c89597f9ab5b8e12ec2c65afa36631661f504856aa26b58f5522ec8e90b38eb0eb8b3dcf5fa30085280c3c47086bcff44968c38911d7a2338ca91d6d7aeeeb01e5aef49e49c7fd0127dafd5686bd5a9ad777580dd750485672e6600b784a50280e778b748936a64ef892828f28b29e0d65d75048626ad0f55220eec8b385b4eb979e602bbba41dcc00f40f09d63a2ec1cf30e7081da61424475ea090ad52b43d5686441dbeb3975b8cd6a5e776bce562ac5509add7cf25e75eefe355e5370efaf20a8892db5,
0x36acb59ac9f57b96092929e51c9692ca857bfccaf0a5097a63f7f9dba9173a24fd99e0f5498d4c433302290e8f5f47d8b4c8b416b24b2a15bf6b7bfccae0a5097a5f523e10d8cb22e1b70b61c02970e812f6671a95c5efaf8bd6b64626a6aea3aa13aff325daf62d6ed704892ca85b5bdfe65704bd2fa91f286d1705b1909df17e1d03806bd41216b25b7f6b7bc3cd7cea78500b9cba8bb0bb456457933b5ea09092f48afff9aa141ea931a448d49484c7ef3d4c3ea090a4b48b7e0f5494d2ed2ec2ea2e737179ca79793be316af92f6ac96c8c4d59bd1dd6dd03a0e0157a874d24c84ebd4121b8d3c1d25b6a9b8a889b0e11f151651e4cd77a43eebb7889d7775ae03a57086289c3d5e7d919e40cf3c2cfec2e3a340142f2276f665f45d80c39c207c1b310e8cfd
]

private def stream3 : List Nat :=
  (List.flatten [stream3_0, stream3_1]).map (decodeChunk 11 256)

private def exportData3 : List Nat := [
0x1683104111190436,
0x6891d00a0439,
0x7867145050440843a,
0x39003025c8120825b,
0x87016130155,
0x5a0ce11111214281ed,
0x410c872c208142428225c,
0x631c2e8268376,
0x893048484c38922128410c423c117,
0x214ae0221112a1ac403,
0xd070895044283ed,
0x341c222808268297,
0x882e534109042e,
0x2c832a14a14090156,
0x8244428428082282148,
0x242870941110259,
0x319040228a23a,
0xe0150884108cd829f,
0x902521086c12020c98311,
0x4a1040e0304a81114276,
0x41111a044bc294,
0x16230341440b,
0xd06320d149a0071,
0xe045068150a150,
0x1b0a20534108cd817c,
0x1b2b144a031422168,
0x60081a0680cd82d9,
0x14114a080c0942428a042fb,
0x2e098110450680cd821c,
0xd851028228423878145,
0xe18d20728232f1c4b423b,
0xc71d40a10a0c9833f,
0x1a05214202246094e6d62c343,
0x60580a10a0c9836b,
0x438460d149a0296,
0x58a5f02c50701dc,
0x1357028a11010f,
0x1970240c91a82c538c186a0a6,
0x2e0581941142a01851420d3,
0x461100409d04420dc,
0xe41421112a0230bc,
0xc2d01110900e4,
0x781421112a02312f,
0x510405146164,
0x310290a29cf0230ac,
0xf004629aa023010,
0x441a2506842050060,
0x1517012d024110900b5,
0x8c029aa02301b,
0x102420a2550c2353021,
0x616104090042,
0x12404111a02142a0a0,
0x2140204185142240448a0d4,
0xaa0448812480828020,
0xac0cb04212432c3127,
0x1091e360892090130,
0x42826f8151,
0x34480414d0950163,
0x34808384a8a292142a16e,
0x1085049873172,
0x71805d0c802064828173,
0x160640e070d0508819d,
0x1c022620666e0d2,
0x31c2e82681a1,
0x3c0cd14454048130bf,
0x15407828548142280f6,
0x1604809c3045080428208d0ce0a1,
0x4483a096412480c3,
0x3f03728a8a342c3121,
0x17a042085050a1c141,
0x90201c0968d410a92311f,
0x60e04a190139,
0x16118142a17f,
0x6418a242851204183,
0x2419a0a120894481b2,
0x2908217050908682481bb,
0xe3968141110901d5,
0x1121c210a0901dd,
0x2f12081090421f4,
0x1b0161ca2a28041b129,
0x24092825a010a0900bd,
0x4a1a0b96317b,
0x1d82c50f009f,
0x408b403184089,
0x49411504810a0900f3,
0x70a0d01a0ca1ba,
0x860384422204108e7317e,
0x1a13844504d0b4220de,
0x5e8150a0228a2c118,
0x90080c08c90a11004b,
0x70a50702a68208ca821c0fa,
0x1d806c013029aa063022,
0x22088220285041c1c09e,
0x560010480a0087,
0x421004243c30af,
0x1603904810a0900c1,
0x8e00580a813c0401018542810c,
0x2e0c112190052,
0xfe02202050170,
0x52121100a019f,
0x3423203c31b3,
0x684281c2250810d0631eb,
0x1a12502c130b3,
0xd050387020408524131ec,
0x7f00080501ee,
0x17432108128a1f2,
0x25050da1c1fd,
0x4a121430631fe,
0x4243c3c0409008f,
0x1a10a070958a38a043114,
0x3e008040e1e02028314f,
0x50881e18900a4,
0x48d160e14222508104428188,
0x10c0d818a112a10901f5,
0xa140a0638b126,
0x9044dc6601a2,
0x280409042104090207,
0x528a046a041472e0d060c6,
0x1a10d01c68a053,
0x2410d01890a07a,
0x1100100202040c1c07e,
0xd01406021442060630c4,
0xec03600403029aa06301a,
0x89701241110098,
0x7c1a1420b14b86db067,
0x29a148382120068,
0x3e0d09901328a5c333079,
0x2411348c402142a08c,
0x1d806c008118829aa06302a,
0x481083018031,
0x14641210b044508c284a04036,
0x1468240e11094248e043043,
0xa341432084041468a044,
0x50d04421150049,
0xa341434040428a2848076,
0xd05089504428066,
0x64142020d82104a488808a,
0x3c0b81b0f044954299c08e,
0xc2a045502208092,
0x8502221284278d0b0a9,
0x6e0251680ccce0b6,
0x70708950442807b,
0x32028509048104a258666db0b1,
0x24483828545a3822422054,
0x707091104082142a074,
0x12d0c7021c090,
0x24483828a24504d02091,
0x3c2c20814142a03e,
0x340441148203309a,
0x705a072a08891110a021c08d,
0xe0e28a0401f,
0x348d1e0890412404061,
0x2c044425084f0a08b075,
0xc282850a48420409c,
0x2822944408950442800d,
0x50a050306305a,
0x62914283c111682508a821c05b,
0x8822448ac14a803a,
0x1f011d078251a0a1c037,
0x71804b42a09021421848a04f,
0xa290210820104803b,
0x6e02720264199c080,
0xa28481c3009,
0x1204b46a049d001e,
0xe0e28a110059,
0x111084c4281086305f,
0x148044810a09006a,
0x504c40941438a1c014,
0x502221904a0a1c5063003,
0x19e012d1218e0214a1410c128a019,
0x48c8124528a140c241301c,
0xec03600408cc14ca6063002,
0x28d0481c221284e813015,
0x51c0409202042025,
0x1d801c02810207065822651061300a,
0x48a41422881c3018,
0x7c18a9a08504b401d,
0xa20311045090670a11324f0613008,
0x208a120714a254c81300c,
0x48140c3864850104234005,
0x240a061c31281089a0428200b,
0x88228483644e5122243044613000
]
private def exports3 : List (Nat × (Nat × Nat)) :=
  exportData3.map fun word =>
    (word &&& 2047,
      decodeExport 22 (word >>> 11) 0 (0, 0))

private def stream4_0 : List Nat := [
0x36cd146a247cfa8453c812ed25a21e500e73602da551ec2aa514b2280df3d1eef2ce73ec1242160d76b6cd1647826824a743ca00d80b63a09553994068e651fce50059dade666508d811280db34564ea70b5da5d4d3962f6954a036cd156d17502d088a012f9b78759ce35038082381b668abfd4f79b9dcfb668b2396eaf3ec212410b416a487b1adc081461e10809b09a1dc13387407436cd164f4e7b05b35035a07902db34591e05152150ae709939b11ec16e3eb6cd1647ab8b8962cc8266b82443e051511508b7273d88d2db3454cf27dd52225b6cd1609147187bde0524ea8500dae58f511f2e88b08e6e624e4db668afa11b54e170495fd4c21076d6d8341a5086be6b6bab4cbea098cfd196841fb668b00def4e16ce912cc811a51f5204c55280c851c8cec78528cdfd9cb7199295e983e1f94c91c824a861d12e4de9,
0x45f7a70b49e4a441edeaf8ca4d22d2aa2aa5655fbfa9064e7c2a366d9a299e19a53aecce8cf36cd1591147bb13fbd385b2432520f3263d92ea41ffa90637e5010ba572f52342ff4134ee0910f46c64e5488cc1a88fdb817662cc58c3cf60c5d275e685f4733cf472ce46cd9ec226508d1b668b99fba5825b10e76e8d0399b998e6236667b02900d198bb64ed2e872c33d7fb59586f1ea11d0cb8c6a7b5eadb345cff47eea905a0794aed75c5046623a6b5f096646619e892d0312db34563068ca7596906384ae5ea21c280d2806561bc7a8312cfc2f0bec7d18e18932f813b4312db3456b665aa70b6ba65e6be41a1bcdb3451a891f4296589312a70b92608cf72aa0d1da32f0bc051b037416e733d84aa93c2fb668a796e8f72ce34485c1d1d12d06f217d4591f42eba7cd212cb5c9bd33b2808fa43e10a092bfa95da6f22fa6b280,
0x7b101889de60d2c12da0b01daf9ad8cf1ae9acca92b3433318e14b0d2d9ec40622958961dba099e03a566a5b46f18c52d9277883b3d846118ef12db5af873f055ca67067a586d9a2c8f4ea6919963c2bb61e8c9de60d450c62554acdb345ab8b63068c0b2cc596906946b6386988b20eeaf4ac2da361ec34d40622d1e58cc6e067862c8ad8b9a11789a1aafdb3456a668868a86c7a4f70b34ee2854870576b43d86b280c45aa8ef1883960a0d21e19d6959af15bd5c5c521702563d24655ae5746c69aabd788862afd2da3646634d55edc0430c58bc4c5c959ade015e89ca70ba8b4e59629345b90033e0a8b712936cd164c24f02db110c20b2e219a4d6d9a286e8b5194861ef4e578cec60e679dba9a23a7beeb34845ad32e358d1a3a6d9a2c8e5b8eca70733c6bedd4d23311d2c7f66346ad2ae862c916b4f34732e31a9efb7db3,
0x8a48284a4f70b72cf1bb0309a430c407f6bcbb71c95edd714690a8d3846db34582c7a8f755468468672634e34869ab9c9cc6b85786d8a082e7b4bbd137b2e4726db345f734c34834e8fda6b6c5cb3f6eb82e686db34568c8a4828f70b69069434e6986e067862c8ad8b9a1193bf520c5e2684d68669a5e264edb3456fe6c1288cfa016c88e4c870c9cd68ebc5fe3760616b280a1535536f0a07257b5e54298620a33e688aa871bad5536cd16e34e16898d05278acf999e202cb4688aa973a7fbe594e4db668b57148699eecb5b668a87016d68d64d549486886a9c2c9db668b5717149ee5986c4d6949b668b0bfbd39f51f478e4f0b5c2d5e958f17a84a485f6cd14374aca78428247a8afea43b5da8cb5b2f518c25835c155c58413e1068ae67b5f21035d3c32566c65978466be6ba328b0dbc85f5eadb3450dd2b29d0710c2e269eaa85457,
0x30c864093b721c4226c4b43c144d90b71f9d17d88d2db3457860b64c650b21e36cdd803793c4b3c336f199ece290b04ee09089a65c664de0f0db668adf827c71b5ee7d4c88ec1a8a599010d6c9cdfb4c45240a3c676f65088c415f64edb345f7544542f1b4c6d9a2b277bd3bc676f64d30ec12647d0a84a3dde1e34993b6cd164fef4f1641d9d11d228cfa9f3e0bad6a8396cf39d836cd165508c227bc592a149da636cd15ea0baa293dda5151150a4fc2c594aac9d12dbb80c4631016d93b6cd15d7effb9a434a6d986ebc4fb065c0f1938a43013c5f3276bec1972c8464b6898bc5b668ad20d2816d30c9c418495e253cdb3456885bfbd385c0442effe7bc342d21220f37f36d68ebb243593223554231a258b7070b963161aa7edd6c5de37606177e44080af2edc7257b75c42a34d46b3f53c7ba4fc9c878933217db345ab8b,
0x6ee808f482fbaff6795413c823741a64ab6d9a2c8e5814f9f9f529216e5536ce4eddc4f8ca64413b2447718e4a96d9a2c467bd39f516caf195195b668b28d141eee59639b9a74a86d986ed4c6353dcaa1182c7863b66c46c86ee6cc50e420426b16b4076b23446aa94cdb345f7a75423e881413c824934a56dd7779206b7769ee5508c161db1c8362744ed23f4b9463326c89406cc8128feb4a4504a36d9a2b7148f67e1afc5fa73382d02d89cfaa5036cd173f268dd9ef4ea33ea3e893c4615cb7195089b668b5717ef4ec9cbfdd7778a47a872c69484427c694804a044b21649cd78d3182dc1c26c4c585162e3642dc7e36eab4664edcc9da8adc4dfcd825d809ee786b80b1a4c1b9c1d2ddb8ed0c90236ba1c4a06cbe76411900db3456ee0b33264c650b10b342bd14f88d2db34584467465af70b678e18adcc1511a0a349bf9b,
0xe0eab61ca56d9a2d39f31ea16d93b546598e60bb474487caa11a3a8734a32f09161f263fac9d1f6b678ced7f7b2808844500842824afea57697a90d40353d13f9ad0f6cd15403de9f3f268a33ea2d23e893a196d49368d40350cb67a00e831bcd88e08fe10914fb4a21ed9a2b6468c2db3187909b557f0db345d55b8a70b41d5632b4cd8884d716cc6c830884875a1ed9a2ca57bd385c9d401fc2051a2d29091a3cfd8794a8b08d3b55076bb14341a8b2e0a806b226ee3e9f41fc35401441fc1bb822bd4a01b668bef4ea847d1028a3b8e52b515bfb3d91376a364883e1136cd15ea3de9e3edfcdc6d3093224091f530c7f6ce54254a1123f2952794ce163fb668a4f25d5e023de9dcb2349df2ebbbc806b72a52ad2a8272ce8ee449af4a96d9a2b711c929f5059462e7908548407b9cb95476e950332954db34542c,
0x2fd200e65516f46fe6cf7987c66c8855c964a8537a6d9a2caa33a2837b85c4533c70c56d04de8fb065d0f11f8c950a9a9b1144b66c8de9b668ade99ffb85b77285324eb90fb554226b46b26aa3622bc7f3b814448f37a6d9a286f2788ca742ce4a85324ebb554308be2d839ef4aa6d9a2ca95385b99725bf9b50a3de64b0a153996d9a2b3a7254182d9e387f715aa334149dbd1cc9ccb5f60cba333d9c54a96d9a2b337254282d934b43e67228b3848e33548f1d714437a6d9a2b2d7bc9cd390b392a0db668a6f0abd974634b0fee17513906b82c5143888bd08a4ee64698dc1fb62c32462e9aa1c4db0e3250e9418a323851051ce88de88202fc2fdaf19daff010f64599088d71f3d00ed7694524ab6ce529880b794424a9938b7273d08b26ee07954e7237b827a1b254c359fe0ccb8e927b92adb345a3d3fdda50d8a12193b93278b2955f33a4,
0x2792eaf010e5928d1a4d99005549b77e61292882ca8aaa6aaa1603be4945cd4648955344eaa859cdb554db345ab8ba70b92a7a872c9468a417e27c04469367779005e66fe6df41910f7987c66c8855c96dd929f42fdb668aaa8bccce8a0d114dd1ee16cf1c2c1a8c566c4d04de9c961c524a596e43179b50b0a26c8c2c5b6dd841bd36cd16443793a834467ba1670b74726a2c392a8c93aed550c0b711c6c4c15e6db34564413c947bd3b241af18e49dbb95536cd145fa9c2d47bb13b223d932446d3254a948037ec99c95065d461c6e0fd90652d8b15198ba4ebccc304202fdb66de8aa8598d6e64157b279e514a8dee4ea0c2fd0164e91c6f875e28e41417edb3456fe6c136785c9e1ef405850aa04a141552a2aa9b668ae65ee7a12a501e4b0e1a77ed51a4ec314b65ce7145382e65b51bdc8741421f0195450a618a5b996d9a2dd777a70b,
0xe0d86a35abb41dea61089f43ab8b2cc5146b85f6cd1617f7a70bfce169091079bf9b6b464875dac9911aaacf3de18c07c6c22fca34eb8099c97e7b668a09500f70b6ca151f41a6cdcaa97b3443525da8d67e6c8f749f9390f126628d6d5c231b23353332aa6c9a3b702a806d9a2c504a37bb961a4588bf6a800bf2aa35b7e6f15fdeca0221110610a092bfa95da5ea43fcf506e39522da51e8cb51076cd15e79799a53ddbd147090eed9f2d2d196753cd8993a4ec3c6ad19077f0416c441da7e412121e7b6cd16051a53ddbd2122030b31ae9e5a46c59fb2749dbba1022c8ea382eedb668b639bfb9a737a6d9a2c9a16b7bc0a70c24d3979b5ea1799552541bd1ecaa37b82c2d67766b554db34531af7a70b9ee0b0cb9b12a306cd90d98841024d68d64d54691c32405ac6c4a32d9ea44637a6a2b7f36097d06126448123de615e6d45,
0x1aac65af3f098142d0694afcca23fb2651e5579f7dc1b0d7768ff3c02bb41dea53e1451ac03b668aaa9ef4e16cdd9f7dc8228ac54c8d1ca3ae557d0ddc032a22a44106ab1982680ccfcf60ae5b43e552e0ba7798046c126003abd0bc8e9ba7a535a9aec4206bb83c814d2ab6d9a2d3aab2a903aa969cc326030f616e0b7041b672728a1f4066d1dce59d04cbb3982f6e0c036d9a2b714abe97363a8f7a7554e09f51f406686927e12d95d6e208209a2295ce72e27d0df3b7a3bb6d9a2c0a37a7bb4a2a116640649dae46a2c9468b8b771f4b70bccee0f20534cddb668a4c8dbc39dee7f47f053499c9a1d2af36d9a2bd25383aab20ed9a2d5c5fbd396640a35d3da51508d224ea34a69bb8fa8965b8826554d5dc036ab1982632a4aec1c44ef146b61779e6f469494851aab2cc6b8fca547f579946eed9f8587dc2d286a38e394cff55,
0x1191b093f8d52911186abfb8f09844226d9a2c7e2fd2a128def4f73a7b7f36e58595631757ddeef0191a8b82c48f9f31f01db49fc71161a5a489acfaee57a26604229ec7748acf08b3cb904dc9f8f626520c2061f6fa1b668a408df1ee9b4b3db668ab9d4e3d0b9001db3455fde33b8088f8059b9bf9b59e8ff9f679f128e4f271268c311fed9a28246c3dfc6c44b647d54781454b2eeeaf3e9f46a91fc7fb66fa1cf3e259e9393eb5cb3db668a361ef27f1b112dc2d951fcee78140bc6a59c611579f5dbe13e86d9a2aaa3bb7bc5621e2214feeb83e8807512751c332a592728e151a0817fb1151dcf02859c61156bb2f666ed6bcfbbb1662aa6c4c47f6cd15ec803ef4edfcdc7e175da842e78d878cfa9e8186b76a350a848076ce3fcf3e259e9393eb5d1fdb345048d87bc9fc6b707d5aac67771f544a7dce6511fd,
0x3bd4c2141257f9e2a93efb9194b06bcfd7e651712cc2f62f04499f115485576ae2e2c8b31ac55d8468482bd5555746c15039e291b668b27f7a754a5554c977a37206bcf96619e69c89328b0c1725d6a0e739eaaed9a2eed467b1eea10d7c39fafcb30bc22ee3e7adb3112d92260d0ae6504b82a8ec1a302e4bf4a5f4aacd5f53535d85576cd161c955f7a7bcc8597593391b847148e1aabaee0f20fa8515a4b83b04b5d28abb668befdb5d628a5fc5545521e4605576cd16f321620ca70b4968d0db3453fa3f8f72084ce5d6e97a5db345f744243c07e1236cd162b0af32af733d1269ce41ae3ce40e3db668a3565f7442846db345540a79343e651aa06d9a2b7f36c4108908dcf52c3e2ab93aa04226d9a28246c3de4fe362254a5b23ea44ddea91ab2eed0f0e60130bcca211b6cd14130baed42141273c9f,
0x1ad7c39f82a3382cc33cf736cd15b8bd2c35eebfb5e7d6c9158c4b9f43c611a66d5c5966456359896d9fae022173a8510b8d5e7d47218986a0e1939dc24e410fc0ef4e2080c23ed9a28d447396a793dc5939693a5d148bcd0f51f4aa9dfce514426356634291b67d2c9cc492c0224fcaaa20fc99f32a61ac496cb68f6223d2ed5c596f0aaa20598d6c345b2162fa7d8770d193614a30f1fd14d189693212d1311fc17d6d9a2a1a53f0564885b576a1083bd493e961169f0a28d779ed9a2c8e35ebe9c5210f51f4b271544792631a6def327cef39f113ea3d82d8a468d64121727ce70e92e379ea881d467e02a18ac617d3941549f31a11f6cd1593bde9cfa986b9fc39f95234c904e976cd17530490850bdc69c9fe78a42d22c916c5235164751eecf71421af3f28059904d166245ec291b668a290c41ef2755552a175da,
0x1ee43a672090fa2676d9a2b5c834577bc9c8e09215b2bf33225d6d96d0962a22778a9364492f12e4432c21b71f737226527531e8ddb668adfcd8250d06befd79db4804bea10bb95f20d27f1ab622b22a23012f0ed2e321a6d9a2be47b8593925f2604412306a2826433c67bc274347a890054c356ab18076931e0a2321a6d9a2fba1e1a621a4572d928411c12c70a3f2b915821a6d9a28264ea9f786a0bde1a410c3ac785cb1bb0d80d8b93154a14eba232034583e43a23f921a693312f3fa2036d0e0f826724699b668a87dc7149eef50ac9271488488462bcec847d456fe6ecf3e2138a46d9a28c5e2bfc047bc7e11155148e961210f11090f9fdd7519d42aba625d78d501ba534c2bfa5d31ae949f11fa5db34591ecea3dddc6a11cf6be1cfad916ccd8f624e80db666985b64e3dc939954113ee58a03625c80b78d335878b6ae3cf3aa406,
0x7ba2122021e49e2b9d723824831c2ae5fee1fdb7628461d52c962232e258e4a3f2a312909ea2b19c449b12f36f1332001ff426adb6c2652761550ee6d9c802a4cd9bb0e3c38ee49e2b88c08e04e55cb1fed5b3558c039238ce08ee6d9ab92ba1581576d9a2ca97bf25518d3bf6461b668b1d40ad35ef4e5b2a0fdc8e1af2a21b11231184d542992bf887c272d086a54629a7561ce16a1dc4e24e42ae1dcd5822382a04762a0d5fc38c8c0e0afe6eaa5101191e38aa8afe6b5f097a19b6d9f5e359008c050897d772bdaf851b85d24eb189d6d187897afde185d36cd162fa2329c1cb67bcb1ed9a2c8f0e866ccb54e5b4524565b275de205f5fc34a2c239844b962ff16276ddc21f85b05a89a2201041631744ca854e19181232710ba6ac11b811c70f496a221d63b7b668b81b5c4f51cfc457b85bc519e600f0899c9803e9000ea0820bf9b668a3b44b84bce8c8f,
0x13b6d9a1416228b6c136228edb34554c343964804bf2a1091ef4fc2878881ff44275e4f876dc2e18e22a16767f190273420758caf0643a84bc3b48004edbebfbd3e047db345174a7f5fde72023b7f364ecbb95f0d40a27f19ef0ba6d9a2824cda433dc2dbb0e393f8e290d88d80f798684f0d4f64e18f7a1e4551a62232034583e42090f314b25f13b6d9a29587b99b13b3761c7171490d023bd43d931009d6369a8fc2daa248e545be0a38a21d7902847db3455dcaf1a9507bc3535f089d3e18422cb010d7f8cf089a73db224b7284ad9272b0d6ec8ac8b2a0d453366ec38e2e2913e21a0477a87b2378444e71117a1c0ee02b4d47e1507ec918949621208aa89db6cd164e0f118b1d3b913324ec57832266a0d0007736cd14c3a11bdff6ac8c448848792764baef0dc954613d456338893625e26626040011f4474341741dc8487a8174db3451dc,
0x59a28f342b7ba8cb485a91005d21211090f24eb198d12e8175d880cb8ee8eaa039fe8ea2a8c2d5af506352a84630079b6cd15bf9bf752861261f1a203d44090ba6d9a28d62b3af89833c97ee76cc3563070bb95e2e8ee069ceecdf02d52758e0d15b05ab6cd17de9c2cfa0f52f65b2bc3f2610b50b56a2b7f360961f19a22d13dd22c27e4dc3cc9982e9b668bbbadeeb4f2712682e84fab88e5903f0dfcd93b48678cf784e59cdd0892f430e54c805d76cd141235ebe2b097271ef2f9db48070aee57c8449fc6ad88a88ac8c03a83b44bc8004edb668a4edef4e35ebe2b25f3b6900300e15dcaf1f89394709d6356cb96d96029a5464d8752831da4001f8d5b461e85cafca3b6cd16aed351c40bef4e16db2da291672d922b09ea2f0899c9803f03e90008203f1b668a4edeec209f119cef866d31fdb7445209ce2382768885aabd414749d6356c,
0x3de9caf5dcc6b02a1cc30a2163278ae8092413b11c359d528cb18cf3382ca6fe6fc6ad88e87d48925c960dd1628ae0ae36cd15ad0d0ce3def6560b64ad85b338db34531c1a9d521a7bd389cf720a8b667ad222b2853ae755adc59f61e5b4afc9765ccc90d37af46e39456c2b0afdfe66526c4bc5a44f09ccf82a3aad456fe6ddf91d0cf25d428c734e5144142186947e327656c2b0bd92c45a3e741a13b6d9a2fbadb31112f779971586a295d15e48e5b76648e3d891ded6d8eb1d7276db345abcffb8fc3ee0b50ba21e22049c9b8c6a62728a950861a51f8d1089775cee8ea9fe2d5a8a09c2446037f36efd1706b0bb26ed1e61f8db345ebe2b06a3cca11ef4e1718163070c34a32bd7717464e3e83d47c680bfcb65784c7ba4fd3092f060bd31683f6174db34593f8c5d1dc29cb7015b19060e678f1cb7c7e8e203142e9aad8f90f21891f02dc174d,
0x115ca98091c1a71577eccc84e75471c718ad9c1d54ed085b5b8aad879bb95182f332e49996d9a2b7f3609f1fbbd221c2521b03af3550a34edb34551d390b37f37e36987a67a444c4384a461a3debdbfdd734e2a26bbf9861dd3d145546237c37b3f910b6d9a2c597bd3a1e6fec3469d012de62058cb719911216d8ff70505f40eee08713fa212b413614d2df38810b6d9a2f1f57ef4ffb34834effcd7925c0c28f0d7b85034edb391ab3dc828e4a373c32b63be69f1fc7ea2c8eb196dfe42cc44fb08ddaa2115d0138c2382aefd9ee724cc9f6232754ad8879b668aa8def7b5483dcdb34591c858e3a9cb7c14a436061c9a9d56d9a2a897b92c221705eb0e39f3952719b3127d4394422bac48e0ab8ce36cd15ea3de9e1210f1bf9bf1827439371a646045c522526ee02e59ff6228aa38c3de5327fb7b1780f413c2061376d9a2f5e353128c01f8,
0xb3c62fd208fc9dd8bc0b68b533e994fb90705b5bcb9f84a32a7dc5dce51879328758969d60fc87c0fcb6cd169c2d6e96f07c132b6ae2f9520b6cd14c22123dd1081725df346edb3458a0a70b34e3be3448b807e3cea86a87863487a1c34b13ed950e6923a839468eb8b4428e6260f8b210f3516476fcaf7a839085aa1d159938b6dd4d98e03b4b8df18177f9d721e6a1e634d927cea1442e3070a38ee0410df07d8871a8a3f8664fa203d44164933343331d56d9a2fafef03decbde9ce59149efe3f49f576d9671c66d9a2a670f16c6068d8a16590fc44f6c42fe521b28f19b3a4e516d077226ef5fdef79cb1a7699419718415e4ddb668a23f7a70bfcdf4155bac7e0205a8ae08598637f27d2c22e291968b31508d7b86451869452f6a364e8c43d48096cae6c8f903c43d0998985e98c10b41fb7e7b672726e33831a8b8a472c2cc6b21691486679a50e,
0x2ec783547bb914508549ca4c41b1b0618e7c9a037b668b2743843cf7ab4f68144cc43d52b9e1dad56d8e626fc699c524bb03c00dae9037b668a52c411eeba499da7f4f44524525ad74714854a834a0c99a0390005893336cd14b5bdf9e87900d472ce5d97b3e17056d90f36cd15529883dd76b50eddf96d90f369f44aa521c6d9a2fe7ef4e16d50cecc851c8690785a9be82ab14877c688cc80f365b57ba89f613eaf01023bf16eecaccb8cc075c769214c92dad3a48b86568c065c6603ecd38cb933e2f9746ef22cc30749b668b6f1fce338fa71f88b83aa8c01ab3015ecb8634cacd2c4fb9634922921c347405a20f1a410d18cb8a20bb0d30e3599e5885b5b668b1391fbd3859e01c637e878d6cbff3dae22624125211b8d1baf1a96d49ca27a88ac8a8c557186a628a1d898e918909f618ab84a2c23f25ba7701f08763ecd4f53d25a87c7583f2db345,
0x1036d994e14f2bc1bb11d28d6d9a7211d2b82bc14e2766d9ab72bb14e2726d9a28a478fdf9ea88999a9c4524eb43c7dc822549c71ca2664c7829c9cfd538a73883a80e1d643cdb345f7a7622534bcd6e355826b0f3f4e4db345b3fc7efcf5444e2db34543c2ccf77dca7a871b14c7c6999aae487150744f8eb039c999b668bcff76222e2bcd4693336cd16afdcb329e6c5e31550f37f6f232a5b85e43b55e43cdb34543cabf75b80ed57944a87e7c3521e6a1e1952a42f38e328e0f26c343cdb34577f55abf751255ee7827aae44e104f8e24879b668a3614fcf3e651c9c49a30c0f06d9a2837ef4e7cd271e0438292aba3b9df72089ce0b3953cf5d9c71ca3081f53e1706625743c88adb403037b668a879068c2def4ebb03ac4c899a0b2e527e879b668ac29047bd3bb82e51320e682c879b668aa954ebb532292d8142de54a,
0x2272b562a650611efdc557969a872bed25c1739cc576cd1752dbd3ad31845c513b6cd1547bb2bea74fc50a5241392e6117144e2bc190ec0ed12d3a51fd1fc2000c915f6e2a91456c915b668b16d6b7052fbd0ead4abc8ace39ef95d0f20c9463b03b44b45807f47f03e0a99ff23b6cbe4b99418415e879ad6ff971c0f28cb01c78760768968fe8fe07c1533fe378db3451e0e7fbd3c9d888a52065568ce6e3b03b4a91bb88a9a1f51dd1311fc3e920b40c20415c7a185881b60916e0a5db34562054af7bce10a093535fdc49f2f02f68899ea9040db66ceccf163c2cf91300d8f045649d3310f147bb5089143d8549ca4c48193f0f8a4d0e88e281cb316a1d85ea15c937854a5dc1e14a0ded9a2dcdd6651ee09aaf1bc6d9a2a179e878a88a90c454f79adc31005eaadaabacca09989922592b93b146954873a038fe86495327c29a5d62064d27ec4762322342a4378,
0x10373e1a8f888f01cc3b7f938519ce39138913e1036aab07674439d41b65467e1aae48f993e11e6d9a2fbb1114aaad191ce2643083f8896e49316ecc30e3b8240db668b1703c0fb9234631ee7292782261a50851dde40daa5305a4a306791e2b503e4b9931dd38e53cae585065a381c85e7ce24ebbf6cd141f75e9d6981fdb34529752aad4eb4c4b44bc7dceb04f8531aa94e3c3b04b44bc7f47dc3e0479b668bcfbbfde9d4d1888cf7e4548889036d9a2b7121c79e2cc629cca98815294c8afbbccf30830c25eefdb36bcf8f016649e2e2e081a0510e188152abf2be26e2f0e7c44f60648e50e589f77d3b064b6cd150adbeb7068b64b6d4e3b03b44b40b92e7f47f0199040c92a65791a2eb2a914c0f82693f61b31b814e14f11e2420c96a295111a1520ce57a4811a6c612961bc0395f6d990316146148d0f057f272be3e2206db3451fc1cde337a747670c2be,
0x2cd142ad6d4f079f349c812168a50ee5593e5a6b5f8219986724a6b6cd1413e3b3fdf9e7d4409b668aa3ddb227bd385b2420f41f07ed9a285667f7a70b41e0aed9a28f047fde9e4e32429136409e3e7c5c1f555c5a8f76598d6d310cd02899c3aa5e689b9942f398192db345049030f015f7bc9fc6d7c39f3e22cc2f291ae7ad91f56a4a5ddb1066e5a0404bb04083fcba47f44d8409b668a534405eeba4405a8a092be1e0396394e1f1efe4f9792225c4bcb515bf04bee1ca2a5869423c6a33e62bedab8b50e2ccdfdad45081b6cd1478064bde4f77d5c58aa6245993120654a8428ef329839cd5e0b9218638913e2dc30f50e3e05bd7381455e192db345e7d5c5fbd3b112d472f048f0a636cd143b6de9cc2169b93c130cbcf48190e20539532c4116c4dd7991e4351a6179ce28428c81b6cd179f11f75b623cd,
0x1504901874522696d99cc9c5d99490db3457b2396f7a70b5ddef452939e52de4d0cda480e38a470c75fed5292136cdb8ac3f4b2109d7f6445bc6d0a471f27476db34504d9e16b73c0b0f6cd16364f25d5e9c472f22c8139e02decfb0e339530d12012f9bc3b83e422245e4d992f2db345936710f7a7a88c5436b6cb5082119a2268ea12f0ed2001bc6f5f312f497d526e1b668bc2ebf7a786853262054b05ea0d31df157a292c3db34538c8ee2ce6e8f7a70b35e939e52dcf8a3385201d530610d10b95f9796d9a2c6dada76bfbc6023de9c1b1928e429a2f27b241e4248bca6b6cd160ff7a73e6939021b342d4366ab1993e666b0caf9afb55aeb9e6547d45e45e5a2a9b36d9a2aed37733305a151dd339335338587b668ad62fd7fe90bb0d518d0a025b2b83e8405e5b668aeb54e1684c834ce5716700cd9a9973ba2bed,
0xc55d7228218beca6c288e03d11ba6e46fac08be8448ae9a4904b04706e89d44a44a5a8b3609f19ef2b96a292f12e0ed3a31ff426adb6c27526a1552756d9a2a9417923b7bd3ade4d154a4e15c159188a4e8629027a8c461f02b903d8f0b8c332e590cc5775b1029f29932e7ef308edb668a9a461defd78d63025f2bd880ee2124bab52b96a1b5f09b82b746021ec524505c6ae1ae1861cb7057ab76d9a29c72409a5ef148ebfdab22a549d0f5ea2400e89532a844e4154b6cd1590a9c2cf014a36cd151da37f7fac0f8c0a7484139e02482dcf824d14a0235fd55f352c6208bdae8e71a1b3ad1db4474f48b52cd451fce39202a02f4f7e2cc88d8957077224346660c94362bc6313013350680086db668bf7a947bd39c72409a517148eb514622532620a8b297630e67ea51b668ad666def4e2395f16c40b4c581e78bd7f957bdf528d,
0x760768968fd13b8f535f6292481acb00b097f9122adb668a27f74903b93eae718a4564622572a8c9b5063a8e8c3b44cd0d077d452c08c89b77c54c2c4be6f0ee0f9088871db3458d9dfdec786480a8219a29152ac8c44ae471a8c9b133506e8c7fcadc26c0844844494c4184946645c1409cd188c026277d218228bed198e3b668a9a5ef4ed71b9b845245046016027e2ff224948d60132be6c558cd8eea945638a291ae5084f8dec77db3450caae539121110d925c1afb812bceed9cf99b3c80ed12f12d2001ff42643a381fa1431df6cd148a0863dd19855afb4645b6704156d4588c2b9c6291acaba319d28a888e0a90768969d1a211238ffa1321d5b2463f42864702282186085fa46635ce3ac08c0c4488e1a0aad915cbb91c1571296d9a29df96d661def4e6e0356225648c097ea2ae4e1857c9b3c51290ed12f12e4572001ff442427df84d5b56a55e574,
0x4504521c61ae4902ff35a24b08efb668ae7def4e2ac4fab9c64943741672b22ac4671872a62b2e32f9471bc78d18115855b6cd16362ac8535e9d59188892719504902692843aff6c3c178d94df8cd88d826aa14cb15c4704904b08f4eba232033e43b13f925f14b43631481c2adb668a664a8dee699c955e85e29cd5c58938900de9610ad86cb6cd15af84c3bde9cdc06b1812faee579cb30f57e499bf1a2a22b23012f0ed2e31276cd14a390d16d3de9f3725cba0a70bdef9271202af3ae9148a849db3458a08a483673ef70b4fc6ecc76be19242c29124493716449d12eefc85cb690683b0e943b482510c508eb06bed9a145595918895c8d738e48142134a2d52ebfdb744351992a305e698cbc955e3b43307162bc631320e71fa3ac1420ab6d9a2a15af84c3a9cdc06b1812f95ebba1a1cb30f2da424a3abfc54b2a178a7ef9272af2c23ae48cb486dc56c572a28c6,
0x88686433254675f24630ff6cd144e161f82bae338558d74a65f22100ff6cd1489086b0f0b45c49e21035f48608a11717cb0f156db34588c572a70fe62711c161c3b4e4eab65a261b81570391b11c332e4490d15c5727863caaa318e1283266f8ba34422092b7099440f92ba11410c30430522e0a207fbfb75ab6597b668a9f07214e11d551301d997222bc635064cce8c43ab709a092ba14411410c22e4e62a16587e2889bc1fed9a2d385a4c2510a80a86d99de37fbfd67202ad27490e3c4e77db34515635fde9c2ce39204d2e3ce5b0f17fb7bd4515608882f7c8330cfd51bc6fe4ec497c52d0d8c52070ab6d064c04cce8c445a2735cd7dfbfd64faba7c46fb668bf7c907bc5c5228a2b23112b95464d89989828374635f51ed666cc20600a58355dcaf8b7b63962b89cb00cf4fac551615ca31897876898100055b6cd14efef4e2ad27564,
0x5c50910c0d321bdb3457a88e60b430d54de699d72153623663640ee6d9a2c2d1877b85ab9450212029a6437b668b1b476f7a70fda216ed14d1ccecd50c84cf492077c784cfccc8ff68284c8776e27cc083fd25e7e2e0e38c065666065c84f4d727d5e372f42c854b2b1d932e33010fb668a6bd398106669917a28223039afb668b0581661cd2d140d250046ad2306bed9a2c6e4e24d29ceec6ccecc84c60cf492077ccfccc8d041f9c49f1b97a4802a43fd2d60fdacb003fd30e8a08020fc9f578de4a0e271d5fe2d6656e165c8b86608c00ff6cceef501f93eaf1b9644802a4c0233a62eb6e80513c9ce22cbe0eaa76877d450ffeff59bdec8e404e1138849044c52c8be6dace373ab2e2e2910d9450147703fdb345900f7a71aaa4cd8e32d68b8a40fe4f1735e0536272e0ff6cd143fa786ad542f3b48c098f05cf111a6c1d55a83
]

private def stream4_1 : List Nat := [
0x1140a244986f4c710d08a36c785ba1cb0b5943a199d7fb8a48c461e7c80bc8915586c94486cb6cd166c13e30dfddd88d88d812fa6ae28a14f48ca449a8a55d0dcd91278c520c388e1ea24022b9532349ec9494f86f514130291486a46b127489224db34557288c218f7a786ec7861a0baa2c8b30b5952ebfdcc4e3b82434a15c9828a8adb1f537f3d42f10390c6c624c4e29e41f209f086b6cd17af1ab0c4857bd39ca28728448044615ebbc1519ebfca158a9081dd53fefaa42af545d78b45a48c62b90c6ab619768c8436ccab90b0dbd44802a92a64688e13d8cda2922ba9e6c4578c680ea0c9985890021bdb34298740a45248d45c27e16b1ca28719c359a622b15e318761d28768969000fe058a1bdb3458deeed9f70fe4f236a3919f16ec88cf12689206f6f076e424422900c187fb668b0d85bd42186aa6f34ee2319d72153623663641bf6cd161bf70b,
0x2842ee57c153872881d419f13de345678459e5c84fd0610505895b4bebef46ca052fbb175b965f7b17061cfc97dea297816f68f3f35824cdd8f2a8745e0d96c5c44d1276cd146c893eef7d235180728a1ca10bb95f05467aff28510c7bf4faa6fc8117fa262a44daa7b668aa25ef4eff55e3ba75c97454446f183c9b3c60ec45a0ed1fc2090b12a7cc8f93f63f42c22a7a6344204b90c6d9a2d8f0d3c331663962872a5d7fb989c70fc1ac18d7066c1ced1429bf9997fc9b72c0d1324070e71332090b12a650dccbf63f42c20d96d9a2866f7d235ef4f180a1ca10116b82a30e5fe33e051131346186b0ff9b3ea5a85242bc630ec0ed2090fa2e52eb46649db34586fde9f7701b3f562315c1549996222bc63124c3baf1a9894602845c657ab7426a2ad4e1d0ded8f0c3316616b1334075062c480049d218138d939f437d78d4c4a30143a5f5089005dcaf228,
0x535ac1e82ba98130683fafebed9a289f77ee59cb6d188ff936260db345dff3f4fb1b32578c61d626626480e4123f86e84e42f815c2aa63c2ff5e031153e5325aa009437afb668b17429a61c927d37f53aaf2ad1433be50847c3e99fa3f29911b15211c1b514e36e36d3073047afebed9b0c49c9823914a1909f9a030db442a6d14a9ed9a286e4c1ef2791b4cf8c88cf03b88490b4ebc5eca936ec1e357289c6527fc143281aa35c1516619e4c1a8afcd0dacb185f627dd8fc75e358c039450e5085dcaf8b46b24e814cdcb2942bdf2527e408bfd130a2a6c9836cd1544bde9dfeabd26cebf8d15094b48a0c6893b47e205091ac5d6e583f1b1701998746004491b6cd147e3dc902c785ba1cb143a19bf7318c435831a9b659365b67f8fc6d9a2c5c48d2587b9ca28719c45a50e8ade38c63d82b9206d9a286ea9fbd3c06237df5e358c039450e3ba7e4,
0x24f236a3919f19119e1240771bc109216a7f65476e9b89c652809f03281f32cf8d8c0d51af3f05459867cffb668bbf93e07c9c7b9d92843bebcb5f0e7cb322c338b82bcc6a2833732e4f1749054245613eedfe72c5a0dbd7e5332f6cd15133de6ccb13eece595222d1ff26c65ed9a28fe65c1553a912a13fe4d876098a4b9059f49358ae3d0b48e049f997b668a0f4eccec6578321da1d82624123f825a15c2f83964e4afcaa98f3d4a20cb1c688972197b668a65fbe3e4ab54f0188ae42e72d327e38db668b1b8ba155208f8dd08d8a911e0a71b706b0718cb4a632f6cd17dd889579ffef9721eba8aa9d5e7e4d0e3c4e849824f236a3919f19119e1240770d5a16a6d53db3457e6508f71ac8d2a6c5d67283cd3131a5a93049e2e920b606c427ddbfcb38e60f21794c9836cd14d5bde9e6c980e3bd77ba5965b03e62787fc064d8d30758c590582f,
0x3f04653d41511524c7f125c7cd3c1399b72331961ac6d61f26bf6cd14ac89113c06837d75761a3182b8463194622d2f6335aebb1e12ea54f6cd150a3cd4ea9d8f0b3b28739645616616942c4114c7f6710c25c121a07bdb32e48c44dfc5727878ee53cc631fc1fa1331f7cc8b134a3e8fd83843403dc4944989d053853c3346ec8f89e4555318cb36e36d0f91064e6a145c50ea29c21c31510d023f0d06a700a80f96d9a2eeec30ad017c2f1251262bf1591222780e16bdf48d2871ca1db2a6630c34578c61d88b425abd9fa1fc733bc9572ee57c5d2b6404ac153db3452362a22a457c4e629cde76cd15ae0aa9ccf54e03175ab4395ecc86648c61855c572a425ca8a0c9238c207687609112b60c5f61c2a951c953db345de46b02d2712812892b4af4b29871535dcaf21854f6cd0a480199235eceb16c8af18c3b43b04bc8247fc3e919aeb2a7b668aa9c6fde9ccb,
0x7f1cc8b1695e2e3186687622d096897a280fe0fd0f3162e65a5de5350ab9fb1772bd6094409209da03ebed9a2b96287de9f3fa1c4c114561ab48d2a66d5339438e7bc1e616a98f04c6bd77ba5b03e6278bdc04b39f30d31e3957943b668ac30598a1def4f318b854ff63cc6346b0b59b07667632bc634625ed8896db9622a1db3458da17de9f3e5a4a1b183891a7be7c84fe61a3b61ec08fc56c0f52f6577cc8c69b52a1f04be4c616842ec462b946315fe3b668ae590450b1ef4f89d0c8d1ca1c71ab2a7319b1e694421abd9f52d844615e31a03875943b668b1b618a757288c50c502a723448cf7cd04a1c76c728cfd9b8cd15ecf4d7b327bc0e85db3452ba1631876a2d076096904af67f0c44a907df322c4d2944045f91b74d46bdfb1249250ac8a887b3726bf5149289326c7f8beee5fc07777b888d03c796d7c5067c333f840893273662237257657e,
0x41506659917067c602f2ef95e8946353714085542bdb0f1cb45a3e43c80f82176cd147f0782aa7667632bc630ec1310ed1fc20912d0ae46117c1cb27268ef6554c7aa4311444a214d87190bb668a858da87de9ec646a2e0ed8e53d76bd861939688fa0f52071eea037b7f95d6b0d34fd8797313092f18516876a6bf6cd17c74ed7e7e070c61f22319dc1e40223995c62b63071625187fa060f64271a935fa4111406b02c5b668ac35ef4e170547d4b497b7fc5a3f21dd3e422b1a64e4c3c97c3e1ebed9a2fafef4ed705467b5ef9118cee0f203d8398f80c52061a13fcae7d4d7ed9a28ec06f1684b5ef4f7b3f43f83ea3c2694fbe653501e3b0589ea228a281af6bf6cd14eb144bde9e0505894e98707d175972a33162d88c054406c8af162db34567461a318a742847d7d8c1c589dc1e40669f394608f8940db15f0a93d7d20881435819ad25e25a1d84c83f4,
0x67e2f9ab29716e6247bd15cab8b6302ccf5dad5ca2ca4c2d7e0b621864140cb68ae0cb0ae6d9a2bdf1785a117c76cd14373ee6d5cbc6ec0ffbd8cb35e7e0a8b30cf89ab8a181cb3ae0cb6d986ec34f846a93589a19ee286032db0b4f509347ded9a286fc199ed730c0cfd3ef2ac2d2124df8d951949940d51af3f054598678ae6d9a2c6e3fef4e85ab8b6308a42063122cc72cf5e62d6d7aa130c1ea5ef7f8c439c61a7c82782bbe64634dace13e25f2630b435fa28c39cd79321fc13135fb8ab3ebed9a2fc69d993de07146db3450dc99203a831ce3f48c4f7a7694f3e65352f6785360ea88a24b31d8f512f549ce6f3c12ae50b5fb668adc5221bb3a48ce3bde9f827851bca197b5e55c61846c544549c91a04e64f018c658d38aef5db687230f60c45e14697eb4afa1137afbfb75b7f31040543b668ad7bee7b93ed7c39f,
0x2bc630e71324621fa1fc14173271c55ca9de4f3de09867260a0c20d397b4c2b93fe5fb668a320fff7a7888c53111f52da22636e0e724b30578c61ce2643f43f8694a0b993ce5f2fdb345146f7a71cea0c992310fd0fe2f6d2f32799313111f526a3d436e0f2f190d45fdbad421f8c84df8de91eb1ea143b668a3154ef48b4c0f017063dc7fc140c86d9a2bd42d7dd5a988a0a1fe315a738710a90ff6cc37e0a85a63c77b8c461e7c827c7624be50ed9a2cfeebf77c814677079027819018a27c40c56c7fbd43112876cd1473a832648c4f73f83f4bdf32d2b1126a3d403a867fdb3450fe374f0113fa8d241af8dc67c93c678f88cb1f3406734308e634ee2ccc854ce4ce0cd43dd5c524143861861d8705afdb3453ee730b9b4301ecee8ec1df1ef6cd14d31ea3dc2d09273db3456e2b5f8219fa7de9c2cc325542465434c6528e6650,
0x75d888c38c41dba0a202ffa89f12176cd16e216860578ce76479e997130799031ca2a54233e2b8c310d8ae6d9a2cc7aff7a73ceae2e291860b31cb21b6b866f4d5271dc11ccc30c3a0a1ff116982e03ea3b45982bc631331322091442eb2e50f71e7aeb620b2e0217a853c372473d457a818a5129b3edfef90f54fe5e9e933506fe87debdf27e58f08ae396627424c079edf6c302b9a8b2f8db3e47249e31c7c59e057256ae2e2918f8b310ad66cca1ca28d3183bda261cb3ae2176cd14570fb0ce9c2cf9a6ee30143044a34c15cdb345b5f8219fa7dcc32293930511ccf5139b11406237b3e242ed9a2c4c7bd3a16ae2c81a290c49cb0b3262d72f3d43e63e889061880def7f8c461a7c82bc632866c7a0733647a276a1de97ed9a285a6125e0c17a62d07eca1d4550cbc3f3ce6fc6f48f58f512fdb34518a7a4a7075a066763,
0x16e113382470910900c790fb668adc5567694ec9a5f04eb8634467fcdc4b733aa9feccc889073d21f3e71e87124c043ed9a2b0c7b8fc0d7af3183b239450e5dcaf8b424e44c8a084cdaa449b3fc87df4c9a30c43685d458da48217776c90ecf8c712791b939b3c7c56e8612fc9a60cde6fdb3454768dd39c6ae2d8c1cb218195a4e0eecb877ccc8cc118131fbc3f3b4e090fa7121c9f578dc7372c18265638ed9a2adfde9c2d970ef8f09991fecc075c769214c9182d4f497d5239ed9a29c637ef4e39b787ada56885bb4735433b1e133d1df3fd9f9991a0a1321c87d2d64f46b6976cd16373127fde9e30022716885bb4735433b1e133d1df3fd9f9991a0a1321ce3b668b1b934a73bb3b33d1df33f3321c5a08e3a8b1b4fc5bb3b33d066cfcd0439ed9a2c6e023dd0a2b8cf8c71279f18dc956783cc7718f833424ab8a4,
0x124cf68854d88d98d9131db3458e61dcf8fbd385a1242d1e6860ebcd9a6618855c9cfc5f6135042ed9a2c1524853fc54c0df3180cc76cd1673a70b43034d0a8aec2a410b5aaaab1da0e72e02df4666fdb3458da8e0aa9d8514c22ff15ddada76f106dc699394cbc70b50d9aac9f39cb8b9e5a5aa6cc851c15df6cd1663ef4e17019cd0c0d342a612bc2d1ec5ecf214d19e126a29177db34564ea70bf19e042d33c3d424d4732181b3726e3c130c98eaef2f3789f773197e8ae2481bf5472f49097ecede20d8c92efa8a5b5676be26235286bf4a69af37b2128d9104fbb8da98a3b2de4d24e0eed7ed9c0444c1973193c9c5d862af3f268a71a1c49304c750a43cc6300e5081822a95086bcf96630c45a0fc15ebb914450425428b2894bdf98e90f571714862440cc30e58598d71890ccf91e9aa4732ae30ee648cb55398,
0x2b835c24b10b01873df8b75c4755e5525df648134a2dcc154888977db345b1e154d9da9e4514ca4816e77ab98ed9a2c047bd3cbd9f17798b5b4ede20db3d0ae49e4e2f02d579f36035a35061aa7e6d88216976a5fb668a2b9ef4e17bb21f85f8a0f0ae6d9a290fef4e16d79f1ccb3239a2dd73d32f641e4686561bc21f7d386c850b89847a7b5f8be5a039ed9a2c2d7b85bbf212425d7788f4f6cd15423de9c2c8741c41e5da21f6cd14870b148e7fa70d90a0bb5833bc8e642a6c46c86cc21f6cd17dc2d8890910e1d7f4ead330292644dcfb469fa7b668af84efce7f78e65b0a5f06731e9ed9a2b7137742d05c2142838547321536236636410fb668b0554e16a60c287cdf1f1a8442d3cb436465768ef24f90a9b11b31b205736cd1637279ef4ed49316a269c13eeda827367842c9e2f02d579f7f83609b8a085a850,
0x33e49e4e7f7b3b33d1df6cd156f316780b93493a150c3e24ffbe1c2e2e1875c854768764d88d994b6c818fefd38c8a4139607dfb668bef4e6bc6b914071db34538c6fde9c9e4bab97946fe372c3bb2b33b35432e33d33033f3323411e27debbc9cd78efa7687651814b54f04bf3c7b668acc016cc878936bb836e18117a844cfbf56f270773bed9a29c637ef4f27938bcc4f11aa17736235ecf9c76cd156fef4f2686b86bd14131db34538c6fde9c4f31fbcf19aa19ea6d7721d9f8d79a0bc60d9b03d43d9358e66113dc282231c74c18c39db81bdabcf9ab1c78921f515bf9b04c524501a92efab79389343bab82eff7fae301213efd435525df6c7855367672c9149205bfeead528ef31db34598c6e9d851773be3c066438c5b9632b32e3304854602a78272471db3455bc457bd3c9c0a349a2b91dd77532,
0xf88a4026731cf34d888ca1cfc9db345620a70be49ae49cf2bf7fbdabcfbbf42d3d92ed2847276cd15d719d1528573de9c2e5f62dc1c3fb62c90e0bd8b995079109090e63e2efc099a6a14651c9fdeaab1fc7fb668b0554e16a60c287cca65272048fddda1682f86c34d5590a8aea4039cb7cb844f9e9e876bb4a2817ed9a2fa7ccfde1739c9e05ececd50d58cf4d6515b5a3412a67dfb6617c9ce3579f38e51b12efd0b505c1195604a0b0e41b31b13a2fb0d9017ed9a2a17e3ee17c2a99e6a1086114d830bdb10ee8cb8ebb83aaa85221725df82fdb34580eee0a8e3a7532946e677ef7d0fbf6cd15470545b94ec28a6128ca65f7c0673f4f99f4f6cd164e724a510b52e3e842aabbd82f0a0efc85dcced9a2b5316d7c69c2d9010c20a8d32dc42a946612b9971ec2905ecf25c5e9ec7c5a8ae0858e3f7ecbf775fdb277,
0x5afb668b9bd3d5e7e158d4a481a21a41a3b37db34538fbd385c9d0c3e37134ccb90a99999c99c33797a8460e2b88e0ab99d9ba16e7973e3602be6fad639cbf6cd144fef4e6f3ea530a8f0b3621737db3457d0bafb85b3b3541a44522ee788cc900509f276cd16023de9c2fef6b678c7e31f4d47bbfdf2507163a5f579f8565579f278f25e5eca141422148ee3074b6cc28b621cc2851b01a83645cf37a3d3f36f6059c8adaea992385284104d87f5fbdb345f70b622424f3b9e9f75e2f5e6438ca307ad9cc2f3b668ab702b9f10b34dd6a10770855836c46cc5ae6c87c282685a5576cd1605a053de9c2e4efb50e02b8855c26c0998573d897ed9a2cbc2e05a4e795c9e4ed5e7e15b9f2f7b25da50897ed9a2bae7bd385b1120f21239e9f75e2f04cca0e60d397ed9a2bae0ae3afde9c2ec7842f90e41e85a42465,
0x1149b09a3dc2d74130075ad7db345618808f7a7a59af1da452604c6af7b668b0554ea607a85b88ed986f273b89cf18f60b7116bcf9664a6459df6cd14e3f7a736044c5230f76e6a124d05d19d55ba01d99a552be88ed9a2c4741516e2843cb53b4429837316f633d8073be84873bec3c4571e4af0920b88962a26fd058d50634d0877db345ddc060aa9d0f530e1593a4f9bed9a2c8ea382aa70b2dc5306142d9ea44649da23e3733d8bda2d1e455f5fec46030585bc6355773db3458ffbd38b515c10b1af30c4526fe4fa587276cd14ef4e17fbddd7f6cf267393c6a46a2afc5fa51ae74f2cafded9a2c491dd883de9c2f372792eae6b927f8a181e6bc9a6d382742a6a038c6e82ceb5d6fffafe40063c1d7fb668a6fa76641e008f798c218179db345b5fde9da704ed40718b736073e2bdafb668a6fa7530,
0x14918420409a89b174b93a8a5544747006d0704330bced9a29593b25386d055847490d2aeabb2bd186faed992944b6faaa434d40837031631747e36f6ba1d5afae7a38e83ebb4fb4a7dfb668b029ef4e6bd7bdb34591d769bb8f618629c2cb75696478c6c06a1dbb9cb3a0996d108992ebb5a445ac9aa8d1a1515e8ac8df0e0090a23a380c2c3d447576a092bea11196b1ce380ca0b6d719be6fb668b2386f273c6a73d82de6e87aaa1b040a53f5720477d5da824afb0d465af8473328308656b88de66fb668b05511a76e693a9857f5716d10bcf439f5fed9a286e5a5ef4fcf4ac3c2aff6ce543930b4f515fe6e77e15eca4e2788f2750f3bc444f7b6be11cd96a498efb668be950838fdc2da9af789ab93431a9267b408cf72ab333623343fced0e41b20f6a96d99f7a1f2103173eb6bb1628b3e63700ec43a3b81077bdb3,
0x725b3bbaff2a15f93c9757bab9609d95a22c28778be378d2424fded9a2c8e718dd16bd3859af1a449d941aa0f619496f752db2a2124e66c120039a165d76cd1647afe9c2ed713c45a216ed14784cecd50788d1c688ff076646903ecaff6cd15ec82e16aebc79e349ed7db34591ebfa70b13c45a216e7768a6763c26a83be65668e3447f83b481d257fb11d11db3455b8c15385b2e32f1df3313321df6cd16bff70b6be1cf8e79bc2d5d7c6d5078c78868c691276648a46603ec65c6c46566ca26e6ce6d0aff5ea254a49a1818c337db34550838fdc2ebf85abaefe353c644093d7fb668b1fd7ef51ef4ec611490c06bc46127aff6cd14b5a481ed3dc2cf21ff5fed5bda3d449049336236347fb668b23c045385f25ada771fbc6169ecabfdda8cef9ba1ff7ded551ddaae4d1cc39f113c8b5cd68d40d81cf474688265e55da55,
0x879dc3aef667c6b52694780c28f3e9684cbc8a90bd18121e8ec6f92e91892a8502ebb668ad7d385b207ee262391b5433b35633d5d6ce79478127938beee5581638afffbdb345398dd5e7cd68d4195a6d960f1255db34588fb9a41c65d7775fe282556fddfa07aae4e71baed9a29a7059a21e24aa0fc7cabb668b1fa70bbac0f1e049d4702d579f91a8b83443187dc9b6965ae394692a1da38c89a21ddae3baed9a2c8edfdd69c2e280d38d1255dd9e16a775d451fede790789a983a8ceaae343dfef50579761d71da4bc177c69576cd15aca2b0b6b468254c88eb5b445ae1af2eb75d8fbd942d5afb668bbb2ffde9c2cf0920b9e5a85814788ed9a2c8e1679078dcf90434628f249b9b42bf6ca6c476c2f051c255d75b31b3abfdb345a3f9e0515529c2eacd69df1af952d80654d85c9db345fdfbd385b7f67,
0x8e158e30b9de87131f0abd949e2173df1782e62ccbad81dd3fe77b668a724a715080bc4c7457e97d6d0a8a2ce46c0ce114063465cccccd524475c85d81409dd4ef6cd14946216996a86763c86ace7b5735871f1d1756b44ced9a29288cb5bd217cf1e08f26ae4cb553d90566f42e4ced9a292a8405d7e974beb6a14b6c8550204d85126a5d24ced9a2c8edf9dfcbfa4f602cf5a76d6c796a86763c86b86ace79ad3573581478f8e86b4bad59af1a5264f3af7d719913bb5d76cd14e494471a01775bdc7dec90790b9aba2f6aa379af3a130c1e6970dcc3479db345ab856f7e7ad832f4b31437ed9a2a847bd7e9743daf8f6bdc0849a73d8889b17417587eaf7ab30b2d4bafed9a2fb85ae82620fd6abb668b47a7e9ccf9afdb34525b16e00b62cbac7deca4398b90b91029775db34539255080b8e862e8fca5f5b,
0x54c7e1e76cd179773613c047b85b4e6ed474f64069e64411f3d4223a19220f41e6fcef3d68d041a3c8c42299a7ed9a2c7decbde9c2d92107b9fb668aa44a11ef5fa5ce890fe7d1d50933b668b57e98563cc3d8f7a70b6a6e7b3a3fb1e47edec932a1077c7847432446b325045931753f51a84aa4b414014446a3ced9a29e7977400bab9dcdbbf1a819d51d869f008cb9d59d9ab1f79ab9ac1ffb8f8e87be6b47cc3221fea7e88d5385646c3aa8447deca4f0c9a2f3aed9a29d63a3dc2e4f02b5e0622ff9160ce4275db3458507a80b42a0af6cd15b89de1fe5c5011ee16751b062293c7a885042a3aed9a28c6f616236ac6ae6b08e87dc6b43265ae84265f6cd17d30adef4e163c1cf6227b25085da42a41c850bded9a2f2e7b016999d9eb35433b35633235735871f1d0f7d09b5a19118a44eeaeecd2cd106a4d1cd253bdb34525,
0x6446206406bcd82ebad50d5899db345e5e383dc2e9ed95ff774cb7f37753ced8ec36885bb3244da29aa19d8f09ab2389fed5c7d909c7a53f5a704f7527c713745d76cd1413756740b6a867669e6ac7406ae6b0abe3dad0cd0d41f70d4984eb473183269edea1162eba3554a191d751eb798c7532046d3225d76cd17973d6f70b3bd99133756a86763c86ac3c08e26ae899e650996a199fe7d8eec99d47ade632697527d5e3898372a48dc0a9e7ec586c8753cc345d758ba430eaedc154dcc90eba753b297f0275db3456eea59da7b859450ba4407887a87b9341040a20ebb668ace8c812411d5e9f78b65a6a690e6e05daa7f9b1635731735547e4863b760e96648884c38157d8cfeebad38274cba032034f4943222dc471d51b499db345e5eac9617240d50cecd58d3cd5cd6117079e3e136b432231889bbb34b5d4d49a21a49a3933a35,
0x1e71e13531c6cc8d10fffdb45489814267d90580dd3fcfd4504ba05598119d3bf1a851e2ec260d03d024f5031db34511ade483de9e6326879d17148c802764473e8da9391486856454aca2c804447a8a0973669cdd89eea316a86ac69e6ae7409dd5c0f1a845eebb668a0911cece3f7e7b3e35732033c3553a02ef89360618bb0f4380c463b1d1130a113bdb34593c0bb885685460c69831d458db5b0c6ead3c794d70e9175d11dd47819039f75d740abbadd760f644e7f3f51412674efc6a14761bddd75163775ddd7f7ca3d613ed64d9934671b5435632b35732e3c93304854602a782b31a3db34592098adce3f7a7ab8b8a49dc3349c2a5591649661ea1d7e0b2414e40cc1cb9d6e19a3324d1ed9a2c8749e33e3777bb3c2b20ee4ef5cd9a7376273d87ca938bb5b0c6ead70d3ce9175db34511b0d7bd3d7dd3a97,
0x28db27a99fdb345e5e379ff72792eaf010c217aeeebfb20306e63b84fb58ec49066417d6e679e770cda9267f09baaa7d72702390a3700545204ccc0c90d3cfed9a2e8e4f3dc2c4685cebf0417456ebbd190011ed9a2c6e3237bd385bce1e15445fdb3455bd39e74da9267e67aa61a0cfdb3458db3e49e7bb3c68d45267e0c8021719fb668badd2eddd4e1631a0e2185c747b668bcbe8e37eed7c39f8d8610742ddd7f64033d9094a2393636463c289b3249bce3fea2e7d9fdb3455ba3d7fbde9ccf9b3ce51e6448b8a48da74c93811e401590cfdb3455243d6f7a7848bf3533e4c4727023829b83ec1a61982b22291a68932433f6cd1639a4f3dc2dea0d310bb820ba2a23d458de8e6eebbbafe236a84cb3b35735833d35a33f34173d901d0063571d9b566484f47b668ace8a50c85e9f7a70b80c4f63,
0xa7291af5eb48c35716bf3d5ee4c00c93d6ebcbec386f11f173be73008b776b8fcfb668beb4788fdd0f45684baef11e7db345cfd821723f3c820c49f576d96161f9ec309edfb93fad1e78cc3c7505f9a6770c1db34527f7f03e53bdce891595311e5787769f3f6cd144ffbf7a70b618939e317e5d8e04ec89edeb6dd1e8dc8a87457161e4ca25e25aba9f70f80c749fdfc0f7543a2c3a3ce28e2209ae309027db345d4d0fee8ac8fdb345ab25dc7ef4f47a7fce679613a55d47c0820fb9363bff3ed9a2a021f87ba67df8b426d5d75dc13378033f64e24d18616378b0641183b0945bc58d47cff6cd164e29f269ef4e16c31fb3483de93b0d31f35a7b7ae5f036366302c26da6512d3a50ed1f81f72002b6c1db3451aaa5533dc6338e75cd344238a9eff7b668b0554ea614fdb345fdd3e3c8d3ecf9f,
0x12ec1db3451af5f137bcf7a73227e4a1d152e2ee8a2c4ac4a8b19fbdb3457e28b0b656c3adcd51a79a38f11971a419901d982472ae4f25c6e719e3dad5f5be0bb1f887d87d1051d42afafc4f8890489ab7dc7e67bc43d528f8bd9ce16a0ba0b2af6cd159d3de9c2f3ee9a4f2cf01e09aa132cec784dfd9d9ea1f8b6b7363bd7f3be6bdb34591cd222216d723abc826eebf9a31e344614638aadaf6cd173fa73d493b9f55cbf27bb255f64d24e1ad7f58e38a3d2382e338f0ed7b668b9fb0c53c9d6378c8255ff64f6b78e5088d4f5b0f2c93ded7ac20a4d1a89944b557db34591dbf8e5b34888b07775fee64720878c68d27ab2792eaedb2d02c2c3f3cb10a63e07528389425c4021ee872410cae2f6cd168e270bab8bc39497275ed88660d94da15fd5edc747a7ddd8b08cf87c74abad1f6cd156388e938934,
0x6525bbe212e2dfe8d80bba6ae00bb79461cabc4c61dd727716f7d439ef383d7aa5151fb89fb668a1befee68edcf412294f9fbd403e8782ed01921c1b6f9496212f7f64718637f92c914cfdd6f51a1294ebdf48e68a41fa8a31711d48791d7b668a67ac62c012a1592c3687514ae8959618cfdb358058c766e75b89d7e98247c47d651c5168288094a75ea14fa4f98fdc5202d88207f83c8ebd77e3275d9febee2872056a63587db385aab65482c68c6904487a07ae61844a93d5f5f8b43ca4bdb3458bf7a73623607fa9ab803e030e7be4b8fa1ecaf50acd17b39d5a883463d034812f62822e2f6cd17dc2cd8a281f8aaecad87609aa2dcf11a79971a399901da424719833f2792e3738cf1ed49fb668adc5240fc416788cac3e8cc8cb8ea0cc08208143edeca076d5ed38f7c6299da02f9fea413dc3f13e2626adf71f99ef05a953fb31859a39a,
0x6d9a2c8f63c34e4f6506a8
]

private def stream4 : List Nat :=
  (List.flatten [stream4_0, stream4_1]).map (decodeChunk 11 256)

private def exportData4 : List Nat := [
0x10283038,
0xd41454060c44a,
0xca6604d090a0884480,
0x160310080a02e9,
0xdcd851040902ec,
0x70a1101c73c258,
0x970021216161630dd,
0x7f00aa14c808686dcb87313f,
0xd4044d04871c256,
0x1305409208836d80e4,
0xa468a08450590ce36d80e5,
0x1e145e04b4233,
0x9049c804219d,
0xb825c8333e1b235,
0xd22507850460a9,
0x2482890a50481184239,
0x96891a404240850860a11324c,
0x2123c6c104090253,
0x48d19a0e14121025a,
0xa285481453257,
0x1ae02a0c613129c04030282f4,
0x343a042146431332c,
0xcd008210a0a0a133342,
0x5045068150a34c,
0x3340438a2504f0a04392,
0x72ec07411320cb87329d,
0xa0d010c3c349,
0xdc0208901044834b,
0x43468940a12083c2,
0x16891a8f0240a120843b,
0x1e36050d0502468,
0x550d47812050408215,
0xc52a142511047f,
0x29080428a0c3c4a2,
0x7380d1a061a29503871c3f7,
0xcb40a145090326,
0xd14a6909044494225389250c64a4,
0x2429a8f050842822512313282,
0xd21a09025242084a8,
0x1a294d20208c25459108a8922719b398,
0x2406808c2c3379,
0x6909049021358283ce,
0xa3a0421450e0a30be,
0x14340a07054251464327f,
0x143c0204482e82a1142ed,
0x13068a519c58728821d0db2f2,
0x481100c2c33ba,
0x30e0502281a0405,
0x4701088cd0a893409040f,
0x24096890c7602aa,
0x6c0f02c833e0b9041f,
0x90a144850a19038180dc,
0x28941908410280430d7,
0x616104090280,
0x1a294d0106222420c52c043336,
0x10344a0d14a871c0d1,
0x145a0a10431464329f,
0x2428b8f00e0422,
0x1a2945301a0423,
0x4c0080c63070467,
0x9025a19011020a8144,
0x1120e82410c8730a5,
0x3850428d0c651250a16430d4,
0x6c0c30d610409017c,
0x31c2410c873188,
0x19a294d1218c444a98c5240430c1,
0x5d81a08f00a3,
0xe07090a0901a5,
0x90208020c704422810c9822f,
0x71d814111090137,
0x1a1320614319a,
0x490a690d045021148270c117,
0x25003029128148a156,
0xc70958a38a04314f,
0x30b050d05020c2,
0x174221b89514043248146,
0xa141486384a898ca50994530b9,
0x150521418a6413828157,
0x590490b0b21498219,
0x78485189616830a104319b,
0x4040107022a81ed,
0x590a6c1641240c198,
0x14a090908a136,
0x142813c0c31c5,
0x28061ca140901d2,
0x449049873240,
0x3400402808a1c1c264,
0x98110450506e534108cd81f8,
0x920250384449184490a1131f5,
0xbd02c81c3c21b,
0x2c0c832602220cd8266,
0x17a04509110e148,
0x72f05143140888270,
0x172f051418e0888265,
0x1240382824a05042271,
0xe04a11a1c7812842275,
0xd80b038101070614250428c,
0xb20ce82a1409018e,
0x66a5428a1a0908a21d,
0x1d0638d1c4844128a226,
0x61130d0910245,
0x1f00e060c0426060f0119,
0x241e3c24150070,
0x4d1500831112a631228a113021,
0x5428a83713011d,
0xe8386485c4844146a109,
0xa8280c0a8c4cc87314b,
0x241c2410c873102,
0x2c08833602320c98100,
0x18300a0078,
0x72f05143150101,
0x1120e82410c8731b2,
0x19041c5142434221b7,
0x1b81c7145010e0c31bb,
0x7818240968904830821150221,
0x276050e150195,
0x1e0f8141150247,
0x905070972844e08a413268,
0x38002064050293,
0x2c848a0c1642468a2b6,
0x10a1203c01024198e08e151c3c3274,
0xe760d09102b8,
0x30b050280c30d9,
0xb81c1878b14b873110,
0x570268c200a7,
0x2e823a018e0a0,
0x7c14341468420c78317060aa,
0x9700b468868218211250105422a0ac,
0x15a01c221142d161130ba,
0x5d04a14a09021c107,
0x12096111a02142a0d2,
0x5c3424a4031e30a8,
0x2101098330af,
0x50f0a28ea071b00cf,
0x67e04909408204b12040cc,
0xcfc092128042824c040b0,
0x2408418a40841110900a2,
0x53e01300ab,
0x8540c180a00cd,
0xd1b010410a0900d0,
0xb0254305022c2c24c460850e6db06f,
0x5471a1109009d,
0x32060302a518488730c4,
0x2860906824a090a09009c,
0x260e58083c0700808730b8,
0x12a010c628a11d00b2,
0x248a2821414530bf,
0x21c0040c24b1089300c0,
0x9a120c5820bc,
0x102420a12a1a8a30b1,
0x2a120413448114a0b6,
0x51c812c450a602304e,
0x12418488450105142099,
0x147a010a020a14044,
0xc380890424268075,
0x2684831e302a,
0x6911062a2c9c48102301b,
0x142200c3c050,
0x228061e0845a0420405c,
0x8606e0e0c15128206c,
0x2c145c514a1304301a,
0xf0d0a2e28a485a3023,
0x43808824b10893002d,
0x36c022824320a4109ac10823010,
0x40300c60020,
0xd150785104090058,
0xf85380a120b414a036,
0x18a0436088687023064,
0x1409032c1402c,
0x1d04414a4122a1c58072,
0x90a78481111e0430a3079,
0x1a020f03144410a09006e,
0x534290f00e000a,
0x685218500e003b,
0x11cc0050011,
0x40503849689142803d,
0x48502c33a0228a015,
0x4401c02808220ca842514438b01f,
0x3090b1425110027,
0x3e00f0051cc283008,
0x2011452a023009,
0x91a389016002b,
0x148a140e0c4a042213c20802f,
0x110450906c9428225e145300b,
0xbe01cc283001,
0x1a1500825128a250a04004,
0x1120d0c6732248a222252400d,
0x2914440c22492e226a250a3012,
0x22250470a2c006,
0xdc04e0148284c0411110849884228007,
0xc042c2685124a0400f,
0x186302049d0014,
0x1140f82514812828016,
0x4300f02887030268017,
0x1811111219970444428018,
0x188822920c0418c224908444924910c3300e,
0x19221828730419b10892dc59249109ac019,
0x387126018a4519010892db2e833000
]
private def exports4 : List (Nat × (Nat × Nat)) :=
  exportData4.map fun word =>
    (word &&& 2047,
      decodeExport 30 (word >>> 11) 0 (0, 0))

private def stream5_0 : List Nat := [
0x1438265c4361aefc753e738e47661e381bca4b1ca0d80d86ffe9e112382772749e3fc55ebdc3fc9ab8b2163e66564fce3a9ed4d061e3d29ffd8ae62183e3b4836f3392ae49d978501899e1bc6b277d6f8f4abc3a531ec75ecac699c71f60ff49f5860f5917a0f1d43ec8f4d29ff83e3986c7cd576490829a18bbec2532e66d4b2a1f3ec34c810b018987397334a7ff4ecb58f1c1180f2cb0861c706a4f1fe32d32d6d8c7032a472471470694ffe9d4a18f72ec752a30e6ab08bb4aa8e066592d4c8711c1a53ff8f28e837c5d66a3d1900f99829979c08ec1ba9858e0d29ffd3a8735f2f37c7b24f1fe32d3ba425318be14a8a314513dade520a2ca30f2d0fded46a192af0d4e0d014ea2ea4ee4f2864d98e1c85f80934436432694ffdd41579cc1b181f1e63cfcc3afde59ad0f31bd1feabc835b43221535d2110d702cc9744703a432f32d0d030b375507f148865a,
0x14133e11646441a3fd21115032e29e1c73ec43822f3323094645988d087607637ff4e478ccd5c5af43111f046b3bd35d1df2b721c61cefb4a7ff4f33826ebd5fc77603d76a61b1ea70594f5dbfacd1c345df60810819898d105a2445d1a566262c446fd4efb6af83c8c03beabf6f5622228ab6fe67cbcde01fe9f60efb5ba0b68bb2e2731a53ffa765423c24c6671cc37505e8d1bd746b21c20a3bd45df6081191189aafdf1c523b955ea813b3946ae83082883cbd488bc7a53ff20c5427f67cc074e063d379370e534a7ff47a783b1f7ae94ffd3e1508de9f8a889fca906b8419a53ff65a75237d8aaa0d841103f319fe0392c92e8b00b122e968620fb0531f01f657a50634e34850891eaf6461f450a610bd5f405a86590f2484aa75feddf8ee44c39820cabf4a7fe5947ac5b40f8e6f4c0ab86e7504be73230d8f4aad1b4b26626e26826f26926a27026b3fe2a636094d1735e,
0x5d607c737bcc31e61c1726e29526626f26827026926a1af26b45dff153efe1797e371b2396eff4a7fe77ca100f8f0d4fc8619df6c05d3c296228469df2a04ed258efb6f583c8c0222506d29ffb532f442b039c714f4a7fe8448986f2465ba9517e2a145ca11519981530224baa516414725c21a5a25924b694ffd3a81cde899d7def63378fdc5e1a0bf1f711334a7ffc283e39bd6e71c7185f09dd814f64f22e844cd8307f654288ade17b852ca38beba92c0422d29ff96203e39f02de02a3ca5484461a153cb3e642b606310a126324437a25ec513f79f61df6ded180b3382589ae60d8de3536dda8e332af7722c41d883c8c05405ce394804f1e94ffd9923c07c737bdf5f5e88b2824ea538c3c00186a4ca40a48589aad47309d5180a70ccc003a66fe3b1b579df5eb079180c443b1567ad57e94ffe9e0fdadeb8e5887cc44445071ab6fe76e5368d6,
0x2de579dfa4730a3e4694365a53ff56d9207c01ceebbfd29ffd3a8e3c4c18de628c9c9790c9e38994c6cbbf6b5828b860822772f1ec6ea0cee510cd5d3107cb01d301d4bf670bdf93eaf045dfe94fffbf5d679807c737c17186c7a8f26e26f2701af45df615e99187d8d43bfd29ffd46249418a66f8ddab9dea1b1acba31749e2fcb17dc5bade4347ee37d29ffba575a03c283e39be2de62f661a3015928f3a944a3f11bb30545cec0ea87b237d29ffd38d935f0e7d608ff22f93e7222c39481493d729545d6f1bbb94124130d9694ffdad9ec22d8df71ac64313a66388c60a3aa3b01928df5418ef9dc86ca378c454e1a86cb4a7ff4e9f0f98d5d8e6f30d8f54d47b3fd1bd734226e1f12dd051379f3a2e9c1c17d835c8fa8027e3e23a92b415d46fb0174ab53f670aea5d12daefc9f5754d7d9e61124d8365a53ff07c763cc360aa7a53ff528,
0x6649ab1d302ae1b9d412f9cc9888c363d2a89214b347064a64a683e4364b35177d84a67c48ea2ba1b2d29ffb563be6f35e4a68b8f9694ffc2f1b2380c74a67088bdbfef35e386a1c6cb5c91c723a9f623b23c18187f8703ef4402b86281ce1b2dffd3c220d94ee4e93c4587f90fdeeae2f927cd060cac71d27d29ffd3b5ea1d2f3794c7cb85cc0ff1dd2122ff9d3194514aa6328c29051651889251a8de37d5061f277275239677484a6328a29528b14d0f9694ffdb181f1c9b2069d51cb8c36bc396d29ffd5ba843728839903e3a55186c7e8e3993713789b34a7ff4e3646f77484a6317c29528a14d27b31ea316f51a8de1b224a030350e4fc5623e5a4d44fabc351114053aa31a37dffd3b633c832d333623651c4c78d9694ffe9e390b131cc372e4386bc5849aba93aa25547945c6c96686cb5d48b106c86cb46c9de0f9a3c23a86cb4a7fe8187f1cb30df09f,
0x70ac139845c4c88a5fc3c0c49f64f1397d418a757bb977ea813b3946ae8c454e1aa4faea5df93eaea9dde445045873ca7deeff4a7fe77c0f10d316ae2c080aeb3cc3c540a70a48cc7bec77f351f64aa34e34c20fbfd29ff9eb03d59df4056f188a549963cefb62e0517196f3857d87da56da56103bed3be422abd5027692d0d4a9d5fa53ff2c4abc1d0e38586a80d5fa53fff5b5903decde108b4ef950276d5c844a9c351df694655ead45895754e1aa1f3ea809df69464c4a334a42b1785880adcbf25fd5567529fe249ab8ac975a037b8b3ea28cd29ff9623320e7c0629015bfe6a54c7be646212222655fad8d27536dda8e332af7721d85403941b27fe75e7bdd30f54ea538800812dfcb2a4faec8ccc600d96a8314e4eee4364a813b3946ae83093e94ba932d58aaa0d94ff3180e2c08bbec0f80fb1a71a42bb0a20d9694ffe9c2f56a528,
0x3fe8783e3c2442546b1c66feef487eae83337ac1e1132ea55a1faba05b4cced6f54a65d4ab8fe94ffe9c7631d4652c5e3ef28731b1983b0ad47310fc60384333b503dd30ae37f1d8d29ffd3a3c83c79794b178fbc83ca3b928569973b93923af38b3841707df1fdffd39972312585ee1b9ad0e3b55ae86acca8032f6a665b451976b22124d3125b5368a500d590702346496dedc540d40d334d31d79ef566d53d6ad879d43f6914c8889877d6f6206a032e43a70220432ed29ffb2f03aa9245245694ffd910efb1cdec4074465d1db8122668e63451df6ffe9f97588314666e24f826698d750dce18699a53ffa7bd4ffb1d888c3ab5d9291a6694fffbf50607c7664931e41dca2181f98ba940716045e372953303441e94ffe0601f1ec5f60c31f01f6d19a412d0c52b946fad4d095add2edb96046b77fa53ffa75ea3798a25e46f276b,
0xedffe97367300ce2e41bc618429b5bc760ea47517114730ee4f3cf6527d80eafbea5b4731a3b06d8ee4e8ccec07a9b880ec6ad73101b669974070ec17628dd79c9355132ad8792287634a7ff4e8fc720ddc9e40db25e960c98d687e47e8914bb50028a24ccfc83d29ffd39b663c254240c7adb6f6f2c03d4b886b050498730a144ba5168ca28f2f5c85c87963a18e83e679c69862032c731a28db35e48e0ad750ad29ffe7eea0ba100c0e480798fd0b8e634a7fe5d8cc839be301e5a0f0f6088a9e85d2ab5d170605a090f1d41c49b59828ea8db34a7fe65cf298e5985d841baf01f2f724daeaa2a55b0f6fe9146d88996f20f4a7fe0993f8e8a86e41132ed29ffba9353639760c64f8276f36c20f4a7ff27a7c77ffa5cc1cd9428833aa2a474fd93b8b6228cc32e43ddca4fb174ccc16197694ffe9c83c753639877279043d4652c5ccb883d29,
0x1a708f0c363d611eb96699019798288187d8ec0d08d4247330dffd38ec2f43de7ac6012632a11e7258f294ab59a51b2017132f3050fa1033811aa107a2aca6ca35567f9883e574591a95dd29aad7fa3020f2f52545574a7ff4e3b0ad58ebd11acf79ea7c1180a70498ca8479c963ca52acf89669f61299776442062ba67234c34404f7f55233450aaac5470caae97616d5c47634831d89fe620fab69747f42acfb040c3ec6846a0a1156dab72e5fe64c8c083c25a244afd5bd29ffa531fd3ec03e3d8b220fb3033390ab12d35e7ecc3244afc55b4a7feaa4a389657ab263fb25a03e39bd9789308f12b8c35288dc520e4b7e4e999a35845244aa4d06956d499df4d4348e1535942ca4ff86842b83582ac7882ada3b1eb54d4529aadcb97f99323020f0f289535241ef8d5a97a215b5b42a3d4b88ba343714a63fa7d86442066506721f856ccc07635709998c0f1e94fffc78f2764e,
0x3fe37ca3584244c72a04cd7e52c4588916f2124cdf61298ab181892cddeb9e47afaaa93c975754eef216259d90e3e661cf110b9738b701f5576bef7af41412176ea6e2fa93e1e26aac32f3220cd3391a812924940661f30d21464ba6846a0a1350d29555502767893fcc41f2c82ba5dee3a9764fc88f2ae2cfa1298960a197a0178b9e792504854b34c28aaec6041e13e1411ca5ecfcb4a7ff4e6618ef7af446b57cf5e163008f2ae2f0e61b1f357ae51e5d9f120a45df61298819772b22badfc810e18d11422d8d2b312202237ea789a53ff6641f1e0d2f530d8f6f29a998694fffc78ebd11ad5f7be158f5e14b090aa30342a5447894c7f516bbbec15915d1036fe40868870ca116c69598910111bf520f4a5558b9073fcc41f56c33051a3c15d2565afa93c458aabc4af42ff14141e2aba53ff6bc3ce07c730d930f134a7ff4ead9e7639bef564c,
0xa7fe0fdedfd81f1cac92794a226ff752b8d8fae50c4b079bd4c34aed18d6349c9694ffe9e0248cbacfed8e6f8c0c3c5926186c7f2746a3c9b89544b50ba6f3be9c09c42b89cc9d0924359b1297b65e2b21f61dc61060c85f4572171ac39215cd29fff0a6f80adcb214a8bf14790aa2eed8791abd10adc2a152dd4abd7d730555dc884bd72792eaea9dde42c4b3b21cc395675e713ce5574a7fed640f8e71c718fe9814a62d08befe958559beb6b2a8dedd9212d29ffd3faf8f3b4cdf3142bd11ad09471871dbfe04b23d7d29ffd396d3338fb583e3020f2f5212ab7ec22c67c21c7fa8da2a07d845e6c800926f668871dc350b7ecc8cc4a1d294a63ce2868b9c6d74783d518287212d29ff83e3b1e61a1c4d57a1bc999a7a67a53ffa72c4438c738ce14e39951933031810785a0d70fe9f7b327ae8f0f991798df61299912ad9a0873d7d29,
0x6be13fc6b6f39c73330ac899a53ff508f5d330737b325b4f99181079b52442465405b97e45e368de0a39f6047249a21a176e899a53ffa756f1c9e4baba244fe0fcc4968962e6eff5b8d15245d5bd293923c8e158254074a4f1fe45979ca396f04cbd0d6dd18243f08bddf030891a53ff556ab54652a07379471484652a461d5321f28627c272954a3b47615a97a00f6ddef38cb0896202bbc7515d1e46aa777fae3b05b4e9b8beba921c7cc27cc39c96ab6d7c39f5823fc8be4f9e631ac9dcfe0fcc4b20ae89617756f4a7fe93cae1e307d6f0ebd052071a952dc6b37d7f1cfe0fcc55b5409d96416e0d65aebbea4e4aad7fa302f53cc56f4e48e50ac0a195922ce4b6f693d6250ca84b756485ce4b4a7fefedc29e4039be26b7ab72c2f82b052ab7b1f1b4359a53ffa756f1cf206b0b21dfe09c91582dd59091a2e3030e50c7e061e8d5bd,
0x10ac71c41eb2632a53e43cb083d9a53ff4cc1e76870588ade94ffe9d55519982f401ef79eb18047957872407ae63e6ab347c5174a65dcae0ac8aeb7f5574a7ff4fe35e885603def82642a2bc2e83d423a18c02e224023c5fe6b8720ca522eb34aae94fffd3f98398a50fa53ffa751c78b2718318a1bd2f3f3a4aab1356ddca876b2f5aa508aa37b8b9591bd1bb24f5af63c23d84f2592c2a74a7fe3d8898f986f2fc286564ab1ecd80aeb61c9191334a7fe0f8e6f63cc35da8f4d559225105905197a76c0c7547603d83d9a53ff44c07c72792eaf43f0ac124f35b1fe1c71c679f030adbf96d0c95de7e10188c65e19a11d83184287d29ffc0c039be2e6285208f1019dc463051d51d80c90c9694faea9a843e616d5dfb583c870a189630f6b9c4a08b42874783f08ba6a1244719a342a1f59787197f1e093534923346a08c1a53ff44c07,
0xdf5e178c0bd4918f3203a92dc85f4a7ff4e4798f57170b96e1641f85c5772884ce8cc385f4a7ff4f3b4d680e39bc9318f30f85e4e8d3714aa174aa25a4de4e077d3885713993a124a17d29ff8d603bb92b6d7c2d6c43071de78566655bd29ffab6899eb83be63331b14fd1cde08908789197513516e23be53080e32b7be3f5defe15823d81ac8c01acd73050c6eee4424a1d9883f3fc6e9ac590574f996baefa9508765500fc88f2ae2ca1a37d6542f0a7f3742e508d9da8c7b135b4a7ff4ec7e3a6e2951869bd357ae6844aa5d92d53c8f2ad339da8e378df4a52b0aea2ebba53267a53ff20c930de9c06bd178dd299f60af1776441f62b26723501d05788df663eb3ce3e87165559787185a00c83d2061f635055755577256c8351be6267090588a150e94ffe9ce3b1ce33025a1bfa3c16445e35a3e99effe9c7b276f98a15e8,
0x3cb69992ec1b2d4c602a01ca1ea7111f4a7fe94cfb06f4ac819ef76a03d4e8473a9f03f8324d894f92bd34c56a3441dc2b82badfc47d2da1b21d8daaa01ca257a53e37bc0f2bc50c5e160eaad45c5bf8450e943afb094c1990328676753e0a5cb28771729840d13dd43b1d4698c88ad45c46a14b8452b38d0e98a11091006f143bffa764e3145093c97572556ddc884908a272f92e94ffe7f07e620f8e4b04b4ad97377c5ca915bd56ddc896272fb3042fc2b0503093c9a823ae53080e812e94fffd754c1cb6aefda9bc6ff7b4d4e1466a02ba87e023924d0a17d730216a95535d92ced7530e559d79c4f389755b89cbe790a813b5d485f862ca06127b0e51c788b72dab8d7a15bdf5d537cc2dac39e242fae6042d52aa6bb259d90e3e661cf117395bd50c4e5f56e1777242250ecfe0fcc6176be15828182188be4a6b61cf10aea17,
0x10b8396d333b58c0bd6372e04acf810e146757cc5d48fb5c4c75717a952b17695edece2ecc6fa53b5246664b80eb7ab5c17825648843d6bc7f3f8bbc9257a53ff84ad6e1201cf543811e17d29ffb325b45d97a83c6041e41fb5b5c878918910b80deb479f92f7b38e6641bc1be44a4af4a5424f25d5c85aa55da56a9877054f1917519fc28752bafbde0792d12a12c61d75276a38ea4af4b68762e2faea676ba8f998727c4af4a7fe95e3a843b82a30278c8bdbd470bbde07a2e2291b76fea1d7f65b42da6647606c9ffa98c05403a9eaec4474b61c9280c09061c6f6ecc2fa9588ef79ec1eaa3a5df30b2a0112bdc3d3e47823ef8d9951c1a257a53ffa763f1d4a8c39abd72ed42fd9a13abb50ec2874a542a6ca311d2b8ba564cf0bbb52750d66feec9656d75581250ec0015c15f6d46b34b699983c7d6f58c025485f49f,
0x2792eaf77876b7442c4b4604514c148ab7a160cd0d4b6b6a7d0493421c85aa5b6cad43a239ea7c1ad9d562aa5586a974a7fee61c2839d4e3b035293c964344a042c8c0914435ac98ca843531a45322124d312580c5aaa5d4cd7e8744359f90d694ffc6f31c3b30832eb791213c975290b24e2450e723f2400e6379a37ca80757ec69a23a3e08b8dd6c1ee9038128620c224d56a1d8a5f5b1be1bed29ff83e3a2a7556a1d8a5db7d6c6f80f27d5d531bc282bbd3a89686b37f1bcd29ff9ea0e239ff2453221031a624b018b50df68ec36e5c57158604d2b27d5d5325abbc6f349a0f5ab61ec3c607ec9089410eb3f4af4a7fea1c77724ac3b82a3088bbc65bd463786d8757f07ec8dcf809f529fc5ca874a7fee8d8ec6c900ba4379a95c2e4f25aa67521619855851b2f3e6230128257afe1c2c6f0beaac32f0cd2301a81280aa330690331a53ff,
0xc44e647f8954c7987a34148bbec1882532a7af75da80fc385badd766704cb91023fc578dbc39ca9dffaab72edff4dd54a14a9acfb2ce3b07fabfde4701b79100e685a2445d06d8820f1aeba534b5b25ea7fd474a7ff4f27c7a1d531592bfdcc1435fbb97aea242457cec877054cbbc624e45d17146960d209008fc3a15fe94ffe9e7f9883e3795fe398945d5b0af9d919e28af64919a23c3ad5c5a2ab74d381deb660465c5056f28611f467fc91440c3ec6842d892cb6deeb715fe93c975756c6f34a6bf8bab615f3b233c515ec92334759df0a8b81dd7fb1810789f94153f5279c7955649d20c8f2ac66b60aabf3acedfb0ae8fe9f607707d9841832bfd19a65464c11f3725425ad4d7e574488a3aff4a7ff4ef08fb18f62aa8fb1866a0bb15496af524c3f0519a42b90c50cd694ffe9d438e6f3122f68b8de3b923125823743f7bdfea521a,
0x8222e5f843533d4a728e9c9d5180a75001060deca7dbfbaf3b11595d77ff4f528271bbaf1eb1805087d0f99a163ea5d29ffd3eaab3639eb8763cc359a7aea974a7fee985b88f09586f7d752bb963170604d78e27ac60624fa086b47708399f553d53a94e142411a53ff45ec7dfd1a883d74c2dc7d75258c3b8729008ded1803b9a71da9ea94d181578923e1dcd292599dab0133d46d93aa3014e143171dc23823ec4b5e12ed5ba820a1203da0ee6baf1780db6a8600204b7f2b249e7d82041ce62650eeaed6acfe9f60811898738ae0acb7f50e94ffdfd9d301f1d4a2370b70762e3020272f05df6a954a7c560ea0a74ba8ec90119f9864ba53ffa76a6506c78307cc30debb3fd1d8a0a25545df61975403942599c811898738af0b0102cbebbd1f60e70ff36f12eaa5d48ae8fb07387f9b7997d29ffd3a8735f2f752506c76a66b0ab8b26c75086e,
0x122a6a87447c36cd744f928694ffc2ad4179e3dbc640eb8e887e0521ba88fb4a7ff1d8f81bcf53aa190190d1cc16868abcf4a7ff8e6f3ae3a21e6210d29ffeef2f8cc752075066a626a8be4aeab75086e5107ae5db111f431ea247e1aa9a69b809f0a5c89bc5fc1d28b2701c017fad4c5fd3d9795e87f95240892cdbc2e90da212222201ae5fe9490844f437a53ffa764e314dddb2e6d1997577286c822f38b90d54aacd1bdd74a7fe0f8e71c71981dfcdeaa5d29ffbbd23c03e39c4e30e3b02435a53ff66007f4f7f37a376c0de7a53ff77a07389c721c605a40debef4d4f4de1bd3d5d4622ab208d3ecb18b83c1a0bcd5788fbd388f3db7bd3d29ffb5f2f07c7ddc6e71c8707198137a4aadfe1f4788ba6a32e4ae0d0de99e34043cdbde992ec36893ec1a06de34a9165f4a7ffabd783c3721c6ef4a7ff7565cdea6dbb25540,
0x6fa9b284a3ae985b8faea4a295007707736041d4ae2fec3b0e10a6ca50275df6b1b8ba0560a7c410a757a940466ea19f91c145694ffd4391e77c76c62fdb683b82a79432e1b656619071a3c656e8c00ce5f62249c3f4c4b7b14567e321a734cbc40878dadac2d0d688fc4642d52fea4b33a1cd694fff7797b5803b653a8437066528cbc2d42d08fc19e9020669042d019eaa502cbcd54aa4f04a9d29ff8576baa0f8f5716a20ea10dcc4452979b2f066b01bbaecab10e9d738242cb78c81d71d10fc0a43750c8694ffdce11fb1d209203dc33d29ff97e0f8e6f3122f68bc0712802733b540db1ea5589d4570c7c9ed6f4f44ec75226838086e4e063d379370bfd6a05dd4589a1448ae3756ad87988922af32044966742acd290a9281af1b338d02f812e0250d2505668dc943494188aac9a356e236c4a1a4a17a9e61b9bdb55ae89434a7fe0f8ec79ff186bb,
0x12b414368848888806b9afa53ff19028e39be2e51501c78d33826649bbcbe1d9841a25bcd5b7f45249e48a16a1ce47e28e94ffc1f1d153ad8636cd502d0adcc4557a126829a762b7cbfa06cec2d5a991935a587a4102d0b90ced619c992694ffdb22307c73797b158694ffe9c2ad8d01d8e515bb9582fe8a8766116f0cdd78b80c90d10d78d9b02515ae8c8fc2d438c93c689acbcb6c7351dfb90823f1b90e71926ab6285599c689a2ae2e1488996e8ac927af348a5b61ce1cd1f833d29ff9286387665c60436d6f50ab313455c5ba830f1132dd2454bebb5b639a43a1ce3b5b82103264541ce2b0d74c7f68cc47c4ac2dc5287d6e2a18dc1b62083ac4511b4042edeb8a2b76ae34a1d29ffc1503e394bbbb66331b1882077083d57853a945979f61b58fe8a3a53ff55620462607e67d55cc1b196d17408231c5a0a3227a9cd1a219227545db68501bf31c34a,
0x8ed09c7d41d91b18119f6f43a21093e94ffc2b0890dcd68fec0f8fab1bb841691771342375ae8f4875e98fca72deb6c75c3a1f133a86f4a7ff4e1577a3242084acc738b2f1cd7a6018ec5403b73bc65bd6d8ebbd9f74261e637a43c86ceb0a908de9eba819d11c0f6db69e86f4a7fefec0ef143832469078665ef4f4a7fefed054cc00f8e52eefe990477fa53ffa747e39bcd7efca546e4624b0fbef70dcd684d1aad745dc3216bb2f1cd0a84760143a8fca72de75c745f114835235f75332c718ca06434a7ff4fbbcbd2b31c643bf0ecd11171b286365e39a38dbd5e8031d8a81aa1a50f6280d7884c4811814f3d4a409e1a085f8ee3bfd29fff7fbb506078ddae8fa10e312e0ce90cbc73401eff4a7ff0540ea0dbbefcfa0de1aea37c4a6a21c383005d20e686434a62e579b6da6c8dd94a8bce08d751beef2ffbd351e59978d638e3f07063d702011a0,
0x18863e0d969f6141ac55515e86c07da633fc1125d1602590f825a1a41a72900a21511d236b37f5439af310752c19cb283077b756be76ef55132db795706bacbcda039cbb4dbc29151d29ffc221623a938c6393455ba83111f11241185e718112ccbcda1176ec2a21f81cd222eba53ffa7e5dbf51c7afe22277302b0bab9b7a4a2ee508927f4cd746e4a28beee280648cbc7342a11d8d4eb0b108d1510a9b584a2e0aff4a7fe156acc7a943b302454b7adb1d77be568fc674f403f5625c1095adb6e353d53f3e6d08d751f2f6ac140a94d103b140d29ffefe0e6ec6f581f4f4a7feee552b2f1cd63876af42a11d8c6d946a86956f1fa1406baefdb80b81a421286a3a84f07702e8281bbf92e59ddfe94ffc8382a07d555bb550e30e6be94ffe9cd7eff1e2fe9eee9608c48ddf7dee4e38c062d0e14c455727dffd3bfb32f1cd2940063b15093c3651475,
0x49f4c8b062aca32c82ba05d7724a532ff5594747612ba633ffae302372f024dc4672dc51ac2122124131725bfa53ff0be9db186b8edf51cbcda8d6233394771da2ce6c835d74c6a651d3e94876e96be1e9d30b722e8e5b56fe94b8c6aed6add418892a83bbcdd78bb0d1c1077a81c6457ae0c3bd29fffa79f43983039bdcd9a992f0c506b757f236a8b876d7cecc92a259058c81bae94ffc2f75236ac76da5060ef776b0ab8b7502a23fa4aa5da04fb03bd65a0edf61551be3ed319fcb007c0d20d395d85103bd29ff93516503e3d5ba843726031115125512431e97cfac398f324437f4a5bee3108975752d5e5dd421ba2e7f90cc708b3d6fbae98860d4189aaadd410d9889e38fe92aaf37d86d06ec1cc7e122397d6be76648ef5516fe94ffc2f51c13e38d5fc8da949a2ea481db7d50277198ed119d835063942841ae94ffc2f752,
0x928110ed72d09a322c286ab6feb677787a6ce94ffc2f6fe397a13c975756dcdb9642c3b02acdfd29ff94565b1e92630df57e61a03def93a8cae8b2394721775fa764719bfa53ff2bc1ec2c28564a437844d7a070b8866a4fa53ff6f9bcda9bfa1db8c38e1474a7fe2778983039bd2f0c506b492893c975756c858558761501d32747c8b8d76be07bde4b44a9fb156d2928aa03a455a2e8f86348f09595f7bc0f5e8b782e574ec57124aff55c5943217727f646051d29ffad64e6258f5f03e9d7a0c70b20ae8175dc9294cbfd562ada5217a5716e23946041e5c752faed49f0d90e530727d290be4e518b9b31af1b502e51d310c18ab28c502be07af4144a3a5b83b08e5315dcb205034a5bf5f7bc0f5e828c5e4ea32c82ba31a5dd869d91c81c65fa93ec2b3f716149cae977b5c925c433527d640ab76e5fe22c83c66e,
0xb2c3dc59af5f7bc0f2be2587656a2971d0282e14f81e0a300676104084fc5b169166277ecadc1afa53ff2e04ae379b546e7c1319fc67248f7a730e6d114474335a6b88db2e6cf28e304a0334acce35b5d5afbde07d5c5b0f4373a80052b3d024248afd82f79a161c13435bd2bd7944ae7188c056671ad53d6ae1ba552426226bca7a160cd68f6df1a03babf1ae6d8f781e3344f25aac10b1afb0dd7c0237cec95f4510cf4b8cd12466b55995b0f500eb9b38c3926ad5c373a812131135e5e6874cbc734b1c40c698341a53ff93e3d24c615f8d761aafbde078f64f25aac10b0f7b0da5228caeae2ec457c59d4b9411eb0783351443de94ffc478c00723c24ce48b614a2fd2a9437a53ff1d857e58e4ae81037cc67f56c3662d68dc67249afae6d0f4e30a3724d57eeabbcd88a4fa53ff30607c731431c6cb7daf9da3e23c72a5657d7a00f05caeae3b5,
0xc731231c6bde295c1e4602171ea8e5aa9afa47881d5695e96d2396d797d292cc5682e2dfcf55364ea8c053854c0045dbf0810daa74a7ff2fe58398a0db3c4ab1bfa53ff40e07ab31223c97aa74a7ffe9e7d0e0e62860cd4ce6d755409db5ea913992544b00b08af10375d292e83d88288307cc5425441aaa62f0810b8458e14aa406a9d3d8818828b14354c2042e36b4742a74a7fea906f3641aeae659ce4195af3374a8c3e580a9d295ab541723a91711ea4d027ddf0f5716ea0c44954528a940f2efe575d29ffdd46a0f8e6f31c2f48ba56df479d55f8d711b65cd9151eebeebd114e35aa23d29ffc07257639be0f23011b0da9dd87b49e8ddd948a74a1ceab6225ba5a81cd760664cb707343dea84330095960e5527cdd07bd7ec35c9f571bc21615619a35f4a7fe5b512c6fd4bea5046d5d7c6e335a53ff19a69a23ac7,
0x186540f2c897542ff4a7ff33bdfaafec6f11d5ba83112551181245e712ccbcca3e0dd875c3f023d29ffad908f1cdf3383e09dd552272b031c2f47368bc2017ea810db7d5f8c92beebcec4bfeaa4d109d75d4ae8c08cc027aaa246e356feb540db1ea9d518095c07b5329b29d17e358afdbfbb115917fa53ff50e97b7c1cde629000a7c5fefe6c08a5832ff4a7fea9072792eaee6c42c6bc363dc5e1005a97e80ce45b255760cf8ef0ee9e0a76779a318d10e3c6dffb6665ce1da54ea071fd2533af555ce2827d47bd29e16a82e22cc2ec5366dca0a3014e103b971755884035f4a7fea907c737aa04366bc5e1007b9dafee93144548e95f8890938336054e94ffc2a6346018f6f1ec6c2ac5b092bf46ac2d5bfb1c0f7a47445847875b175a170d86d58b63882fd12752b8b686c9d8a301510f51ac6e3de94ffd1ed78398a437a53ff07,
0x580b2df9da7cb35dfb95b129aaf5322c49055261066c6fe94ffcaf36cb1b8ca521aef6c6ac9a033a662f3186abc89a7ec4a889db426be94fffd78f1ba531c36846742a35f7ff197bf52df2b235dfb8da89238c067942d0dfd29ff95e6d9637191ecbe0d60d752659652451c520ed986bcc89a7dd50d7d29fffaef70be3a531c4558ce7944c80a3de88e633fbdc3f917e998d089a07a0b243c43a067067866d239afa53ff3bc1f1cba0f60b8ae3c10893455e1d040a93f3a76bc73269643e656da3863bf7ff197bf52df3d6ab4a63bdfb8da89277e94ffe6d95b6a555e65846bcc3a0831ff9fbebc0238ec4aa7f2de47c9027c0380880739fa9dfa53ff8ca8703aa4da847f9f2ed36fe88dc6047bff6554c65efd497c1224c7cb75fedcc9d52ad53bff656da8c97c72dc60465fb4b68c9b237953a53ff8a47725e607c7752,
0x10529087343010c7e67a52aac579b4a6295041959f320c28f9bd3ecb0788e9ddb42a2ba4cc60e4d0ccf5a99ab86faacf588b1f5b1413ec1bed6224a6bd46f86fb4a7ff3b7483e394a391afed0615f9ca2573bd5e7e9a88df694ffdafe594c1f1ca574c2ed5d5636c4d4fc1a9b8aa24012522383b10d5093431be050ab79d7966febd46db4a7fee88c4494c0e9988209a0d20db8dbcbb42910be94ffe32236c6072792eaeadfe642d698ab72d5a87b7ee16a5fa66c3911e94c5d9636a9a5320b7d9589d90abef5e41ef4a7fecb0c1c72a26fe94ffe32df07c78bbf708c7b80e98ab67e6584ecda7cb91e288d60d781711e8e366667066c67923c8fa53ff2e22e80737dc78211268ab16c3bff3b4d87b96aa4bf43deb1138c3f95e677e94855efd49b51c208ede5f1cb249161eb2a966666ccd87223d29ffc64ef0798b7e7f,
0x17fb4d2b11e39647199bae7ed1246599ee67ca4491b91b667b57893d63d8d491c691b6a4f58964491911b695d1651eb13f0fc5bfc14311b6f5ec30a16567302ca2baab8b7f824c3e4f81e9fc104265cc8934a7fe3a87c06f36a5e820f7ff196a636a1d45fd2b0c38772af13aa7b11bea49a07b35888769aeaa2f50f487cc3b9a53ff5ade78eeb0f54da0d2583f64c31dad69a3e08dc7534a7fe3909586f2fc1ee03a62ad93ff2cae929b53578955eb142e28236a8dc7bd1ec6fbf3cceaf127ac7b1a91ef4a7fe94cfec9580ee34c30a515fa08125d6333d77c77aa8996ab8dbc37da53ff6bf96fecef80f8e52c2e27abc4ea9ec46fa92681ef4a7ff17658dc64720be0d72792eaeadaa642c94cdf1561ed9590a8b41df35f7791d41befcd65b3398cfe5746bea4d7d03def5e88562ba4a476242a4a6d08ea694cde67567ac459a9
]

private def stream5_1 : List Nat := [
0xa9bd43bebca810c1bca559aa152a74a4ae390a91ec3b2a04cc51e4d0ccdef5e8430ccf47611c9b9bd799ea072564b1ef4a7ff4ffbe0ec7877a53ff9b8ca872a693cbb4d53ad8ce301d8bf2a5ef5e8a78bd0c1fa90ab42a9dffc64d745017ed29ffcdc65532fb4dfa8d7ab7bd7a1d889a153a52579b656e64ae4d04cc30ca829f35f7fecaa98cbf91711b104553a1dc2118628c3bd29ffc67d3cf0711aa01ae3d93c975756db1885855bf336ab4f9799afe958bbbbd0407b0f38909979a487385f99c847aaa465b39121694ffd4312c8c861c5758f6f2a0c1bab1962d4063d9afe104d1be67a53ff8c8f79983cc55b27f80e767f3b4f963d8959ca5757bd4dc48d89008b07bdab224240db1fd94111b6c5bfc143112694ffd7f74bb20e47448cfd857d17878a219c90905af7354fc7b34a7ff191ec20c1ff3,
0xab9262b642c33451d29ffb4234d11d106ff00f8f319fd152582be2865ac8a232e1e024e0d670a3ad8d01d0f441afedbeeb70f48f895999af412657def236262d6f4a7fe5124437e67adb8b12836f4b9263de4c562504eb23c36635e05f5bd22c23098f924c5a521571658a1d836ab8c8e708c344a1aa171a56c56656a1d8d6c9309409a08f1d7564961e7ee51eb7a4f25d5c55885893348f093092ff0fdca323cd93b6338c38e6ad5bfc3991226944c8b331ec911ef03ebebd04c45056316abc51df7dd61daaf60e2cdc93f05c98b50b80357250d4721d856c244d6c671871c28c213e128dfb8a3a53ffa4f2c1cdf69e67a53172bc6d94c71471e399aa45007b07b7bd7a03b43054e96e2390bf6d47b34a7ff37196bed3e5b633a64211ae281aa91ec5003b7bd7a10c153a53ff9b8caa5d339749b4d53a52577f64724ae17e,
0x53ff50e6bd1f99839bed36c6de79ef91085aab1f15c36fad585c4598a6dcfdfcbb1535f03e1035b6dc9e4bab92a10b27529c11b3ac6b10619035bd3d46813a94e2001b7de7cbcb30bb35baf9ddc21b19c70730ef8718cf99135bdccdb19c60f71c71fe3575bd292bc6d94e1953a53ff11aa75bc77898e36e7547bf62bf1449f5724c56c85866847a474d351651af81ef792c15f3b2b514b8e81f014170a3c514466c49695810843066e051d29ffa3e1be766d4b74495ae39a65ef67dd8416e0a3adbc56afc6d8512792eae498ad90b0cd36fa53ff28c9cdee2c3406cc6bc0b94747189206bf52a2d0341aaccad8a171a73026824c9f4a7feb1cb1102095c3b06f36627cb5bd71b924673ca264a794764e340dbe94fff5b37b6f999451f12b11e17a0932be07bde36046c0b95d55c59181af6d6e3c9286d6f5d33b5fd5f9fb16e8a24f,
0x1fff679e5d07b00f8e6f30e1ac2fcfcc731920b9ae60c3b42a93a0b1873593e9485ef346c81de0c733492c30340458ec9216f3a01ab2386d621c1acd6221686de55c00e94ffd559d33b5fd5001f1cde5ec41fb3ece94ffdaf47e66d8c0e6fb4fd96957fe78cd3a7004f554475e8dc6ad2e8cd43a20c627f6464335b4fbac8d08c9b7896d622819ad3e01d45e8e8bcd3b90d76354475ba77b3ad4cd29741ec2fe513eeaf536d668a4370a80c69758885a1a28fb3ef4751fa1e6a271a5d6d86de3ed853e63ef7555dc9a2af0e464c44ebbcde68a3a53178db2b6e390512792d534a6bbf5521c430c3b6fa52572898e256310eccc0f575c5e228e94ffcaf3719e7fa4be12911c03b93b1e51d0a342536feec459451dc3a25f308e9578870f5a0c2c5f55dc172722860593e9495e6cc363d333429a094cc5daa9651c36fe51d,
0xd0a9535326f2f07e69c482cb5c3ad74a7ff12c6f36a7c02823d67f39d29ffbdfa9896379b52d6ad2997cbd6b09cbf3e9f4f59862628b0b5d29ffe660ee6ce31adab301ed4d4e8b4939cf6e45dc1764cab4162648fdb7d29ff9bcdab56adcf9cc9b91af25e87cd2dadec6d94c339ee74311ef5b7bc9317a09890c1d631d1d817ef5eb7a53ff2bcdc665f99b725a6e6d085562fca6007bdebd0a586dc6e0ec58126418e94ffe322307e6707c704f5b5406de101a55a93c975706c8585a8cd80ce45b255760cfa76ba8438cf831fddde61fca1760cd9047a53ff5ae39bfd2f13aabf0ea34d11d3f61b11ab45c40204a188316ba53ffde64fec9bcc00c382f5a8d82f40b61eabf49d42d5001b1efeb5d290be674ae3641ae0d5103b8cc2fd29ff85eb52e23d8c78741ccaf8d842b459061ae13960d668c32309aad77d91acd29,
0x2b31a7080099de281a77ad129b036b5d52688123bf5472f32406f5d489a0b92add40ef4aa409dfadb8a038d55c373a82d6199b3bbf3d147705035b7938a06eab8d49f6ae2dfe09396ba53ff8b95e6e36cb196dcc70a5e7fa7777526a62f2396ae99cbf5aa8717fa53ff470c746808a04b90e74ae8c92a2b5d7186df4a7ff2ab6e0eeff5e9545fba84d60698f2ff49a0e02ae2d799449889cc9af1458fb2f365e6d01fe1f018a34a6df4a4474b2dae853bc462e930eb38db2f3db707e675a9ca3922c01e31d292bc6dd8b552ca386dfce77336bdfa9f22af557622685ae8a00f601e590c608b0bbb6fa316dcc381307e676a83dc2cc2e23d77f536e7a8d3a94e1ce9fe20035463adbad5b7d188260fcced50598a9dfc63a4f259fb53e94ffc9881cdf634e9c8735f03d7a10b9169161d6bb82e3da7fcf4dc,
0xe6997a3bb2f6c7376d91a66fa53ff0a9c213403e3dbeace88eb96e9d0b2b416b2f6cba8b5d2fe65a3c3451f7a9d476cb740268ab8b8523d424a896b2f5ea9aeacba8aff51d29ff8578536ac7c18c76f384d4c1ef4d65e94ffc2aacce352750e3d5c5b115e6cbcd242a11d8a073d6ea1e97f3eaaf9c22365bd0274475c955958a0694ffda99ea8e11b401f1ede31a4760ecbbd5156f05fc5037776be1e86fb9f19d298b95e6e363905298e35735fcff4992104545a9af58303c9ca186d74ef5d7e7e69aa52a8b010269e94ffe325fc0736f8eacc281e931c2f4694f195b8d304fd953606d4e8733549a2048bfd29ffd59bd88af316853e7ba360b0da294387e87e0ae0edb06399a53ff7526a62e4c72684ae46c75075fde81260f675b76cc9e1eaae2dd4187960188976d2a1d34baefbaebba1638d1c15e76f65e68623e6975b7140,
0x87c7588f4a7ff275667ba762c7379341ab427204efd29ffd471d4db9e77baf2572366feec87e3554474e87c75d474cb389ead154fbaf532320ff41393ab33fb1eb024a515fa750cd29d1341df000bfa9f4273dd204efdbcf5588aae4fad4d51288d5e69fa1511d719d476376ba32e327ab452ffa997516f3117de8183cf509a229b0e51d6ba32db79a29c3b538ceeaa7a944b0aa2fd0f34eba8e9df19751d6be76648d9d29ffd441f1cdfe93aa3db2afd19455d78b80da846d752732ddc00ec5d20718f5047ad75570a4659ea018b549f4a7feaacfece60cbcd24b4ceac6f528bac77ef83119081d709cdc8520ac0738cc8c983f11ea864ee350a5108565570a1104b74cbcd24b5cbb1cc7396e0c9a33a53ff8c83e39bca514075e36a6ba8dea3cf2e04ae47ccdd7f77674a3eaab83e20902b75658b525519665539e578ad476cb,
0xbe2d365fcfc7e3d5bbf81f01233f621b5edd7b18a8694ffc9895a81f1ec55505013012f96efb848d04cfd987a5ca91b993313405034a7ff0fdec1cdf04cb7b4d4abf34fc7621585035a98540501af873e4311702ff9ccf5c48226f633f496379170998fc8a3d0174c25341d4ae356a7b8bd8a8694ffcae698a01bd4994923b74b573b40a80a06dd4e42ce2a17b389681632045434f80ef5bea54a8ba10ab022a1a53ff140752c7524b2c676ae9fca3202a1d098ed4414aaf702c4b91de9f5459323ee295477a7787f7bb2f450148947850356ea41168281a5985a0110ff49a0f82ad6f170a3c77e94ffdfcb1eea71069ecc67f2c0a8e971174044bfd61261634e14418efaf57af3e0ab5bc5c28f5d74a7fee600f8e6fba8c44e560ba0e6c5faa01a701c2384004e676c94a5ed51f49d51eafc77baf2572366feec87e3554474e,
0x9fcb20ae8961779cf60c209992bc4c9d29ff95e6fc66f2792eae379eca8f5a6548545f9d3eb9c7907889f49f1e3d29ffaab15e6d4a16f04c6f5e806d791b994993414913332b2a42a25f4a7fb743ae71c95c6ce6c9ece9c6f7d792c1653ea0de94ffcafe3cacdf319fc1b524526358f5def8565e8b3c6cb08d7287b5cfb2ba2fa74f8f5a552251ecaf4a7fefb8b752007c7ab2462a4c3b4ba53fff59bc1bf5e1597a2cf1ba1cfb52a2fa4fc6c22c1bd29ffbee2dc9181f1cdf57178781c4fca48a90aa9f48fb2061f63a434216c3ef4a7fecbc0f8e2d8784f107de94ffcaf36280fec7106f2f8b4d4aa3706765fcd2ba0f23013f246bdc04aca0fb537a92a037b095bbf612321b0771811b140d29ff95c500dea80e906fc66b0ed035364b39ca2a31422dc3b246f1e81f0adebaf415d59e09ae2b754252a42806f4a7ff362a06f,
0xd18d6c9d4f24f01b0df1b5f090c0bf31cedaf1b0f1ef8c6c2033b2463e04ea5e85e42c44ee2fd3c3c7a53ff2bcd8d818a1bcbd3f36a61be83c8c05f63d84b299f5296857496c970361afecccc182947a53e1f322f0469f5031184ad562aa917086c97da38ea4c03ec87c6fb4a4af36a399f31451e04e672e23d85408c05422a28c4ab5fe1b0d29ffa87666d7bfb1bd441d494a14509a14b8b114c94594d1073c7b095bbf678daf8560886098a2fcfc977e9cd93319fc1f2ba2c82585dd93a53ff9dba41f1d159cf4a4af36fb848d17872a44ccf1cfe0fe7e238a4a073f739d0e95d0acbd1eb9f767f1eb532e00a041c3be4ec955359cf54733f9fd292bcd9f01522f42f20a00a83becadaaa692551682684d7ef88e2768185df8f4c30c1994cfd292b99f99f8daf873eb0443117c9f395126628f2682de731bc8265e806db9b3fb31ba59331,
0x752c76a66d93c9757f66de6fc7081fefedbd29ff93540b639bf63230f3b6de7a2b0d61b7a53ff84adf1cdefd904caccbd1c127d5c1b35836a8ac0fc132d05401aa05510a1b83a53ff2bf1cde6b06d51581fccfb1aa01ec3cd3af83a71bdc2d1686c6594ad4ac848dc12bc903f6eb9dc3415fa71bd9596a5f52c064e94ffe2e5733cde9794b6493c975756fc7eca9517c328df50e7905e8890a819fb3aa1026864850cad9fd6a68b82228c04cc7e44367bc80bf80df6e67170444998fc89d499d018c6f6754a212b78265e806d791b9bc637dece7f8560813d577f218e492f78f4a7fe67a943c54471bd2f1937237d43aea5f695c5b5c98c03c41bed51cf67d9d29ffd0e0e7906293b1bed299b8b84ccb97e460a6844741b18a21b41c4ef552760ffeff1e94ffd92a54579b3797c5a6ca9ede307f3e5e9f9d45ab86c2033b4ee4ea246,
0x3fec44e880ed08820d4479a3bb414251f4a4aee30ea4db46fccac1ffdedbab29642058468ef7c999b7a53ff7446bc732684696cfd998ec3e21c077d10111bf56de94ffc47110737c4dff9f6dcff31f183e37d7b52ab4cbf27701262b1e1a5e1597a13fcfeadef6fd97bd29ffa876670907c737b53545ab8be2d351036ad4c053d9af81689838481a98c8c2de5499f8df69493c6f127297e3dbdc2b2f43de584399e31beb8c3f15d3a6f7a53eb56c5dd4c29715ca58939169fb58e668df11611845f24a186fb6c784a188d9f71fe12b27637da53ff26237f0bee59d828ed0ec080bc7a2d8aa4bf567d29ff83e39bcecb8f1e6e0e94ffe9707c7379161311181b545f27d64b050cd7712462b22bac3dee76e92d440a19e6a9fdef78625891a97d29fff041cde5f16997e40676db56a826a5fa37b36a6de94ffd43b33510,
0x658d8bf14b3de998f6c9a17bd29ffa15a9a8e6f84407dab8d60da9b9949a2ea48390dbbdd5b9614b2e829028e51f5cc9cf93333f6844d0230bd8e63143c46717bd29ffb6834c63afe37e2a9e05ef5b69b7adb11aa035e8904e673d82e8c4d1d88a079e620228fb475fe8fa53ffabd0e271cde53853c5b75ec7d1dfc9a0e20d636b89d29ff88d88a8e0e6f4496c7f99ef56a03d882079a3cc658f6d055a71e3aa204a3e94ffce10dfa936a3d8dac4b46e71afe95989449192275d49b73848ea11e94c5caf36236d9231f05edaf1c8312a3c6eaf1282452cf2cd08de8dbd29ffb9838c3a963bbe7087c4db4ea052d02d9fcc77bd292bcd827339711ec17435e39062452d1d963757a129672c4cc684a5a6822b3dc1c5078e1a0fc0a7e23d292bcdb6daf5fcc48a5a3c6eaca59cb1331a12969a0f70f8083d07ea4f68fb312dbd29,
0x8f5d9ae2099c22274a7ff17a141cc48a551c51e2966788de6e89536e7a9c47e85d1fe94ffda981f1c4652aa03a5509ab912e9d8944eb6fad88c2b11eb5f2f718656752d541c5308bf4a7ff094a607c737acb525470c490414793117c9e38a5a9642d1b29c554bbd2fb5530130a13b0973684e9496c7f29ae8ea533a26aa663de4274a613cb736730a3cbf9f7b8fdef5e8afbaf01fd1abd58bd95aba038720b747d2683d4f81774ea5fcada0021eb7f65d64a66a41e6845dee27bc85d9fe84f893f8be2fd29ffa163f9fdfa81cde5b1fd5b3856a03d4f8ba2bfc3a0cd39e71ee3dd1d7506bee8e94a577467fab652db600fe5357ac7ede4bfce71fe8e423935743d6275556e65d29ffb113f53a103d3cb63fb1f3fe94ffd929b7e89beaf55bb8da82bc4f474a5889b92f52df474a62e579b84231c7ea312ab,
0x420752abe94ffd0bd1074493c9757a488e2b51c51e2a46785f22965f4a7eefc1ab657955501d2a84ed0720850cad57d29ffaf2639371bf6a4afa5fccfa92662529549f390957608888a2e13a9331f19ef133a0316149d29ffa16926f654495d49947147b2b29652493d5390b882670889d6a611d25a1337678a4e94ffd0a576537a8e28f33c14b49c6c2b68874c5e892fafcd13a53ff42c560e6f4497b35e57d29ffe39bce20d6355974a7feed06f390364d50af4a7ff4fbac1cffa2fd29ffa15d49126f42037e526d6e3b25ca59b394724d3d86c13b93a8879a20921c021373444e97f5125f5a596126375eb7b170ea4b08840eb69698d13a53ff42b9803f46124b8fd65a92a38624a3ccf052d9bc6e4d1285c235385368ff4a7fe89c71c8d6f54e20e41da113a53ffc7379ac2271b212fadec2b2f457d3f,
0x428569f03d0b9ef8565e807afbb258479d87e14e00c3b8cd4a188c34767a4b393210ba2fe7587549990253fa53ff1d61cf1cde74949d29ff8fe8907d4beb713e6286e4a649208c1d712c95c0ffe6f445c4824380e9aa02233cd46f4fe94ffce131c1f37e2cadfd13acacd40ad85d133ea4e0ae7a53ff5e04a607c78fc9ec12a45f4c3a65beada171e273cb6a3fd230b3d1f9e3dfbf4f42e466d4aee4ac501318ff4a7fe4900f8eebfde1d038a89043f36a66d06a21ce8f3b6ae2140aee7d8595bfd1f5cc89718a33a6161eea3e94ffd0aa1c6fabbffd2f1479ddcc1741c61b19928bd0c722f4756ce8eab46e7efbb537755f4a7ff5698d0dc0ec44e64d48990c7deba34dca3a6f2652701c11c06ab47d29ff857af93ed4e001dc807a8ea8eb19c0d328fa53ff42d1c1cdea551a0a211fc4eaed7c2431e72984cc4ce8acbd9a99af,
0x147230262216e48e412eefcf7c89dad1f6f56a042ad54b2262dec4bed9d77478ff93268508184fdc4131c82baa3e94ffdd78740e072aa410fcdb4062a2aa9fd42a5e4d549da7bfbdf52ca8ff4a7fea54858fc1d4b226b7fd96e2e3fc487afc2dcd12fadc4a193261a092662df2682573737e6c9fde94ffd0ac12465e00737e1fdf230a7ca93f767af81ebd10acd4cf7caa585c2c132ad4983e5544b43144b8ae1d424d52cf321c589f3fde94ffc1f1cde749c79034aba53ff5ddfc07313e3848e8de564a611b35ca4a4227f0c127e24312fa53ff27b7d820f8e548c1d29ffa149208c01cdf87f7ece54886d070998fe0a60dcc9a0ae862cab5267587506b83e94fe94ffd0b1f8396e2e3fd3ea6dcf31831a74a8d901fec3cc8485cce58730d53a48e6ad4e2d67fae3fd46658ab8bff6e74f93d533ce6584c81e4f94453fa53ff,
0x94c6303da8e51ebe07af43de85c9fbaf0e0b9fd11915b28cc68b2153bf93f7928cc998a3db54d06e6a3e94ffd0a23a3dc9c421b47f4b5f23084cc4ce4d05ba695de4f41a8d43893f45435b9ec1f19dd24eced1a3272bbf63f278de5de72126a9876993c42862cafbe3fd27ee25644b1f7ddfa53ff42dde0e548c7eb7271f9c847fa898f98ed050d3dfde812d0bbf4a7ff7104dda2760f8e6f3847497b0a047fa53ff42b2b1bc973586e65265240a93ee696a60be86111a09989a173a53ff42dc839521515df874cc7e789268964bbf30e59ee75332e5ef23f4d09357464dce94ffd0b95a8e2ba18452d932662cd40854b780eaa55c15d29ff9bcd909f088f015b4550e82fd0b632779294ccac9984bb733de2682e82cb51dcda8fa53ffdaf5febc737e4fcb2bef25f4a7fef1c0f8e549874c9e222519bb6bec625c9d,
0x1282c6e3a97d7f64b76ee142e75e8501847cfe1d29e12dc5c7f6c072c5dc4f9e808ff5ff874a7fe85e165390932964cc4cc4d6ee5899d4b308e1d29472e7b9672696ba08b099c9a1316082e84ff0299d9ae8492393a53fb03d7a10b88d9d680c53dcf8b96108d7760a9525311d2dff7a53fb2dc5c7f6c0e8bd62012ed4a9010a796ebfbff5be7fef4a7ffc2a511b80e72094c50c86d271375a012524056e197cc52aa5b1ffbd29ffa176abb9bdb98d924ca593328ef789a0630b2dcfa897470ed5c593c9fa53fff4bc71cc61af4a49ed7c2e6043113f38bffbaf81ef7a4e12c16152da807f932aa27e94fecb7171fee689288b8fef4a7fe854362a26562aa4cc93a3bf875fb55b9c026752cc23f7a53ff7bc6e6c75ba6818b51f4a7fffb278396e2e3fb1f874ca171e22249fbff4293e27cf,
0x8dd5106b73b0148417175e94ffd0a638ca0fe9e794bbbb5e15b58498db5eac45fbd29ffa88216ae2d3181cde44d1404bf4a3cc719295f1b78bdeac7986994ae4dc6a64de87875b561c07ed9e938139a4e9d0e409303d44bd759c175e9c0ebd29ffa14960f2fe794ab757b9fc7f8884ae5e842e75ec3a65a818f37c6c24dcdfd379d64bd4cadaa674a7fef7b533507ee6a83cfece9870501c6f280e7d5a942fecf49c1efe1d03b3e9cd274e87204981ea75e8d461e929fbd4da4d85de94b5335112e2e3fc075eb57b88267084bd29ffa14a101cf2c79871355716816cc5722abe94ffdb40dfcc8f41d555f4a7fe854a68b807297776bdda1ab9d49d415f1af097f7a04980ad8fbb556b8abb1f26e4d4fbf312f4a7ff574dc37c2826f1b2270499c055f4a7feda00e6fe64790eb1b7873aafa7d85c93392f6aed64f58255e,
0x1d40ec0628f885207e0d4bf7a53fffd83e398e14be96beaefdcdb5fbd78d5ff7fbd97f3dfa9d7b4f1c86be17fdebf736d53f4a7ffbb076bce391e9d7abe94fff3f8e1bf089e22560ba0e60e6c4b5b46be7b5355d001281d4ae3a97d5502a25814f8b8ff121014bfdea4104bd1c867c7f6656ba7857274fd27c0f29a4a07f6bd4a12bf394da9c50d8f5d0d3f4a6ae2d5d1889a8a9f171fe03af5abdc413384abe94ffd0af1c94c0e6f297777686ae324fdc9c550c50a20a321a19a53e450a0eb077a9fa53ff556bd5fda0c1f31a801cdea51a3cfd892371650fb8eb37f6262b61cefde94ffd0aa1c0e6f25fedd79ef6a6d597f3d688a5bd8fed81d180e6a04dc9a94026f2757bfa14e080029e6be35ed1a3db1097a53fb8b8fed81d180e75cd54a83bb9804b8ea5f52803d5778ddc206aa80a89fbd2683845e5ab35574e540,
0xee5ab088d751b9f013441fe7f4a3d9958861a32da2b536b4712d1e94ffc2eef6bd7fc74b047a2d230eb5cf2320eb0eac95983dfce33cfae84c45040793ceb0d35d1771976bb451f1168027531c633833c732196bbf7333b8bfa53ff0b4dd96e696ba0f1ccf42a2c6d0a60a281140e054b3df2ee4746be3fd77d77264f7f4a7ffaad74e28f800e6f4a647426897b5f0799e1ff7e5dc3216bb683053c90e80f01d819d7c743a53ff77207d54724a64748dfd3cffcdaf6ba8440fc9a3ef1902ee6d065eb5c740781bb12a8ce3e2c265573a53ff5100be5d5c5b1128939b28b4227ecb717b7e8fd28f78b263a82c721e68f73f9a9f337c46f0fcbdaf0fda51cc9636e26963e87a21c2d1ef5f79fadd67c0c34eacbfe0cc3b3fd29ffbac1dbe2374386bdad26bbd7d5dd7a53ff75c5a5349dd10defa9d7b687ee96b64ba0f14533d7f5a024e,
0x1d7ed7d60f57165945b50ffe7cf4b0656c3a7e490bc117a53ff47207fcd1d397a53625b8bdbddca3f8441d4f3f2dae8eac34659240d5785abcfa53ff0bde5d5b1d8697ff9c19c610d3ad72f76b27d51d465e6925a62daabedfdd683d3cf62233633c5fcc33a54141daf3ef5f1bc7fa53ff8fc1f1cdf4b5d078f9db994c0d68da23410211c0a962680d53317caafdf55e2eeb1540272544b1d29ffae82d942246972ef806fe7a299ebf93158f9d861b309a129bbf83d9ba258bb9b41828ec0920780523e26a5e7d29ffd5c5c373a859d8281cdee8849c94c878da0760398c50fc19d79f4a7feee40f8f089cbfa79f1f9c546e94cd747c1564d0abd07d892132f3682bd79c7210c153fc09680e833934848a1c33f47fa5f8c43f6fe83610f3e94fffaf93b2b36803b2f1c72bd53c7219f851051a44cd23fd2950e17f46e6d1f96e2f6f,
0x694ffd65b960f8e6f51c91c59ac1b43b9293605df5de96a60a491a0a58a404c8be55757a53ff618
]

private def stream5 : List Nat :=
  (List.flatten [stream5_0, stream5_1]).map (decodeChunk 11 256)

private def exportData5 : List Nat := [
0x38002050500c1e3105,
0x241d03890619f,
0x4868e040c084a0d0161,
0x123416020810890281,
0xa4521008514e343282,
0x90640114380af,
0xa1ac28d045050480f8,
0x294d21209428682080d8,
0x82294d0300e0210,
0x3581640441141190dc22c4a254a3430a6,
0x1a068a1a0a8020e244,
0x65fc090a101a5,
0x2c05a1d00849508899c1c327f,
0xd02909d0485448d01b5,
0x3484848421100eb,
0x348d2048421101a7,
0x2613828b41e1,
0x1224681878d0890108,
0x638091a0b05382148880ab,
0x6c0821a31c3e1b0ad,
0xb0df01404058245046a146,
0xe02421023583822f,
0x34044114040c0e0269,
0xd14508a1c314c4a2a5372c130c8,
0x18c4a0831428225,
0x9044061c70d0052,
0x43035858484211009e,
0x2478ec097820bd,
0x485023c13c0c2,
0xd14440a125454b0ac330cb,
0x24780600c30dd,
0x22120e16112448a04303a,
0x25814a851112821c3c062,
0x2c05150942718634098,
0xa25092040b103,
0x948904a871134109010c,
0x148a508c62010f,
0x484412120302e0107,
0xf8070b0b42041b109,
0x150340b43a050a1501cc,
0xd02d1219f050a1501e2,
0xb404045826009c,
0x3b02141b042831a1,
0x186150157,
0x278144a124283191,
0x7606de342081c30c7,
0x6143c08a0d00ae,
0x68a508702e00bb,
0x17601381c4283020,
0x6c34008620aa,
0xe7000834680a004c,
0x50d090106284a11008e,
0x516814250a240430a8,
0x485a0318d00c9,
0x78020a83c25091414730d2,
0x11816186042108d009b,
0x28d4121412c2e18207f,
0x244204410215384580da,
0x1880c12300e3,
0xb454020e08a42914280e9,
0x90220428682473111,
0x108940c283311a,
0x120440852507311f,
0x1f818c52425d0e120,
0x4c2818c8112061c3430ac,
0x26140c640890383430be,
0x241d038a3c07d,
0xa2d0284a146430ce,
0x1009e1300e4,
0x12d0a818b51210952404311d,
0x108424848a130,
0x1e0081a06784a12280430cf,
0x78785042a004a,
0xb02e409222d09a1630cc,
0x13c0a2a512081430d1,
0x1e0082a03144a12280430db,
0x12d150490d449c2914280d5,
0x1c600a02199385a099071428075,
0x1084010280c308f,
0x48040902511150090,
0x6a0a1111107307c,
0x512020c2c3023,
0x2380e11384428303e,
0x1f00a1ca2a084283076,
0x5812a18882248b096cb1148a043095,
0x7c038585a148a043096,
0x29c02804070b0b11448a043029,
0x84180849d0042,
0x29c0286824120b11448a043068,
0x14e0146428a0a0b11448a043092,
0x4324084a0d009d,
0x14e0140a011a8608b242148a0430a0,
0x2868480878c4a2238a0430a7,
0x4604685008312438a04309f,
0x9421294dc44e6851894a38a0430b8,
0xaec0010312438a0430bf,
0x5760008188d0a0430c5,
0x63810182841041020b6,
0x3341504810890017,
0x1c81822300d0,
0x149803e00d7,
0x4a0a08853128c5212f0b0c6,
0x1543518820611312889e104305b,
0x2e8224142642433056,
0xe8220040302e006b,
0x18c050964333089,
0x17600950ac1c4283008,
0x490509c02091a09896301c,
0x60b008a0d0022,
0x72c21024104055,
0x51229048c928208253025,
0x848408b021c053,
0xd054040c3c065,
0x14341212828a0407e,
0x920822c5c0411d001b,
0x490119a0d0508d001d,
0x612004130ec0ce02e,
0x410208c0814242110037,
0x146a090a020b8e3012,
0x4120e867e0064,
0x4814109282945010a336e01e,
0xe028105190d1611000b,
0x1a0e83c3110001,
0x2ec010e020f008a312c873000,
0x412a1a99c010,
0x1760087010f829c4283003,
0x4160014000c,
0x12c058260011,
0xbb01d0ac1c4283006,
0x52240821c0c1148648a043007,
0x12022b18812420d0009,
0x25121a021612a3324e08947300d,
0x2912241c0c1148648a04300e,
0xa448e818229194849043013,
0x12a7110c483818224a32914d1b014,
0x941121241e0a8cca451453016,
0x4a0408d030608928ca451453018,
0x1c314824104019,
0x481e13001f,
0x420c10e0928e1822494228043021,
0x43468a82d0896104300a,
0x5d802140c2540a8cca4343015,
0x17600944824409518948a043002,
0x7878d089001a,
0x5d802140c24409518948a043024,
0x50904a3a1a90026,
0x50904a0e0608ca3168a043005,
0x2ec01289048832a3168a043004
]
private def exports5 : List (Nat × (Nat × Nat)) :=
  exportData5.map fun word =>
    (word &&& 2047,
      decodeExport 22 (word >>> 11) 0 (0, 0))

private def stream6_0 : List Nat := [
0x26f9f825c1f835e09ff25c25c3797571eae5620ea3c26ccfa07a3a3472b1bcae24cb8f424fd90085ed30cc59313803d67b4c25b66303bc8495e1d11f225c0ae25ca5c36782ad8b27f256379683a8509e4babc1515839a06e7336ce69bcbab0a137bba12919343f7788ad515b5cb05cd21dbd66e5310cc172086fe264790734de5d568c233d33e55bd5e802410980411b3b92f8e612b0f4d08d0b88f8a79871734734dd58bd1043b4d0345de1e99f286a1d6a1711cf31ebba5a1c21c766a27143d6e09e10fd9dc68bbc3d33e50d442e239e63d70ff74b439441b424e3d42dbb27c0f3723665ffaf7a09ea0cf77bcbab429374347323270a142543dbbc456a9cb9c10b11dd8bf9586fe9ac790356264a14de5d59927a67ca68b0dbe170088e9812f0798c2b972be3976cd93d33e5345de06a21711cf31ebba5a1c7c821c72e764b12a343dbcbaac2af0c6cf6c71a1c,
0x2464dc91422101f81e99a2f94bf8056a9665e1d10a116eaa2713bc6360b21c92c208724de5d57c89b3a27e0d9c25087e21ec2647c4508d7881e47901e6266508508de5d5724619bdddd2b54e8938530cfc4b744c97b7c46361ec7dc724de5d58467a697c61b7add3fe006f69812f0c6c438fb8af4424e89bcbaae88c336315fd8d96e16b167820bcdd51e0c03342629d5dce011c90db02e612101c9378f7c873e80a9c22f67c47e2988f63a23a26f2eae3c203f73d33e54d85abc21210e4341422bf3e46fade222a9459d139f6337ca117b3789bab8c732bf3a26f2b2e3b46101e99f282c02af0980f91f13ca744dab8b7889fe0b87897a8029bebdb9f6f2ead0930cd9dd1dc1d25eff3dddf8260a5d1fb9e99cf8f21c4a5c2871f21d11fe3e2749b425570c9360c58fdcf4d1d0790e25438f903fce7ce7da304320350790791b2dcfc90751e13c11d11d1b2395880462c,
0x742ab7e0dab8b7c8dfc9f7a00ccd9baf7b0dd58bb7dab2152ea730ca8d9d237ec6b26b66ba7447bdd78ee2f45727c244bc16ce617b0d5d13755bed80e68e88fc04f25d5e421e0a4ce491f0b0a97de7b09dc734dd57e06fc99c923dc2a292282772411f836711f22282af6a57d1dc3cca14ed04d0fc1bcbaaae8c30d0aecf91bab176fb5642a5d62aa779951b38e60e49b09aca4726d6d244d744b7ec9ce7bdd78ee2f47c2c4ba26f2bf73d339a3a212eaf210f052326ef10f1c7fa42e3b2531cd3648a27b6be986e8589cc74a782de5d57446fc8c9bbc38e43c1c971fe919a00a3c2df20f725d8a39d136712721d11c72288a11d6bd2504b6ce89bcbaaf04519d29d4712b7adf1cc1c93220cb2153082e54a529d13755e0a2edf6acbab892df1cc1c93613570cb48e4dac930a28a489ad90a7792daea54251a729cd3797562f03936e69cf98073c7e88508d6a123a4,
0x177fad52ec8660badc1b541e719647a61ea2662683cc1eade5d5cad951866edfb5479cc32d41ecbd20c6e46e8cd007bdead195ef2eac522b6ae8c2f4caec3fc42043d4f9a53b91ea1eb2a46572d05b7cacaf47a87a0f50f315b56f5e987f8840878f50f30f5b2b9687ca429a56f2eac5dbe68d2327c79c923e272292280b3b0ec6d07acbae688bb02e1009987a1da0d1b79756861866ede844e68e14e8473072472d07a14b1904a492620b40dd0d189a0999da0d1b79756deb7cb8043468da69468c4a84a9bcbab56ca8ae8c36f576a7e598b391ecb473072472ccbd07a14dd2621cd379755bee68a144babc843a048c99c95d51f2250dd0b03d46cc4d84d0ecca15b0553d5244f9113dbf93ef41b53062f286a740de5d56fa8548c99c95d51f1392251491413b9208a15baadf7827e09d06ce3927b07ec74250a74039675698b1c21591256621900d8942b40f8ee7c8,
0x75866834a664fd8fe2ce21b826982f717bdb42632730d99ba8e2816ec636574302cdcb93797562915d1855da9fa3e6f2cc574ab59ffad530a46d46e0b71079c6590d189989a1da0d2b5e31df8d1b797541cb922edf664fd8fe2cee2f7c9a5d4d9a28102f905c9a5c9149140f905c9bcbaa1bc5dbed590a9753a86546ce39893438b5922b5b36c35d1790d77f74a2e47c89cc25bdf3b05c9bcbab176fc28656d7c39f2b27def38beb268d23267257547957452459a541eb710a51c45c1d7e57b26e751c90d4ec10a46e107c719aa8a290034ade5d5344574619b27c0f7a033c4266683bc2d4b0ea36a6e17589066a346de5d56fa854d31a313c9757cae464f8f39247c520f53824534c4b8152c5c164204c84d03cc78995ec201086ab7080f94d17a60b11e531dc87f87ab797572b9ea619b1eadabb2f697799f657bcbab14d148c337315745764222e0,
0x379755e681fa1edeb301697098450c50dbcbabef8c6c257a831b358cc49f0cd8b16ca9f5701765ed9e8ba57677dfa7cc1bdfde5d570294493a9a27da619b55a426424ab83e0996f1ac5aeab5aa00e49b2c0ab4cbdb060f1060d4f65ade5d59a26118d0981355ad7028da8ce9242bdf530c500de5d58de614263d455a2db2d4d913c96560c593413b84fa801ea6f2eac513e53d35be6606a21700baa3db1ef058d025c32d6c6d4b415fd7cd24924671862ad6bf41eb3d34fc3894cc1e43db1ea6f2ead043f41eb5be199429fb8f50377f09d49987224c64c429019637c774288288d18aff1a8a15b2905c87a87a9b384fc4c584c83d8f887adb0f1144173307507a9a5b7f69902e4de5d57248bb7e7736d93ae561b9ccea71e750d15b52e46bcfbae29633479c5f74633cd295d2332291993f6e09a660595edd59aa4e0d2b797541e2edf2e49a68a0,
0x1ab37d177e2264a1df107b05fa031969459f70f2a2d8d9fea73812740d8aa93a6cc7e293c73ad734a1e2792cac10f43f7562f4110550cce75334a58e68bf8c58d96e0db306578c71e587a897b50539a6d004023c455b9d6f1e170f1384e68fc4a0c6d44c963837c45161ec734d9be7d5f8aa3309414a2c5ed16e69b3ecfc5274a59bcbaaeccdeef113b852ade5d574e288619bb7c281f31fb599a60fe0e4d1b4033b18b704a06a085b238091bb3bcbaa510ecb086ee6536cb30a585b7549987345fe02c6cb64f31008a5556511bcbab0387a936cc3376f7ec4229aa9dc27ddc0d99319310af29037c734de5d59b67a8617345785fe5aa69063cde8e0995ea586cd7398866a59a7a8fe1330e69beb03d659663671a730af3d4d3d45fe691401568b6ec93c97572b062c7581e4f9b315efa9863b3b364f94f4c35050cecfbfebfbc0f62c356ab2bdc10c32c5d9,
0xd580427d86ade21e198d95e2f61767bc732d50e749bab1774fc6709ce9f89d5899062f88c6c3d8fb9f1de5d57a668be530cddbdff06a002981f13da18b1b2d610e3ee4231412bd1097c7797562ee9c74937232687a8447d8ba4e9ce90909f96e84635aa89ad6a9647e7090f98f5f832f636c630ab8b8fabdc8e0d10fde5d539918bc9b9a1b04d9323e20f621f378b70b586d8579334e01e32fe504520b9c87eeac5dd0062fb8c6c87ef2eabd3346101f29866ede16013a84c0bdadc2d614147f5b3235a778e90d737954aa4ce6461428490f88bb01ab13c97572b62b0609ae47fd74386731ebcd98d5b62909f70e2fcd99de1f59dc0cdc60d735d99ddbd66b86ace5d358588ef05f9ab6ead9e668bf7789ac3665062681e6768776d7768a49922fdde1d9b7562ee9a0877882a8d69c27e273a2647567c4188f631b3ee3b06ba04c7af8be91a8f0756d,
0x1f1de5d56fbb3f1399193962392e3d1e171491410804244fab8f51703823b61320f31341e27c74b38b130f3b83d05d8ed04cc425bcbaa6acc3f10de750ea0b236b2cd57148aedf1d962212f8fc7497579ea0ccd5b4b22ac84884b79756271d0ade72c591a42516199096fdf31ebcd99d9de5d57466ce850612d0baa3f0f148aec425a5b3be369400af7d7e2425f1d704b10ccc31b3b42e153d4425bcbaa51ab8b8aa344b7866d993e8996ce764fb15d91f149f1dd56fc2a5d5ab1951ac9b39ad0bc9ad9ae864b797562edf81c9b356e7b9e4c04283f44335091ae1ad48c9fc7775087307a621097c11ce9002fc4e7498143859641d15597b4c4bfbdb1b2d64211411044962a117fb2e83245fa8d47c5897fbcbaaff8700c24243253d9e22be0fa0c96f2eab2d30cddbcb22cf4c04cef6b58504410591a0f82743a0421fae751fde5,
0x1cbabf1a12b3b09cc895e55c0217b3f11d22fe315b836c9eee2700b7536967de5d535a37a6105cda96e261247144749bcbaa60c19cdc343df1991bd6e863f2d035ade5d51e6788615fc62fa0c6d472bcde5d51e68d69b05de81449458cf8b6d9990f36f2eab2d30cda1365716f7c6643cdbc1b5cdabe3a57819a8b4bd13efdc834e4050995ef2d9eae80a81037b3eb164024fd35759f797562edfb3b314de565f9d676d98de74ef8b5f0e7cac85ff38f3382459ad4281f31fb1ce0cd37463022ff797562edf764d68e6464d098e4b8f4785c524201702b7eb50637a2bcd6b79755d19866ede6043d51484fefe07ed51e6cc72c57c2e1be2121a66b5bcbaa5c0c337eb42234cdf0da8af1eadd58bb7dab2822ead5c730724d6523938226b42c033e42275879b797562edf192f8c281fb06e7367839d43a83569346d0966306,
0xa169b919b27ca7a61a857a85d7f35c3b2718d35a3347707a6336a8bd13db74aaf5bcbaabfa9d309da407d2c6d2b843c6b9aa398051ef29cb9e50b50873cc6b79755ab28220a9866edf676c88503f60dce6cdcf1cc81734f83268da0d81116c4758ab330a062d9c01d47a4af379684a19acfcf73c35c2bc91ab2f67ca8047a631adddd270530cff869de6af466d1fd9f7975598986df22f94350e14bf8c5658d96e087a10a8e0ba6118d2130598d6f2eac8843c30abc31b05decea1c2b4d7198b79754af2849e20d71877774c8acbe640f32d31b02f7b57c5bae4cc340215e6f2ea95e5091e23c430dee46313a87cc73e5788040b9be8782bcde5d5616365b8a0c34cf134d70e9379644b918b27f0af379756cec337bbc45d2a28e787706fd23339a68384f95e5597b4513d30c65598dacfa3d9014f885edbcbab06103cc301caf9c92bcd,
0x4f70f342806e72e7936dcf730a1a1e6de5d531aa12619b7187e8730662508917a67ca3c41e67341a8e7ded5e0ec9edbf37121e6d764798f117f809da0f36d0610e4184ceafce69ad99421cf662662de539a1073ce7b986f2eaa8d5ea6dcc09f57dd95848b9a43d43b29a4d03973d33e53b738c7a5c637975677214185e99f29d985c02e20e5cedde93b483e2b18d96e30f779a66118b33cefb9a6f2ead0d30c8cd93d33e542e011a8b3dc41cb8f60f7bd276907c5631b2dc1a6505188efce61bcbaae04bfc46141f29e9985688ed1d985cd709f80ccf2dc4f6e5dbcbaac33676507afeb70e207bc504e21bcbaae311b2c42be9ba8bbd1e73c00fd25a59fbcbaa768a70c30790e31b38c6f286e7336d434af5bcbab425564b9b80431a7185088d67a6720a10510704917ca1a857a85d7f35c3b231ade5d5e7b314d9d948afef94e14e41bcbaaa384e2be,
0x28487b20c97c7a68a295418b1b10e47810f19c5e7bcbab3846b8c2fc4c6c4c8317c41ec7b07bd7881e47c417e80c3ca1ee734e21ef79754e925f186def4c350017fcbcc62c6c438fb91e066c6711f90632f53cc892e02c83379755fb8f6984a10a00f82aef3910c5636bdde7bcbaafb8c336c6d7bc53627e4a1d509968f8379756708d71858daf6319be3a4d7dc8f02f635cde5d59ee9b74e2d2e7b9e3e67650a0bf9d22844a44885c3c1696f2eaa954d9cc8c284d93d33e542e011a82d23b27cd7f9488780b2d2d3c48505fcd71d98fc3b4a8c066e0b4b79682146a553dc7322e9d0a0ec95b4d93d33e542e011a8b3dc40f117f3b4f4cd44d51e71f00fd0fd693c97572b62b02bc7a67ca85c02350788bf9ae1da7a60279c7c11583f45a456dbcbab1bd1447bcc36f426f4cbef6c16340970789b3b93410ec579bcbaa56d36c13b20cd7f8de2b6de52bc,
0xa126cc81c619b31a42441827d8b068244799e99f2a17008d465795ecd913c965785603cda6ec6f1078d06f2eab973d33e55bcf79dbbd2ea4f6c1634097195e9402bd59f7975586ded943cc3f4500fd10a05a54250cd79a961723ebcff8a8859c7b9c2a8c8cdb26f98d8af5fe3c8637d75b31ab1e99f2a4f2cf95d0929643c45105d46641fcacfbcbaabf8c5858d96e0870d320cab9b83a4caf79755f551061f8e563dce14de544db18da6f8af5fc638f27d779755e99f29872b5fc62c6cb704386990655cdc1d2657b21d00866c7011fd47fe419b0f0fdc1720475195ef2eae56c23dce14de3f11b62dc31b3ea57cc21a706133c3199c225f5d52c7ca7a61a820c28670a7eeab8b284cad06a6395ef2eaafe316120c6365b821ce09d255c0219b1b6684af18c833643a0c23f1552a2749bca72e78a55cf280de5d5dde22e9619b73c3b885091,
0x7b657833478478611f2bde5d57d5866ede7cd425671ed0920aa3586a08332bb3e9694f728450918d3d33eb58c5b9015f0d46f2839c94021020c13e3dee573843dc8dd26f03f5cfcaf79755e99f29866c6a00240c3f595c456b32bde5d5e7b0cdb152d65ee46318787ee3da0b4cc818ea16537787e7265aa868a1d5c881b79644b91fa8833794f587b911ef797568487e9441866d061092624f9721b05e6f4cf9595b1b2dc10e4f641933c3f5bcbaa3d93230c8df118d96e07b27ba0cbcf5d394b1440b907e87b9c2a8c8cdb26f8af5fc639ae1fade5d58507a67ca619b1a885f2b6365b85ac842c18fd08eefcfdc670bfd5c781d20fd6f2eaec679d6f290f4a611d4058fd68d40061718c8cf632bde5d5a1251d0430d9dd91fa9eecaca2244798ad9e99f2a17008d41e22fe76901f4b1b4d44ae10f59f79755866d6b0eca0f1fade5d5,
0x6a94038f13730d0b3162cb2d955d0eed419e6e4ddb79d0c1406f2eab8f3164db30d5ad92923b553c9bb60109fc39b30c657de7babcb845b21ccacdcf0b6859346c06c474c3301a8de5d5e5ca36f3ec6ca05db61d76c86d69346d01a871e51b601b57c5b12e211748bce85af53345e70e99ab8b8643082ded6c23bcbab03009b7ccc1f91b26b779ef2944818b6fec759331079b24d250f248b4542c1118cc32ae11de5d533461ab8b57862cc3af261840dbcbaafd16f1a87481fa04bfb1f94cc6b7339b20d46f2eac5519a30b66559a149e3163c41e5f328f4b99830e364d6c7eb47b0496dfd9baa6606a07e9e22ac7b0c91719bf86a35fd07914c1e41bf87eb797572bb79b57c6e26c4f247e4decde8dd864d62a38bb99c8325e5e916c1e509b97f91c1a8de5d533461ab57862cc3af2318f7bcbabcf619bb79d91dd2ff7b7ee97427c4bc3c8712,
0x14486a37975422c3376f4b44b61fe4dc772f6423bcbaa4f89fb0dbd2f07f9dc823bcb22511a8c3e84baf62c5b2ab25b144c422e3ca3a1676a2be55a75d896cc31048afebf797579728c0817b1b05bc22af084c6606691f05e6ba15b051218d7fe7dee1a0ae9ef2110c392f2671f486252008ef2eaf2e510496dfd9b318b0d8022824a5d331ebb8d8a8e2ede926714d1e50afe7cc72142fe7ac8e047794a20793ec515717d7abc21361d7918cc31fa1d951f5fbca512dbfb3162cd3991d62984cc01fd7dc496947079b94d215f248619d7ec1928e2ec96b7947f2886ee64e79110b3136c5b42f3fe2af04dca10d1c3ef362c596aba1ccc1491efa8e19a9d1ad2ff87ecc72ff0d1879ad3163a340216861f0fde5d5280598aae3dec24d985ec8af9490de96c87d9ef9767927c7ae33830e1f499e500980968988d316293f30fc3f6011e822c33280de5,
0x560c580793e6cd712bd06a672872e2dde92d5e6c584fc0603bcbaad9957671f2617ec8040de8596caf3c3e0f3d43b499825ade5d570efbd866d8b10896caadd7c3caf8d6ac433bcf79755d99b659897d854409baa2af0c6cf2d078f96f2eac6b415284308f32bc0f906ee792ff3e6623c149206a8e3cdbcbaac284c0b8f90f6a24e8d1f8f96f2eab8173d866ede764774bfdedfba5221a25d22509f0c392f2671f486257e1f2de5048f355b1613e3e41bb9e4bfcf9983663c0b8afe8387a83cdbcbab019be79d92fefdcd28f96f2ea9b330dc5681069071e82f380b1b40779755b32cf008c36f5b2c3dfb9a50ddcf25f524e7ccc3914e640d26327e3e4f5c3cdbcbab2396f19879c4c64ba695a5d80afe76987ef2eaf2e731b93b0a134b02bc02e350a3e7c152841d92ff0d0fdd2904f8978974438508afc351babcb9b50f3044cd0cc18335,
0x15717cf366764af30cc399f31b404b787bd00666adefcd6690d10b0a0f9dc9e835e7ee7ae20258d30b77ae64a612493b93493d8bfc07797579761b7b6575fbb6c8809cc9e458fb0176d86d69346d0334342ab8bc3a646a0d60da8dba8787cfe20aa0c26730eddef2eadc6d7b79fc3a715e618351bcbab01611a871e51b600f306f672fc9a4cc3623ac55bd93d629251e0f63680ef2eae5722cc36f2792eaff13ec2b062c5e5e80c317f75aa50f36f2eaba750b5bcfe296351bcbabcbc155be02e9c7f017bde33bec52cfc8db26618b01387cbf561b9984cb45e407797579780e561bd9b9e4bf268d81330da0d8905d56660f64f58a49031475fcc1a37a03bcbab22cc36ff8a881f602edb06d4dad719343f86d0a1e378818d917f04d44f032bde5d5e7b0cddbdcf0ee8fb2f6db1304dad95c9a3684077968486a0799463e4ec86f012792eafbb,
0x1236788de6763f86747d81ec7bde5d58329bab3301f4de5d5e5e84a359428f5986deaf0fdd0d0351cf73c3ba4269193e47825e25d4880d46f2eafc587af81a80491ad90d46d5e1cb418b1d18a03afde5d5e5e44a3011f21e687edf054d95d79eb5092854332bc3f70d421302e4f83da5e0fd73ceeaf72393e7dcb12168fcac9fe07d2f7a6b4e8ca243f5bcbabbbc466cee07cb5c7a5ed81438f36f29443773c7326cc598b3cdb36073e2285a1fe32f50a3d67ee8681a87b28047be62c5b2919c04044e61ea9fbba1e87ea351b57872d074c62c9a9400d46f2eab613574d99850fbcbaa3f945b22dfd79f63ae0bb6c36b49a3684bcd08cd20aa3c28774ba70fd75fbcbaa51ebdf6909adedb03db6b36736850fbca3fb9e39959b602164d1b11d30cc3afd7ea87f794a2fec5b919d640779757979ee61b7eecf9a8490924e0942227c0f62859e418,
0x3385fd1337d95a872ffbcbaa0be84bd9f02de564575000bb5fc635133836e38277e77c4fcf527c19a3d09cc6b07b22667e61619ad62023c23a4f61ef79755ef21a1fbade67097499e57bcbabcb9cc9fe3d7a8919a1984d7afdab8bc3a8b1862f3d7ef2ea8f930dbc7b04e7f2f89b573672c92d94f240212f3fde5d582a61cae84a359428f59fb9a50ddcf39f9ffc479aafaf5769226367a091b2d3f21ea4e64e32bf2ef9fef2eab817c684a01281186dec58b646b52337a77081a05d31a79944a0820a079b79755fb1866edf5716845244facf404fb2d2001a210167e984a24584520b18fb1e367fbcbabcbb0dbcf99b286a1b21d3b2b73c8c89185ff2bd6c0e7e5795ef2eadbcfc8fe2671a8de5d5e5dab32b611ec37b39346d06c4832ab7b2318a3b1b1830c6471bd03195ef2eaf2e3cc3e90fb0dbe0a99a06a22199b99b1cf0ee0ee8fb24597f,
0xbab2a36719b5eeef449675ef4c19e82f7240a210acebbdf1805ef79754975794c51e86e87a9b2ec85879a189994865ef797551fb5b79cb5475c10b22c49f0b0e0db5ddf797577f1aaa586de6b0c95ff776acba9cb3573591cc1c93676d4e266c6d121124059d215fb5ff4d51d9358dd96455ba4bb2771f29e99fb9d6847772278ddf6821d9dd96455ccf3a4bb20f9dc3b48a238affa4f25d5cb8377b57169931074ef2eac0e30cdd9f76d597bcfce64f2f74d0946b2132bc21231702ebfe7fbcbabcbc6dfa184f98fb2459b61b5a4d1b40cd0d0aae3c2a3060dd4e974e86c74ebdd4bdb028797ef2eac6dfa186a30093c4bfc7d9d1b3b7774b3b2c9ae33d3bf43433e13e25e25d42e43cff8019541ac1ec8999f98597fdebf9ebfaffb5717878f018e46bcc0154779757979e28d99840233a3674d63efc4ceccf4cf8334fb90615159,
0xd5bddd586dfb56ce39a3369cc7d15d98d897899196841240d36dd7a0187920a1b7bcbabcbddf0d0c36f7b281a66891b351c40fa6bd013e5e539ec5b2a45542a3664fa42c3b3b547c773673d80671bc3def2ea8cd30dbe378fb32bde5d53991b3cb130e5633539d5c5b2a42a3b23cdbf8d5523d9ac170326511d2b2c6d07d9f79755f69866d5e10990901736a089333b40f40f36efe35548f66b0c91ef5f9a78a1e9b3a27273de5d5e5e36e9d5716ca9154c30a8d98ecba4c40a723d7a9a14a23f7107a36ce8164ba57e47c2e0128e3dc1ef79755866ede7cc7d87f00bc8b5c4da866b6a395e57b1550a0c5cd98bfe57bcbab27a8c2830cdaffbbd044524503b2717042c887ab1279993acaeae666d77b1b3fd12f2c42c531f67de5d5ebd858da0f3b438c512b642471dc39672b6f94f4d0b8ff3b21e675fb7bdde1622f77d854,
0x74a62635804cec9fc1a8f1e58913859cd15411159af3423446efbcbab5716ca8eb0c3370a8f9bb32fed7d3148844aed2cce927eeeef56e671eaf5abf4e63bf1021ea9f9e72ffbcbab95b0b6ea2bfeef34d149140715762c827cca5de66cdbd04dedb63d8cc38231413e3d835809bd919c2edb7a4d0dfced03d9bcbaac2c6caed0792ced1d086b37975797babdd44d85b39b018da733366c2422bbebf449993e116716851f3704cc607d0dbad7266b88666c91bceb93220e0fb1e341413427226f0cc4369d43d83584a84a04b04b89fc331bca530534b0c3eda6982fc13021f4dab8b6548547647b7a08a40cd1ed9c3def2eac5bb2c336aec84499749a21a74704cb807a3d6ed06d44cc3debbf34a09eba72a77f1aba52141ac1a77bde5d5e5c7bb7b6dd962870427ec546b6a8f70653897db398e267176c8819ca826664c808510d10b50bcdbde5,
0xf5e5f59a176cd4f74a38a35b538ef2ea8ff3a92fd6f5fd9a19a96f2470f55ff797579733231861a3bac9ec6c5a0f851391c131662ffbca3f9443797bd42fed5975a1daba4d1b02cce88e2851aefe8252fde51fdf37b86c042826e98bfb343613373362ffbcbaaa6d368f3306c204f79756add3185b091ea91149875765ff4b6779ce3565d5aba4d2cce37b97ef2eab6e5efd5376fcadb2837b36c8934baa3df38a06c07586c46def2eaccec3376f0dd7f33004d9a1ab2ea7166a97ba72a77f3886267c89193df1a798ce25faa6cea9b504f658a676acbab5736719a4cfaeceef57163cca9dfcb815d251267d53633447b676efbcbaadb619bb786fbbd99f349a3655d51ed90f9c503603ac36236f57fddce32fa923a113f77de5d507badbe4d1b3915b60c18bca626ac19bdf66e66471de5d574e548d6f71556f,
0x356cec36f6dcbe272c533c3e7d8f400bb6c3aedac6d5268da08fbace91a119a2b6116def2ea96cefb7c4d7f39cbdb221c6ae2f978a4d6d1ed9d13de51fca2ecabb211265d26546893b9cbf2faf40ec867adef2eabb2c50a5cc3376f27c7b2c5089048e3716ce0ce37b5b05d0a249397636576259683a11b23204ab1c3af2e010d4141e13ca3ad1c77975566331866edfb53326685db3528e1c441fadef2eaa3e13a271855d8d5a37a3310a39738ef2ea8fe518aa2fede7cc7d8f411bcebb6c1f97c5b5a4d11f3a51991404fddabb6b7cb9b82b655cdfcb882fc4ec9b0bfef2ea946152eb6f6546ce934324b189b6b1f636c44f797547f28dee73b7a112095af71388666640bc6f3ad0a17f64489eecd91f0a27bcbaa69baf154c80c2d992b9fb1c4ecae0ae8daa26c6dcb9331321e34140cc0cb4369ad13de5d59b4de4e617e198d77e91c,
0xde5d53189b47eea9555d7794c3f3eea9500bfbaa5399fde5298e1de5d570268c619b8aa6cc93c98a9f42ff3f9d9d5b2db6be1cf95979c5f899c4d10cf19a2f61bc4131348e1710b0f9d129433523eeacd855ccdd878a45766bde5d591baa30cddbfd3b54223e68a491ef2eab565d5866edecd4d5c71067123b92c091ef2eabaa4ded5f366af4b363377ae290f515d3d3bcbab154c36f6cc3ec2fdf7909a1702c13c79d4313545a2bd6bf9a51b81321342e15ef6379e815d0e3bcbaa731b91cad866df7a5e670664e2ccd1737566a2c038891c4f62d951ae1525eecc9ea2bfc5244d5b2e0506f5cbf5e99f2a17009ef1ee10c2ffbcbaaecc5bed30cddbd099090177a08de37c36a3105971489845bda5ec6db547c1f048fdcdd4d2b773794bf47a0999da227bcbab2f618e05b483e5fa3d03dcb952fde5,
0xfb095379754faade4a1bcbaa7d16f23cde5d5619bb79f31136f2eacddbd9921ede5d59bb79f110d6f2ea9df3090c6f2eab0cd9de10b6f2eab0cd9dd5e7bcbaa77136425bcbaa76d37faef2ea9d94da67bcbaa7613640dbcbaa75cc2409bcbaa758c2405bcbaa754c23fdbcbaaf9cd8fb6f2ea9cd5bc7bb7975586de7303d9bcbaa72d6f1e6de5d5394b78d66f2ea9c95be17de5d5390b78f7bcbaac36f38e196de5d538cb7e57bcbaa7156f69779755866ede7102fdbcbab376f38693ef2eacddbce1013bcbaa684c3cbef2eab0cddea5bde5d5619b33e42ef2ea99e4dc6f79754cea6e67de5d53329b08ef2ea9984dc1fbcbaa65cc3b5de5d5b0d85b3bcbaa650c33bde5d52966cebbcbaa63937e9,
0x2571886f2eaa564d9876f2eaf0b3660dbcbaa94d36601bcbaa948c25edbcbaa944c25d9bcbaa93cc25c1bcbaa92d365a5bcbaa929365a1bcbaa9253659dbcbaa9156f2ccde5d561b7a441616f2eaa435bcb0379755212de57dbcbaa9056f2bcde5d5480b795d6f2eab0dbd1f8ae3797551f2de56dbcbaa8f56f2b2de5d5619bb7a3c1586f2eacddbd1d8abb797566ede8e861ef2eaa133094e6f2eab0cda1214d6f2eab0cda111486f2eaa104d9476f2eaa0f4d9446f2eaa0c4d9436f2eaa0b4d9426f2eaa0a309406f2eaa09309ebbcbaa81cc24f9bcbaa80d364edbcbaa80936b1ef2eaa004d9376f2ea9fc5bc98b7975586de7ec4c1bcbaa7e96f25ede5d53f2b792e6f2ea9f85bc96b79754fbade4b1bcbaac36f,
0xaf8c2735bcbaaaf0c2731bcbaaaecc272dbcbaaae4c2729bcbaac336adc725bcbaaad936721bcbaaad53671dbcbaaad136719bcbaaac936715bcbaa0ac2711bcbaaaad3670dbcbaaaa4c2709bcbaa52c26f9bcbaaa98c26f5bcbaaa8cc26f1bcbaac336a886ddbcbaaa85366d9bcbaaa81366d5bcbaaa7d366d1bcbaaa79366cdbcbaaa69366c9bcbaaa64c26c5bcbaaa4d366c1bcbaac3369d06bdbcbaa9cd366b9bcbaa9b9366b1bcbaa9b4c26adbcbaa9a1366a9bcbaa99936695bcbaa98d6f344de5d54c4b79a16f2eaa615bef5de5d54c0b799f6f2eaa5f5bccf37975586de978671bcbaa9756f332de5d54b8b79986f2eab0cddbd2d8cbb797566ede968655bcbab376f4b2326de5d54b06131ade5d5619b,
0x105b7975585ade829bcbab376f614412de5d560c6140ede5d560a613f8de5d5608613f2de5d5619b6043f0de5d5e1cd9f76f2eaaff4d9f66f2eaafe30b33bcbabf3367c1bcbaac36f5e83dede5d55e6b79ee6f2eaaf25bcf6b7975578ade7b1bcbaabc16f3d6de5d521b7ec7bcbaa836f3d0de5d59bb7aed1e76f2eaaec309e66f2eaaea309e56f2eaae9309e46f2eaae8309e36f2eaae74d9e26f2eaae64d9e16f2eaae44d9e06f2eaadf5bcefb797566edeb78771bcbaab70c276dbcbaab68c2769bcbaab64c2765bcbaab5cc2761bcbaac336b5875dbcbaab5536759bcbaab5136755bcbaab4d36751bcbaab4937c7ef2eaacf4d9d26f2eaace309d16f2eaac85be5fde5d558eb7be7bcbaab196f39cde5d5,
0x5244e4bac99cc29326f2ea9320f44da6426626708eaaef2eaaab6f3244a46742bb3b41ec5ccf0c19a9f57fc670bc2ba32e8d1ef2eab5b6635855c5b2a4ddbd001ae21c9f49961a41ae96acc084dc2aabc1b5d0cfd17cb93075aac648c0888b595790c10ba977d8ab31724905aabbcbaa4a7d9365f8c547786ed0f85770cc3aaaaaec594c65f9baae04e7043c4fbbfdcc8b17552fc1c632d14914052155490557599a37e174ba8b59b72d6de5d56944a49bb7b4b55c5b4c43945e7f48016ba006f2ea9891925be2e99d1b419d9b599e1b68f41b7129364f22a925b79755be2de915ad90d8c90dbcbaad516f484de5d569ab7a3f6b5b4823b6f2eab3e5bd0a379755992de84dbcbaaca16f424de5d5646b7a116f2eab1b30a106f2eab154da0f6f2eab1130a0e6f2eab0e5bd06b7975586ade831bcbaac316f
]

private def stream6_1 : List Nat := [
0xd3fae8aa54409ec2c5c0fc0fc6aaaf4c3f04e43f1a709ffbbd85d400292c51f84ca4c86147e3534933985400d1b28dd7c8ddb755a91930952107c0ae594c5c5317b2ee18e9872334264322d11d028cd19e19d19d8b2b47c1c0197192a4519399510922e18e11da2e80da599498f91f97a9a707c379757431fb0caf2a97febf264de5d511cfea2e2ded308ecd2c3e1b184d6023ee8e553242642b98913e9f174f9c238d5531147f4a305191fbd34666452aef2eaa884dfac2a8058a518f4d199911bb4d63f21c2ca4001f04c84cc11c47de5d54d44149bb788e46cc28801a9c499c3e06edb0e0ffc99c645a4d03c869499099c239466f2ea9be41ec5d37351aa1ffd570837a621c8cd759c70a3137099349a09b0d613808320f6ae2e1ba1ca2b0992555af0502a7f5182d63229442bcabb11c4ddc96dcba8c8b50d6db93192ea55edfd8b82cff9557a6,
0x3551062ef59de80c81082d3b43043204ac321b7d91a62a4d9a9906949f92b68f21341332640f26f2ea83a8d5be4c0968f8acc961b41bc07d1bb094b6ae2d9518b09223724a3fa26eb5ee2a346e9818df753d137224ad25e120923595a4506379c6e4f94dc0fc4374982f931711946e4687795d46fbcbaacc16f426e17155f2a95931921929919c00c518e00d8f99087e3794e64479b962386e2807a22df4a1c96b179b9437a588c51578be1c87a3797549462d59372ad8b803503251914377af1792ecb93ea350e533c700a92593219b1397ed765795e88aafe1b5445827502aa2a435063d1c8920a889491c1031d786f4928930958d30ab18f46e4721b086f47e0aec5c4e4e18a9ab3765167d25aa8c4a21afeb8f41362701e51ac149436badebefaef4debee2adb2ef825b86be949465061c71048d7f5c511123d7d630fff05765b8829a66907cd577ff272,
0x3b153f49b127128333376d8cc9a1e98d434de98b0cdac5c01928d30b722f25d9724827d469b9296dc4a386115f96e6b264371a66a5244240219b69fd2ae2056a5b7e8d8b501552f33f9bf16e3522421653551debec4d85b9bca3f93f26106cacc4f3bcc60ab17d89b0b73797546f88c1866ede8f03a88c88c48bc2d4559a364448be4555ad6d1cd3c3d8628318a063f795ac37a71905bb4734f18918a558c86b58c808e699a39a7a280c506437975637b78c83140c47b2f38dc2a26a663e1ba4c2c6aea20c5c625009eb0a9df1744ecc58eb97936847e8ac61b56da34de61b709b0ae98188c88744e190d6a46a03126384768ba0369663e47e69c73a482470a831fbcbaa7f4be4c36fd4b6fd123222437e48226c15044848e4a20fca8b7947f28c5e4bb2e490700c58dd4d792e1387b0ee894a372c49b0c4a2e87924c06418ba340643496b6321a05c8e90a87937947f1e4,
0x30cddbe632304781dc46043ebef9fbcbaad2c399a4f24d0ee4764688c057ed4bbc91121c4474c20f25bca9942678a4ef2b5e3c5029b31645bea52f7f63069483ae4b4835e538795e24a3745ad7cb7b93ac788e9f140c59498a48b8ddb91b8a22e00c9469857a065798c3934fd3fa24a2bf6ae210c51b2e707988aa5caf1ba447797558a0b126e2f27d5e211468c6296bb51ca4ef2ea8fe5118b561dd5be9f5716ca8d611bcdc2a631648a4f9525cda210c51f522618e11da2e98c17887e00da587026363e47e2ce69ca7ec25c01a81928d30aa8fe9028eedbf45799ff7f89862e279de752ac26c5f6a4ec613522421df79755acb707fb792e9f62e00e70c95260699124d30d2cd20630cd0cd8cdcce0ce515c365bcd4a91d4fde5d51fca3493bc45290c48cda300c90d6adf2650e90ad1754f79851062ef5854ef3fc37623098d1e07706f10f9108af1e0,
0x18e22e8e080dba89b18fb923c8805aae1f62f25c948792c62e8c4b93bcbaa2751062c8b8b7857a28ed1758abc8d2c3b08fc91cd3987d190a7adda79b807b1b3a4d1a8a1806264925557169962c85cdfe2a15c29fad74f2bb172eda39a487b1a5063bfc5031653f79755af1c4737c96ac18de652bbab8b654c3c5631632c4af3ea52f7f660630694426690e169373e7ad6d740a5f25e6632302224304a61cc51915177bcbaa5c45bd36bcf6c8a08d90f1298782131462ece7eb6fd1e7b265aec94a38610e0177af31d460573b9ef2eaa052f95bd7998c8c0889788c010b85ab9fa5f87d949de5d56533483e6d9d26acd0c167663066c0edf5192c58705a16eaa4aed9b99c19ca2bb792222243ee49a2365deaa46aab8bb83ca3dc7aa8563d977bcbab1792f376fa4e6ea28ec5d1e7b3733833945754bbcba688149de5d51abff9e57c46ef9f0,
0x33833945754a445bca475cf79755d7916b79de7d0cb9a65e4c611fd276e6c586f563573147ce3cc2e5cf7975546a25a6edf17c7f13e210eae00cd0c94cd8698cdcce0ce515c44444836c88d73de56b93468e69e6e06ce6a21ec18b5e990de9ece2124c3d28af24cfd1ec9561e302ac96f3d0e919dc9548d4b78b50974cef27ef0a98657c97374e4e8c72b55fe4e98a31615c0fdfd5c22a179ab8c787d86e9e3cc23e5e1d32d5831e4cab630ddebc5ecb93f33ca348204e5260174fd8a062c1e870e70c8b51a3708bd33ad5831d1d8b80350325191727797543707a7c3b865bc9239366f54da13f97955c586712dc1279f114aefdce2e1f40f8a451018d5ef386e8dc2a2e4ef2eab165beac97141170318babce3730f264a20154dfa38ab6c8044ed3d9461c04bc4ed1360049319b0d2670ec0c12471762760a061f70f101171114c9,
0x450a11bc2b29285802962402464f8146d43c4424af1f7975495bec5d3657b9bfc627758ec58a984f81ea204fabc421d546a1b982b51461be1b22304781d41481c2abcbc9799fd178ff9b7b9ea282290a40a46946823975714688251a2285a95c2fa0a02843f9fd1a0ff9b7146d48e49017454c541140ae075051b48906d9118a3bcbaa17564b5109b804738fbfa2154063fcb175e1831c7f2282b81dc508de22e22c0f032f71e3ef2eaa48247308ba2a693c8b43b83fef2eacc64604b376f478c71dc8fcbc89765d0f9181438fbcbaac610e062d36378c3c9f94126563e91115e17a56c5703c0cba92091c3acefef2eacc6460444c3376f478a0c77118255d48e4a02ec50cf7b52ef291c57ec524503163ff5ad2e6278962c48bb9ed5e5b1468dc22f13ef2ea8c5ab1ac26edf79dcc96a2149e885501a0502b3bcfa1972ee66866c,
0x6c0dc9ab1ac06c89777b165c74bb2f69f2f81b2dafad4b786c35b7a5c92802d584bbbc751ac18b2965f43c48688d00d9274dc8df94507890ca8323406e0e115003bcbab31d96c3367743122c37224a5ad7d0facbd2b82b02c2ede1bdb18babc671624600c6f398cac0f38770609d77bfa29b9e811422121f0f012f5f83c190d514c0d2f5f5a9c687ccbc76305bcbab17dfd52357fcdb160c6ac967786f9319587eec63387721d1e2158c92ecba1f2302845ab4b506f31d0f8782bf07919d87438c9765d0fa3b78ef2ea8a33c7f6eba7d4516b5fabd0fa3295ea67008208bd41c9315214c2c23081277ef54731c782afdd5a3d3f1e85404984892506a4691418d827d53fbaaa11bc6fc7a11412612223d27d14f3af62f25d978ed0f92bd4fd345ea0c1b3082e875fee269451472332922944f4fde87ea145e8ef7ef0aa8e57e891e095ec7,
0x47c39d17f656f36775631757cdcb11452bfa9c08770951ec67b2f16d41c6942630730912145f7d96de9724a194af507ece8d821a6aa3396f0df45fecea6e15e883fd2d8c58ee0c516a5c7811e0434c7140e9759725d0f90b942315b1b9712247806c31d0d0503a5d23a1683cc7390d0f42be3601dbae5b4c606783fa3554efeff6962c18d592ff76319c3b90e8f123a1cc2323cc5a17d0ad8701d70a8fc22107e3785a84bb2e6a05b470067b1803ea455ff4bfbd4f24eef64628f2ba521c78a62424e24c34ee9749a8a29e987e353c93c13bbd91e8d27826872cccf54503b84a5fa1d61c0d8747885632cb92e8c087ca178ec020a37eda47308c86fa624bc5b16f1e7f7a88c86c1f8df696f9737c9a8c58c2280dec5935d8decb0af45372e2abd123c028036086965ef2eab2e4bc5f6f2142e6e4a0db88c2237de5d5b2dbf368e8dc8dc449,
0x88a48e27b1c1e68fe30352251463e448f026e8788852bce9d97bcbab181114c362e00c94699124dbf44df9af55237a77c3f50a244d7755acaedf6449afec8c08885a86421b6b4694b2da43f7bfba946c89188718e11d80da519037f1ab16447f7a46848157182cdd45352b521c21cd24298c9022f5ab5a1b90d48906f89035534bb5a12145ea3977d7e898b6242da58ced2c59bc92369253561123581211222910f122a2291f6485b77c5a17c1226d2c67694466fc90b48fa638bd6a6e4d58448d60879718f012068cf4b88b1611f6a6e15e890e4c716e9a2121f0f012f7191a697155f5fa2657a63d1ce3cf1d1089774cb788734bb0b80bd9531b2d6b86ff6d28d68d21d2c5c60a838dc6c893fbdb18babc670ee0c10c16c56dc4d04dc8d0db1d07a3806e4d58d60364398365a4bbbd8b2e3a58e66d7c6c3636e26e41c0de5d5168154f3,
0xde5d56b1cec0dbfa2d304969625da4087d28a9e62a8b419fece07490a2489f4719d452974df03b471bc5221e0434442f4e97dc08774b9ff66fbcbaa4611b9b1b0cd9dd57c97d54626e973de5d50ba94889b7a22a6edec5892091c48c4906f70c54c540dd0969ab1ba1796b06e62f444444e6e2afda98876a44946a01c885c33a9aedcff7260d6935230222190652a0e1b424cde301c01928d3193bf7bcbaa3214b89288ab7c6ed4c339ba35235635035866f1085f4a283c09bf4b8e3799bed1c78b3788c4348deac782e3cdf4643a2dbd1b92697b11436535b2c5a873ba52426dcdf9baa9649957cdd4526ba498be579472bf24cd1cea0c73b69633b162082d812dbc1451bb22c20e297bcbab1251156f6a619da91a80c50c5aaddf508a021921a32e3c1719216f2ea93d8e06f28f0a1115376f0349048e51463e54d042b75d0185ab491aa521c,
0x52f75496c6afb58cab0ddf33dd89a73128fde9696476c4ef2eaad6be87dbd46886ae7991d28821605597de5d56dfa3a96137e9ab5e5d85ec6f4aa43ad35de5d57fb0dbc626f4aa5564b77e3f5107388042284dfa27f84eceb97912ecba041c066781bed160769223d3d4d2b4f24eee6499a5e23fd26a28a9dac0e85d4a444c5892091c490a98ba0a837e8988a015d1f622a4c1ad2cdb40f3470b22224662c37a248189ba1e779756e76fa3cd6249a98676a46a07086cbbea114022c43443237c3cd929007e877d1f79755b7e8b09bf35e6f4aa4ef87ea11404689aef2ea97617b1585bd53156a5c4935335235038436475a8fbcbab35b9b0cddbf025d88f05ec2ac2b8a9d2e249a98676a46a0b2e2111da8e7969652251447e44a6ed388843b039118c6750b879d3163141d6b2f79755adb742a1e4b7af2d0cd30c58d04d2c3ad15b4822b4b,
0x4737fb0de9cf34762e8fe372e6774ff189e763fa5dfed5831bcf52bcd592dce20114409d9370abaeb5a58ee629df3db7d169172138ff7bf54caf1bfa5d85605ec2e8a98ae22d2d747807711091708a297baadf62c24803d4409f5775c86e60af51ff1144fe5e4888d60d7cd6cd78bcef2ea83b6fa9e8dbcdf94409e4babbae3164375c49211d0ac0551d4446d4e99647089171db36b4c4b6852edbb1f74752066fca20c70d792dd72f366866ca5f7975696c3376fa5d2891e12205405d15315cb89fe31613b5ae4b45a51075e97d24844c9fd79408b8ef2ea8e74dad4ff09dae36ba8d52e8a98e19f4be9240566e0a20d584f6b05582f25e56ba9b8561997945857bcbab5f65d866ede4b48088f0910698ab0f252f797559ba6edf15cce0ce589d8fe9735b1c4b84365972ec2f61d68ff7975625946984969bc5ea986e031,
0x193195b41928ca1c02bfb578ce51434f73775f5370aadb62876c91c845846a05c762d37d28ce6df58b8afa365e3f86cf306cfbb99865782b9dbbaea204fab89d46a1b86317a2430adbd2f73de5d54dc2bd196c5b69b51ac5b18ce6582c7d0afa302021a6ebe95b1606a597d06cfb448b5f79757b723a9bb7a3a6a7797546f8ffa6ede465c14742bc3861c6a5f5976b4880b9b9c3e728858c67055489460f6a0b0782e7bcbab5713cddbd469ab22fe0b581771f15ceab8b73de5d523030ede578289dba3e47fa44552a4868dad23f792e8a8855c4e36ca3444917a282290e7a3de5d55eab7b5335235047ee70f9ca20e9c6726e15916442440c53ea3e0de50f1c8b4e3fd27d5c4e62ca34d5917daed605dc7c038d1fefedc39370af4546832e9c6722048e43ef28cca315fd1ea8809eae36c4490dca3488d17fef79757464ab7,
0x1c22340ef28a28c12ee758c2201523543a88a1c78dbf4364488bc7421c8baac6c7797543b38234d866dba9af21629afc8d88e92aa47d0c372a50e343bcbaa899bb7eaa7c40bf0650a1c8c08c2343a1d2504482e5ec8ac2c489d2e0448ce1554c450e145bc7178df57fbaae04b758bee89afeef34e57a5394508922d113bcbaad7115d14989bb7c4026e15c50c92834c02ed2c434d20dd04bb7312537111218e22a8a9723bca2973bcbaa33eab376f5f43e205c2ba475db96826faa91aaf574779755370af465b0e016da6edf8ad787733c588df86d9706cf32bc474d48ae36edbef2ead4a4444adf2249b2b94a26bf33aa743c44295e74dbfa3903c06205ec2d9098e68d94fbcbaabd419619bb78d5a98942459a919e3e4869a819d8720976742f092c3286feb242f5b60bf79755b32203633d061b7b27556d8448c56d6,
0x1b17575102c4f58c547878317fef799eb19c32ee378bd517b0b0a350ac31c192d479855181c692c25e9db1400c7f386e8babc6716368779755fec2313b65b203e7f51027cabc373077975437073961b7e849e7cd667edc105db4146a4ba2d8b28189fbcbaa0eff61189db31b2d91dd13e07cff1b8a204f25d5dd721b982ccd030ea0e122313f797541e4c186de7cd667ec0bb681be4b98b343bcbab52929114ddbee4f9a140980170dce42d2412398b137f1c8e8137a265cef2dcc6c6fea91ac450e0f5518f1c8c6721b4394c6e758b8ae9209bdca8855d46a1621ba6251b9d03fd7f7a8d4673a688123ef28b4a3087dcec2796ff48e2bc892476fd8b09f03d140f3bcb4f3cc99cc88f308d6f7370c0bdb7b986e3f65c1bb5cf33ec6a5795fd4d3f7549488aa5b10ef42e346995daf4904dee527abf3ec1b,
0x6f2ead986e0e62c6286391096f45930ab33e1d1b6033abde5d52511f2c9f730a10de862f7f1ac6c324f5382916bd978fd8d8f3b5c1b44a1e02bcfbffe3aca2ca3119d17bcbaac162e9bb7c895d978fcf38b2bc47486e25ea57d27f8b
]

private def stream6 : List Nat :=
  (List.flatten [stream6_0, stream6_1]).map (decodeChunk 11 256)

private def exportData6 : List Nat := [
0x1204a4228041f0141c103,
0x11a8604251a28a043a1,
0x57028a1241c730bd,
0x9024a12b20107,
0x3a04808080105432c1c1a2,
0x642c0918d0171,
0x1a2945cd41c8827f,
0x1a2945cd41c88391,
0x890e838a3c019,
0x16040c042420d01e9,
0x90a2870360285,
0x738018488858183430c8,
0x16030508d0159,
0x202052c0428a04163,
0x9046113c18104101041020f4,
0x5d806818a41c4283042,
0xc10301120d00cd,
0x8254352c1ac,
0x3270039,
0x5d8021404341e0238a434305c,
0x1285090ca1500cf,
0x3541a0d0918d0105,
0x1241101c331100d6,
0x318040918d0040,
0x1120d02a0045,
0x389f00101a02888052,
0x51a83821b00f8,
0x51501110104c852c0fc,
0x2905048180a00d3,
0x2ec0340432011c4283014,
0x224209873032,
0x1042500c303a,
0x1010132b0043,
0x12d148284a2a18087304b,
0x104242c8081120d00cc,
0xbb00a2c083414c410a4343089,
0x21c0c08234241040d0,
0x18560a1240f9,
0x18e02412905808040403f,
0x2cc0042905808040406d,
0x9010581448a200cb,
0x21c0c08251684a24053,
0xbb00d010682988b8a4343022,
0x240968940a844869803c,
0x210608204340c531042a13308231302a,
0xa2c083414c410a84cc2284b034,
0x142203808228a2848044,
0x1c0282324240a14c4109466128c4b046,
0x380422410990714c410a8a094613033,
0x3280001,
0xf10c0960003,
0x610c09e0008,
0xf10c0a6001f,
0x70bc0f60024,
0x30cc0fe0029,
0x8d4044202b,
0x142d00942038,
0x20840514203b,
0xa0d01214a03d,
0x340d02468a03e,
0x480d02890a047,
0x20840d084048,
0x681501208405f,
0x142d014114069,
0x50b4050a14080,
0xa4090a14086,
0xc4011a14087,
0x906401122408e,
0x10082050091,
0x101202050096,
0x1a020500be,
0x9c808a0500bf,
0x2108020a0500c5,
0xc8120a0500ca,
0x17a0520500ce,
0x245209120500d4,
0x344a0d1a0500d5,
0x5e81440500f2,
0x6a0a440500f5,
0x5e81540500f6,
0x9a8110900fa,
0xa1a04850d00fe,
0x341a091a0d0100,
0x481a0a240d0101,
0x8420d0910102,
0x1a0a8120910104,
0x5168141150106,
0x145a050a150108,
0x52090a150109,
0x62011a15010a,
0x2432011219010b,
0x202080a010c,
0x2048080a010e,
0x68080a0112,
0x9902280a011d,
0x201008280a0127,
0x4848280a0129,
0x1741480a012b,
0x242424480a012c,
0x341434680a012d,
0x5d05100a012e,
0x5429100a012f,
0x5d05500a0130,
0x95044120136,
0x1434094120137,
0x201051412013a,
0xa512141a013d,
0x34524681a013e,
0x48528901a013f,
0x804342220141,
0x6828482220142,
0x50d05042a0143,
0x143414282a0146,
0x2424282a0147,
0x4404682a014c,
0x912044832014d,
0x41090ba0152,
0x90104fa0156,
0x1a020140157,
0x8a0a04b20158,
0x20a2810b2015a,
0x9050d0b2015b,
0x148282ba015c,
0x9120448ba015d,
0x3468268c2015e,
0x510a2ea015f,
0x148808ea0160,
0x55022f20165,
0x113204920166,
0x946828920167,
0x14502010920168,
0x4852a149a016f,
0x246828689a0175,
0x289090909a017a,
0xd082010a2017f,
0x48250d0a20182,
0x50a2428d20186,
0x8d050e20187,
0x4484848b2018c,
0x104520ba0192,
0x2404120fa0194,
0x1a021140196,
0x2289404b20197,
0x82834010b20198,
0x24145a0b2019b,
0x522502ba019d,
0x91211048ba019e,
0xd1a09068c2019f,
0x1440d02ea01a0,
0x1540902f201a1,
0x44e4049201a4,
0x514840109201a9,
0x91a250689a01aa,
0x34284010a201ab,
0x50a19028d201ad,
0x12145a0d201ae,
0x35052a1421af,
0xd0542950a1b0,
0xf40ba0841b1,
0x804c81141b2,
0x80a1a0a141b3,
0x81a0a1a141b4,
0x20242424141b5,
0x341434141b6,
0x190242424241bb,
0x290484848481bc,
0x310088808881bd,
0x35052a14a81c1,
0x2a14d41421c2,
0x295034150a1c3,
0xe82f40841c4,
0x1028b40a141c5,
0x1068941a141c6,
0x102419024141c7,
0x3415034141c8,
0x242419024241c9,
0x121229048481ca,
0x220231008881cb,
0x2a14d414a81cc,
0x40a1a0a0501cd,
0x104404440501ce,
0x41902640501cf,
0x2950a540d01d0,
0x3a0ba09101d1,
0x404c811501d2,
0x40a1a0a1501d3,
0x41a0a1a1501d4,
0x102424241501d5,
0x3414341501d6,
0x242424241901d7,
0x121212122901d8,
0x220222023101d9,
0x2a14a853501da,
0x2388020501db,
0x88220020440501de,
0x4040f409101df,
0x51680080a1501e0,
0x48320020241501e1,
0x48010190241901e2,
0x90040a4122901e3,
0x10040c4023101e4,
0xa01035053501e5,
0x2310080a01e6,
0x1434010280a01e7,
0x3414010680a01ea,
0x8808041100a01eb,
0x2a14041500a01ec,
0x3204041900a01ed,
0x1d0141d00a01ee,
0x28082a141201ef,
0x2a00829501a01f1,
0xd0540d02a01f7,
0x2402048485201f8,
0x402088086201fb,
0x28082a146a0206,
0x222020140208,
0xa852a14f2020b,
0xc813204fa020c,
0x44404020e2020d,
0x40081420e,
0x400801020f,
0x10380920210,
0x10b809a0211,
0x11380a20212,
0x12380b20213,
0x4a01f0623a,
0x1738012023e,
0x17b801a0241,
0x423000a0242,
0x44700420244,
0x6b00c28324a,
0x37c0112140d06665c113251,
0xb1a2501142216a,
0x6b000c073253,
0xf02412041b707309e,
0x17048204061cbc19c0ff,
0x3c0904b21cfc1b145,
0x32ec07411320cb8730c2,
0x2a84c0c11120462c131,
0x323c02412e812a1b6d8330f7,
0xc9701208ba088d0e31c343164,
0x1104408a042a01c0c1ff,
0x5a80881008380fd,
0x25208c810a0082e138,
0x1120c101081053462209,
0x5d0a6080846834620ac,
0x65a08a93044c92492a8208330ab,
0x91a2c58260123,
0x4c09c90a110124,
0x2c30c0528b8b451341241c268128,
0x27204aa0c1e012a,
0x2e0ba0ba1cd833154,
0xa603c2e82681a5,
0x3e0d12261c0e01a7,
0xe2cc07411320cb87302d,
0x1f0685d0dbc1c3036,
0x4082089451582443718e04282035,
0x88208930c5c124444dcd9c34300c,
0x194114240c509404094544b00f,
0x61a0c4a1080822134010,
0x1f08300ca08a50702109080828544b011,
0x2b120c50c1810280960402e,
0x120c020445010a0c302f,
0x250382250683037,
0x278d08081bc1c305b,
0x68281142920061,
0x8c1440818c6671c18064,
0x2514d08a81c58071,
0x28a040c80cd807e,
0xf1a17a0dbc1c3083,
0x9450451484a190387808d,
0x246050ba1c180c3095,
0x1424c14a282200a3,
0x19104414d04120084,
0x1f068118cf1e172823319b185a040a2,
0x705138123a00a4,
0x1c14668118705046866336f0a0400e,
0xe122a0c382823439cdb888a0401e,
0x1b04414d041146838680a6,
0x3810e8194d09120d2142a076,
0x740468b200c9,
0xf80a0d2108a124143c1340d1,
0x1ae0e8042820d7,
0x982a40a121200de,
0x3810e82e090e0d2142a030,
0xf824240e1c0e00e4,
0x50a2945083400f3,
0x1983448f0300e00fb,
0x1c2c08d12184e7842246b1b02070,
0x1c0890281c68620a00c4,
0x28803818208a48c98638102284430cc6120b08a,
0x5780902835c1020b05020df,
0x19018102090f0e08b0e5,
0x1c12090a18e2424141c2c30c0,
0x1509141149a00d8,
0xd8120650a0228d070502116,
0x6c10e0f0f0a34360b119,
0x1e220c5804346c18311e,
0x982a04a1422062c04121,
0xb825e246a309c482a25236ce0a0b11f,
0x17048c5246a30970544a46db60b10d,
0x120a9c660023,
0x314a08443048346c18300b,
0x330543860c180e005e,
0x914d089b0e128b43010013,
0x3000400a001c,
0x6099c42090a306e,
0x194812868726061c059,
0x10600822944cc8861209c24a86338214306c,
0xb028a04440c319c7807a,
0x2a04114d1a12832007c,
0x23c2418a041c22041c34300d,
0xee038a4226443150444948d9c343015,
0x328a42f4060f001a,
0x17020890216862849a1cf0f02056,
0x31e1481281a0058,
0x5428a42f419b0062,
0x120a9c660066,
0x2404484848c82c3068,
0x21406160b50075,
0x2e8290f00e0055,
0x4b8a468e2624d04968d9c343002,
0xe3e0fe01890a0e04a889b9ac343009,
0x25e34290d0f010c18300a,
0x1860242e50d024910c31c343000,
0x28229410d030924478343012,
0x242948818488478343018,
0x176019204505025444dcd9c343005,
0x18e02945c3a028544b004
]
private def exports6 : List (Nat × (Nat × Nat)) :=
  exportData6.map fun word =>
    (word &&& 2047,
      decodeExport 24 (word >>> 11) 0 (0, 0))

private def stream7_0 : List Nat := [
0x76c5d1b598f7b6235bcf11372ab4f063c8c99882635eecfb18babbd117814023f3c86ece333891c334378a547bda9a5d249488cb26ed2081550a14ab7b7c37ae5246152ab18babbd14ec1812631781403992431c63f1bc79019a4b03e09881ac4c6d48a70a708ebfd7bb2792d239219b66505f0a55b27d3383f4a49b1b8e30d01fa1946af2d2917557b3cc437b7c325c1bbe35dac3f17876469d23268113c902af13758c5bd11812432bf47f2ecb00960b05311294b084dda4dd8f169eb85672c97699c31093c51a20626ed20c668be2620c437b7c326e9b48448673ef5d1cac18f97096299c1a052452af89376f6f8623e5cbb5592db2258a1d130236ee93386212adbb9ab3b25835e196a844ddbdbe1c3012cf246d6796896c17a976104d60d6a47773ccdfd2f5305564b6b23026627322823b67a2da96f2059e9560890879152724da3265aa98d69a1ab3f3280cc9ba63,
0xdafcfedb8c8c5643644444509feb68aa9e10e27fb578dd31abf3ff4550960b5b9a02ac1b06096e16e6ac016e2003046c8b28e3a7d60b45516a3f4580d4044001b216c2dc4065e4b7366b26707e95fb70e9938d50b57aa24b772d8665341175746e46edbaade60b7713cf613587cc7857b4c652a8bc3a646831553e9a078848252add6db01e214fb4833efd6cb4a7629f84e2a90065bc434d30a4ed3a8a55b576de2a98db3ff46308f0b7b7c332eef2d23086dc7887ec4ac9da1994f89db7b7c320c9b9d807df18f0913d12ae20cd48e6bcb4a9f849592404fed3535c5703f0f1132c418419b6b83f34118489e895c2476a4718657df7c6e7d07cd579f36a64680f9a68a37fbcb0923b7b7c36786fe611a9e52055624a05f8489ca90ba37b76f3974426ededf0e18277263258dd3b7f1372cf2d82f52ec7c9ac1ad4372f948eed7d25eaac96504cc4e65e7,
0xb64d518655dd12dcafcff2396b9a52c04ca2001ed1090b66e1c682680ca0cc9601249702bf3f855711000fc97205b1a690185b362eaf3b1e7228a583fad94115f3e32ee418e70c9066cb504432ab0e717de308a37b7c30bf82c9dff2b8dcd84d728b45ce30de5e655d350435a418fc49a657a3554c1e8dcb757e11a9519807e7ccd290455db71be5661fdfadcc855e81480038d3fb5f07fb871a09909a0d6f2bd7968bc3a64681b70b0bef9a0990554fb3d86976f70205b81fc5cec6a75b7c67c44491434a55c1fef6f875fe8cd9dd139208207209656d2e87f874c8d036e62aa7d340904f101feb4af884344504798accc57e891f85543f2a29a0580bed1a03fdedf0ebf3ff44aca6d508eea9f2722d24104da604cac8f37b7c3fbf5b23c4828d9a553e38d091f64fd2031569a32ebf1f49b227638d2b156af6165110694489490288e3b754c8345e464695a5,
0x247dedf0c9da582373391b96e20d2115e637c808775a1116c55817cc337864a6190dce782fc245b0a20cc0af87e1851982761fa3f26966c091e960f9ea1ef5e68647e11c5270902d13258e78457dbdb6fcce15f57e7f2dc41a422c3cafb41b3ec5a1000b737b7c36fb622ad27e4daf277d26f613a83802d082883c4202b87f8a4d7b2bed192614660fc89db5d0a288d34ff4b90b0961ba2f0c451b5f8babb6016115674483365aa7b7d703078648a1cf5738c5b36181c59550bcb1cba03f5a45a25babf5d48688323b96a9edf5c084432ab0e717ce30ff63b16c2723324825c084d3e38c900d34b90b88f8d3f957197365b1b0b1decd052d61b0e89c55e18c3e89396fdecd52d890469509a7c7197d920267aaf5e5853edff8fd9b705b35b71b8b67dfadcb62c055e695bb1c689e4929fc2a8008084243311d9e71f37463bd3f440aabeafd0aa6e5a8ab10923cd,
0x6dc428d17e12db890d57d6e6810a37b7c3bcd4d26d0131fb742e412dafb2e39e0bf092c42eee8eb6561b1ef0c5525d8d0d10da1ba1cb0f157455428432c7bce399013b715752b155854083309ec55dedf0c950d10da6ef315643e404c71922f4d8f63dedf0c942f8188cefed30f68f4536d2c9f8ab517a9c18265047edbb2be99c939c630278e4b273cc749e40a8d45321c040adedf0ef320c8430f9b3de8da4ac7010e102b4660658ff1022f33f6dedf0e7526726e363802d083c8288102b857dbdbe1b0b30c15f4d9861986ee4755a4fc5e4efa4cf39851981f83f03f2bcfb78e043ac791f6672750cb3cededb7ebf3f9dd48e79c5b93a88451a927b197a24063b4d48fb878be6045c987d8f7b6c28cc0fd48cff9f3f23e6e89f776e8647e126bcc612ac638bf0984879c3cededf0e67185851981fa4364343f2156bce473ee40834e96ab090509,
0x3e641163827132f42f03f633e4cac0afba2ab4459bc32561661883dddb769fcabd24cbce3c5d17a5ee122ac0e056290330c29f81f91f776f7decce0d00a42aa7dea686081037c291a2d179c6a0d06a020df46b46d498a43c72160d0106864291a98cd2c77cab5a9932be1981f8615048fc055d91d02a5536355a4fcbedb68978c22c1547ea7690da47dedb7e620f3a6724ccb52c3be422150408262ac439fc1166b2e39e424a21218a90dfada4215842c45caae045044397d9161925f7bdb6fd7e7fd8fa371156670b710a108906a650588558873da3f8d6f63d1981fa1f815455d17ebf4b0438dedf0d3f156987075fcec2433134aa2424244edbcf696466c668f14c2a1b6f0c94554fc55a42eafe76121a551210a8a12dbcf6274b233633078a61455d04cde0fa421fb2176f0c9763afcfe2ac9a0921a21420229a0c96397a28e0bf096c015746c08590a12c2582bf,
0x9d3fdbee63554abc4e8556a09246dc106523459c0fa04d38eb3efbef6333fdf73b068c68983bef65a98591f95338442bb531ef6f864b62c0cb61371b56611ade5c9f80a7bf62adbe9c8b22fa2f1858229146f34ce33af76a34427856600ab45a9048dbc459b7daad41211630b24531c05f4b279a525f7de459aaa8dc0f9d592f5b6e222cd8ccff5f344bd5fc97d93f96ebef7b7c357e610fe2fa2e8ed97915743f55a8ccfe68c68815c1aaa24112c3fdedf0e47048c3366d0dc04304081fb1357fef9923d80bff53320ff697ad83e6853255f0ff7b7c3255e889cc6d7c39f26e0fe462410e046b791dbfafb3243da22c15606b1cbd21254890c277ae4febdd2e09a420a41fb48faab49f8db44ec78e5e9094867c037be43d7026338aa2aeced6d4b10f6b632232903b1ea4432e09e12548649a71ebd211ed21622de8b6ad2c540504d45a9,
0x1f7d5a58b5312815a2ac642f40a91a0924324214460ccf55840adc4e85f9933a4d9733691807d04b55693f3138348640ad8ae7e4c1bbe66cd2cc4d89ddd568d7352081fc19a30aba4597db8b07edfc6b8b7baa0555db653d678aafd41fef6f86534d28c336893c63b655481cdac2823f2671f82056f6f87120bb11b7fcc12e02e12e327e604aa9178b944bdaae623f1661f81ae6f6f870c01fc6d679fd96d2248d61761fbaa2ff91cc13422e03702e127eaa84b73229a34c44fdf5f2ae0ff585a1713fd5bdd55f83f29e29aab87fa89a7c3f0ff7b74f6f74688c5bdd4a6afb4fe0910211f8fc0d72fbd7f26169b834e8b077d0234d70d737b7c3e0b2ec33678c7e1bdbe199230c6d5242ecc730bb5170886b9bdbe1c6330c6c1775cd32553983ac389926a7e8fc648c9e0aa55688512bb45c49feaaa4636241755a324d6169b89da35c92434e,
0x126ff91983181266ad5a30e199522b514d40744b33b06e39999b8f22632d54756e231a8b16067e029e566fdcb97ae8144f25c0a39652d2198599d1558d131c2b3004ce55a9ac8ca23d7d7ae8be8ba5246fe31040a1824319b384241685f9a470fbbfd7c9a584bb1a709e5206c235a333d71b615c40cf5f46a1bf90790c15591f9c21a50a6b1faf38bd11a421b24362742fccda1268754ba671d62ad2064666c351bdbe1a924bb4bf17496d371b1b0408cd20a19b28d10321d6bd76a50db7b7c325d5d86cf29e3b27ae8be7ea5e52190c37b7c32587d85b6a850f59214a4917d175371b3b629a44d3e360efa05218d38cdb42fcd2edbbc9a5820a20f1031090db1f520f693c96c7a146f6dbe8144f25d5e050a79cb1faa7ba5a4330b33a2ab1a263cfe5e872077d7b934b64c2fbe6a694511bbce620d4ce0b40d446a0d46c6b4660ab10329320d6b4a14d3f520523f31c4642f8b348,
0x55d194cf786cae64c444d8b98b94b8cb812fc50518d179e7da96f10f33d193691216616416832e4d9b0fed4c3224d22421e4549b2190c9887b4bc95531d9d06a998875a534b0cfd41faaa266ce8b757e43a6fe7726c28b4cf6181079e630e360896c238ecac1fa5eb66907bc157541bc5a42b85a043adb1606fdbb531c2b326e151565cb7f0be5f2b85a494c41ededc3048acf2d12ec2d81792d243736161d33de192d5e2742ee8b8105c1fabf20f37f3593b936140e589db49238b3996d48106f15591f8d231d9738a1b4c61f12492661fe9c703f4bd6cd21d50555df1e3310036083d6303cd7cce104883dbdbe1a614df05979764e891e2a37933534935083dac9cdc5048dc071dbdbe1aab16646cefc09c70d46f6f870c0b8cb1482b3cb611191b5b43025907ee5ca8367326c25cc3480ff6b1781feb713991a46b6bb9861fef6f861f929cfaf125119120bb0b6151,
0x147367b794c560913a35f3fbde90d3a4104ef9ed7e7fb8b303d209e41136b4b80b3a7b4ccd8b092477c4e69c911a8bcce8152ce468ded8fe51b0ca011f9e890f8fc0b88b31179550ed93e8f197f75fa2ce06986905e92aea62c1248e2431284a7436c8c9a4084303787c4431a57b7622f685e71c6900fa1f6baec581ac39d656638e9728be8bc4dcf635c21d9ac3d4cc9e4babaaa33a1932bf5d56e53cfd561b8b3a336f0f8eaac9b8546b160ab0d7c8759fc1a152267bdb28b037ed59a5ca2ea0610e98361cc02ab2451a21df3dd2c2b3b02ce492fbf0e958431fa9021ec587a35b0ec3d87c86c8f8c3e3c8d559af82a875bdbe185537b0d30a3668cb5d755bad93f003e57add16a1992df4ad2e0587b0c04f25ad12ec2d82611792d263ed5330c9b7b7c38604ce3775a4bfd678d596c1761fd9c596d1fb90eaacc09b08c991302cb80b8cb94b984485a0598713f0,
0x5aa4cd0fb4b894996e87c5c5a5c42357e52a4e854b250f9f3b7f2b88b43ed48234407d4ab612fd4538a4db5fa24a58a7209212c34a964be76ff95cd74e32746f6e1816a16b44bb06b4b48984275a683d537b7fc5aa4cebf4494b171697015745a67bdbe1a6e151ac6d3895616f95abf0bf092a48241ed319b74b4921ef7b7c315637360f9dbfa8b28c4d761f38c984c9cbb8f7bdbe192d466e372299dbe9e23046b77cc9e4babba34362aa14f3037ed6c9828bcce859cacc9145992e5874ac2e21385f4b9ba80634a5c0fbd710e725d2713e23da0a7c751799d1370a9672ac2741676f6ca2534f9aaa22f33a26d3f905537215585da4e82cefda24637cf70edbd204274e8db0d1fa2d5259842bb49b5bdb1fca3315a1c4d59ec2322344dc3f92441c73d153eeb09b4f9a7428e1a741209f153686de2e24ca6f8819f3dfbddf2ae93894c1b65a851e94e5ac,
0xedc9b7e46168d60c0a46ad187704286896c72f475a1ccccdc79969133e3bdbe1c8e4b371bf8b5f0e7c9b87b914c2abeeebb11186b46b060d26277fc8cc095a132ad45486bd09c775891f446b743eddda621784bf52ac3ac30970b8edb9369a4b0484919a666dbbea4333a30b3d01a205657c541df13b49cce42edb4ce55a60c8ca2217dedb0939e43e437144488df2c00b442f1a90bea0d46646b5ec5585706f8ff06fb5bfb7784bf52ac3ac70b8f27b1b4d43fb563f77de192a4333a0d5860eca328d12f78e1597a0be548279484c66deee99c510c1ddf7b7c36fa9330b4b21f2ec4461ad1834989d9c8c095a95a130b446b72e2d6e960f9a42eec2cf6887da86cf5d6baee6905c5ae2ce88aa98ece85d03d97140c36d0f846afc6891b8565783e98465038c55d57fde3deb0416a24955a66090a9130b7b6c110c0b50b5a25d835a5a44c213ad341f7b7fc,
0x25e53c9fdbce592a9cbc982c0cacd2e4834979179adfdfbfcb64031ac3eabed2ddf1d77645e35e96c75e9c233041ad8a68b034d3748a35ed7ea4fd5f8d79dd99d22aa052601373462bc1f3324ff7b7c335a61814980358858d6fef96c87e018bb1f55f6139a33ff37b67e9643643611ba001af6c6337f45e3831ad6cf74b332358dedc8a7e50c6b0dfce150fed50a13fdedb7e602050d636b715de2a22b8cc9789023392efaaf05c7144bb4e7926a846046b1b57954428d6fef96c87e019f59ed7d8d19ff90371c5168dcf18326a846246b1ac30eecc2cdfcf4050dac0dfb5669724fca1b0f0058e37c601c94ff7033d9761936b3a30b30c45d3d0143694248e3373a60c9c4c6398067e37cce89fc223a127fa4f1ee6020526e0cc8bbb0237daf3ce858385f62f9eb9bf8bb9c29df1ef7b7c38607f65a25d85b088c5b48dd3bf74377c4c98bc99d16993116aaf70b1f1d,
0x13c373f736d4c93f5c05c25c6302935ca7445ccc75a622481a5aa2aef8ef6f864a78c9fa7446dd31f85a917443b65a6bdad515b27fbdbe1d5df426e3656cb550fad31983a23e948b3b47d9598b23fbdb7761ab3a35f0e7e16933a32a445f70e3c6dedf0c94de13f9b88c7fc2d48b061db1e336db781cc553fdedf0e0614b236b8105cb84dc060526e88b4cb5455c61bfe5ee1614cb4d620181fd6ef52b8afa966f6c46b797a7eeec50cdfd230306b0f30f40db4dc2a57068d2d8579bc6f6d3f2e26fe4e87d03323788587d29187d9da2f1d11e60d2133a97c74c617e0d11e07a13fd1e21e837e382380e947a34e3d7c2c2746be819942c3e943ecec89869099c2fb8049445f09e976567ba8f062c918f830e1bc1bc697a2ac63ec699dae0053125027478d84bac2ac63ec6899b0306b10b1adfdf2d900c5d8fa89c5fafd1e1e10bd1fa8a131e0d13fdedfc446b7,
0x18e5d8758efa9a6f6f870c105ce092f6156859e8925b07f65d85b45fcc18c09fb9b809b0891db2128b409f8c9572ffbdbe1c3037f46c7b5c070497ab42cf4492d82ec4462e33992fe604b9526b9844899c78c6dc5bc5a07e03de8bea4c54078da67bd11501360be6ddaa64a683db5f09e329311f08d6e5c4905d79c4ad87bd8925d813c3733911f6f6f86a74c336235bbb73dc14d3bb5865c4ee476517d02cfd522814ca55e4821ef3fd189df712c19da46cac65ccf8c591e06dc47c3def6f870c0b3cb45124b60bb1371b13c3740b40914b31144826645989cc8bf0ad96996a94eb7b7c3860abcfbba42830c6d988a0985213292fd4b3cb606ad2252ce6460c60443cd6476d77c0e33d17029a6c5bd11412996f6f864b6f39a726e88c11ade5eedcea4534ee9164302ceccbb431cdc3033f02b32414b920d3af1db6fe9fef6f870c04f25d5e37f1e126e3785b45a28923565d87f6,
0x5c6a69bdb6fc0c3d04dc5c6a68a74f3cbc0bc47215f9fef55f67fe534db3e1f2792d8f53adedf0d81bf71b56630097229687de7978392bc4ee0ffcbeca69b0b12f9a652dbcb78c4927fbdbe1c3012b5e778dc8f01f8a7e3dafed7c39f52629682e70497ab42d14493fb2ec2da1ab18109cc19fba4ca81b81cc8bcaef5a66e25aa07cab8d0abf23e91f74aa64235b9bf6fe1794b15b3bb14b6a950aa6fdbdb8cefe1795c15b57ece850d95c8b873cc2bf41a4d714b6f0fdcf199ca1cba5d5fd4c8a598196c159846b776e9727747e029ab0c5541efdc677f0bf152b891ca629a4d33ee33b0c109e0d209b1ddf97d7fd80818237e382380e9460b7b6c1017ad24bf3acebcefc8c133f209ccb9b814d37870c04aa68b3c47d124fecbb0b68fd4273067ee2968124cddf2f8e64a590fc64ae0a5b7b7c32511adddb98e1dd0a7a059e686373c612156461fb9217eff19694,
0xdfc860721bc3bb97938b2aa36763b6d9d04e5d09dcdc0545030ff8354c9576a9896f6e4777ddf6061b80d2befaf9571886f6f870c04f5a288a5b07f65d85b488c299b8d89e1b9fb99d1b6aa89d12326ca0e706252356835056aa8c7ea3b4f118235ba9f7a77b631f4c454fa24acd4d25e621c2e885e9222fc250f8e42060eba550bb9211b7fbebf71a5f5cc4758599d0ce8d10a67b9fd3c0ef9b124726b04c6075db244e4d251290bcc8da79b771b561c86f6ca79d40a421b1fa976a45cb0e41bfa4a0b88c40d3b8cc437b7c38189ee965144f86c8daf02f11c839a4ff2668875d71390dbdac15c652c69fdeab068c5dd3ff253f0b5246db28a28ad6741a949a23042b4f09194536f0e5a8b05ac944dcea0a7dbdb534e17442f49117e1250c87c5dca78dfd2509d033bbe660a69b030f415ffbddf3ac53cded9483a814f2ed7bf0d92250ca692452505c481,
0xb7145b47ea63979b4b20b5b0e83b21096cdba006f6f864f9803588dced30b15b17650f0fc032f02fb2f13ff10b6f6f864bc35197ac240a1ac2f348ba20c682afd6698c42c3651bd7e7f400a8eaf221c19342c4b62f36b0b1861982f26f0c973ee8831d9a6309ebe8f883bdbe192b7f3bb2743e815b43e67499c6608993117dc022f93f84ed6971f45ee931a45c596137b7516ce1c07462f491b9ad62c234c547648a4a1b68134865acd40417d608ef94d05b09da671458fb584d486484a5ac16baa30b24329a69ac24230b186198202694948036c70345a0fb2dc404fbebe38097c7dee1ea2db338569e077db1a91b587e1fbdbe1af046d78979145979be3bdb13eeca885f4385588722f49160ec798255457e67808c0c47751deddbce5928bcae582b60524b7f4ec47e3e9a888d6e625eb94f1c83a82aa3f521d43e36e23bdb91f5fd7d,
0x3e66dcf127ae391864b49a2fa9131a33db205ac127b5978ca78067512796e22eec0fceb5a1f17a19e2fdc72a85ddd1957ef3ac73ef6e45c38bca1c0f27e9ad28c2cc3087c6885a4579ab6f6f86dfcc232431e7a7f36d2af491393171206e391c6319f2253896089192d8b28297ad66ecb8920921952325bdbe1c493fb2ec2da46c62272822a05c0ddc232c92e31ab2ca5398114c373f71aa49b3a5deb94e64b38aa8b98b303d9a137103fe9dedf0e1809e4babc6e22bd113e7fa46496896c1fd97616d17a9941d18a5fb96996a885b8307ccebca3715945f5ee23a4fabb1e56d7b216dedf0c956e239ba89483a82ed0c937f59f3c4f5d174816f65e532a46e36da585cc64b7b7030325230d90f9678edb13eed55a018d635bc561602a325a42dbb97b674b03965ce7ba5a4329a1df7a6a2d5f4f04fc5e464b46487e9851f83f43f242cf4fd3d99c516,
0x8a99135f09e321c44c7b4c21ef7b7c32a06113ad627f4bdcc1c01208adbaf3c6d54bbb2414bcb896b376645bc325b0da52cf7ac3b88ba48677d023dbb71775c7137bed1a2bbdbe18c79e5c4c29fcabd244e4cdb48191dc6d58bbbbd127b45dc53433b5a2b2f484bdf5ef6cd1226226d4783302b6ebd15de192bb970e7dd1063b3c71889d9c9ab8f1b7662dbdbe1d8c5bd14dfa446b7192b79c937539794383b71e5550c21179b9a633bd559377545586e233d1262d31e8c922a5052f6046963227303566186945585e889b599e2f98627e1060c96f6e461c17d2282ccfd181344fbb6702a06e037ebbe33bf9572fa6f6d55121a4697adb982ac19e511234fcafc64d304f66a692fa3f745acac0c8b463cf8a0b35f23f435673bb714d2aa24f17a1783a754b71b442fdfd977e44b633adaa2ba44d5299122ab1d4bb4b9b807cd217cb7b7c325,
0x30370d86accc192e5cf89b1648b2359baa3af2416fec19ac11bb13d8f09413391505870f9c9d1aac32760d91b5822769a5160a5ec28c38278263580bd8b358222ca810e2c3e4aac25860d83b4771b0e6f6ca7bf662d23492915ac18afe83cb04c19a7711398797b0a2d66a4934a0c57f582492db33b8616754c3b713b74f6908925b20c5291fd353b8d1eebf199fc2b7a9a309f065dcf085a4edd3da4218b6f6daf8a4156b15c3c8d2e1f124a6a319061ef7870c04adfc3dacf2d14492d82ec0c44e60c5310c77051c99bbfd25254fc4dfe62de9dedf0dd305cc31b23e8164c27fb9c4483ab1deb4ccf0b54815583b884dedba8ad8ee3521a27120ca077bc02616a9314d2436f6c46b71edfa9218c5a268ac8c893b945e51f8613b54ce1ef46aed4899c290da8ad8652167c3f73a795b31f2c88aef0a1c2261ed22baa4c53c62dbdb31691226,
0x4b27a4b4cc017777c3640537749cbe5c25a3e293dbbf85e56c62dbdbe1b062fecb9d2cdb1c31634a4ed0c79f66534be462ccf85dda3716784b8d278bd83352b457fd31644b3e69794381e59837b722744f3031139503392657d19736282ccfd0e8b7b6d7d2af473ce8a452e90e1209b00a82960fb9815b09d3f05b2ce5f3aae8c9c5a74bbbf85e56cc30975a0feb6e60754925b0152d89753413f99a2056ba238b5989f76ce4745bdbe9645c58bcacc62276722a05f44cf4bbdbe1a1f21c4dbce4ed57f03f7a7827e33a205ed0ad82fbdbd01bf1692e00c5712cd720e8ba5d89c8fa563829e65c49244b8b1dc0c50297f5ff7b722b58e2c31816c3afa32e6f6dad91a45d11c5acc6227e94a817d133d2ea1f1d2598c44fd2b4b4bd91b7b7c32f49b17de72bf81fbd2d8eb0e91df7ca955d917025ea98d31352d2295c499d721212f6749bdb,
0x263de1b2bd12991502e05deb8cb94b986dc448ab099c09b711166f6e1829ede737dacf2d83fb2ec4464f32c42c35f7a235bbb74c77dbd11165f7b619483f92ed10cc7bc3256e69de4fabec637dea491160c79edac8a5343dc3c58938450a6e29edf53484f426222cdbee7622719dfc2f33c65f83170459af9df64597def6e63f4dbce49b97f11adec32907f25da21f4ec302cf2d81792ffbdbe1c307a4957f8dacf4492d83fb2ec2da0c44e60c52fdc6a847c93cb38fd4d2d00c69508cb3051cb28b25e9d9a0d6da5b78262c93da54047d77a661197d0a49fe47da235bafefd490dcf89a4f33e30659bac5ce12520bfe89f76c18d7094ba55880673060cd29060cb9b093066f6e44e8a1c15f84fbba3b06102425561cc201a33bf85f35ccf9ac70520501734caac3b43bec19bc3257ea606e15666382909725dab9d3d561dfc1a6e62c694278a0b3,
0x1bc1eeefeef0ccef6946aa3a8dfdb03bfdedf0ca4a412926e3677866791b21e62f48d254033c73915152073162efd5337a4661e224829ae7b276b6e6097080ccbf7fa315f41acd6e66fe354b17a26d0a5c63bb29af5d6183f0ff7b7c325b37324f24fe4fa72604d032323376e7a411c46b1290c091326f614bda721067d2fb4ba9228d0cd52fb1fb7f17a3482580d652f27168f212b1338cec658cd0fa2a30d66f6f8716cf60c3374bbe71c8868a602ad4be9963343787c4f9ecbb2924c40cd0de0d61f00d6694d428252624ddb7b7c3736b0ddc8a40a7acf8dc3ef59231fc4f773c5174a492ec96120c8132e6210886b0558873f8354dedf0e183d2bb0fecb3cb611151b6d0295b43021889dfb8d51b088b08fa76e927c6728167247387f8e74441ea77b8c1834c6d2c4f9b009179021b51f62d0376234306d29028e7fdde52447dae96848064c28cefe17bfcac8cd1f5,
0x44c73d3ad99d14dc39607ef9cdfd3dbb01695ccebae641fe8c776b5c53debbf53b93020aad3075d6be13a8c44fe991dbf93386bb587ded3d3a2fc24a8247df4a9344d8319f3d3a74566e885e90917fd2dfc44c64478c75d6be959722723646f4ef6e5493f91e23e9abcfdf64f8edc235bf287fdfb9b14f58652113e7eed76a3f6d6b35581ce75937914b095c3aaec65a8ef245941988ec35434498cb6bf94c57c473dedf0ddfe588f3fca5e869cec0eb11b3a85fbfc65570cf3bf5e265d780cda2d22e2cf939767b099c51a19a3aef0c96c5e89b406b2ccdabbf8fe141560bd227cf73079264e0bf7f8cbe6679338bcc3632dec9f077fbdbeff94c08a6464da521215344dde53513e7b5524119b05e4fc65ec22d9f52ca74e2f47ce67238a39185f64558f5bbfdedf0db892926df589c8d3d139902a9ef6f87138afc8b3153723,
0x7ae5e502dec5b571aa648b6ee7234b0e976053a57ea69629ee7e1ed9d0d832dd2eeec4f00d87ef6f87d2cdb035f6accd9d2e50d85ed2232d27fb49224830097b964f6bcc5a933987d7e7f2dce9766009e185a47719422ad4ed14b73e7f2ee87ddc13d17d902ffc491a3113df72fddac114f7ae875fbbef58216b96c0d6201b956e915adc0f15b056fbde946227bee5f19c034c048e758a131db7005d2ef6ca21608a8a477dc8b303cc63b6d559af82b7deb0b3961ac1df6ecd12fbd3a26ce78e86c2f4931964921ce5ee593da001657dedbb4f2f33a14ce61e5153a539dd2ecc030b29d5c6e850ba05839ff97d873df4940586520edc756065669721cfa56ce8a0754226a7dcf155613777d551e924de38ebbdbe191330cdc8aaa3af2561b40577f6c0bbe46d4044dad30e585a53d91368c776fc053cb0483dd2ef6e2f9bf9c69b9a452103febdfe9f8115,
0x58e272c1738cd8196c959a5cbd39801be616f4f57025ead8b88ab8510b04a68e5908477de9cba28b4ce4b47df273a0f61e9ec66e8c39b08467b2f56c58253472c8423bef4d00145bef8cf7d7784979ac14329e1762c7b4b9b848abef46227a8d477b7c36fe619bb3e2ea2f9eb902decbca652a648dc6db91dcd2c3a5d814a8eef0f9806969d6c3e3c015477b7c32529e9bc3c0118d63c8af94031a54bebff7b964841d61a751d5ae6be1f49d6a231e79d159bc221f3a217a426fb814dde5ea7850c5dde9d3ae9542ee4846debff7dc697d73bbe9d49fd2f0d4463cf3a2b343e2f484df7bbc0a1d75821e0a229c9a52248a4a047236da05b69ab2e3bef6a26f062551d5e889d46a3a744d9c5e8f1ce882fc99242495f66652fddd7a22751ddf4c9a5a89236a5bef9e75c50d2fbef4c9937137963bef7b7c37502909be95bfacf8ba8be,
0x3258798814c57e37dbdbe1ac446e231629b816420d9638d108906fb5a58a7b0f192dedf0dce1ff0e0e8d1b6dad22d31492d53048595307eee55c55861f47d3d4ce1d5a0a615a97a0cc91b90d9eb8acad7ddf446b73ad8c5d5de88648ebbc3253afa55a0a4377b0fd31ede12281b3afb1be29a80ae7c4c92a9f737585584b26065b24dddf5668563169723586dc7a45c09665c487e5d0ebbdbe1a4131646f7f9165c7f275e5b25ba5bc24adedf0d8230efd516520f08770c2965239ac3e48bce4ed0df68c44fd2aac30726ee60ef9a71a53b44bcc59334f612b8d76c9d1391b701970f7bc9b995074bbdb6fe772b3c6b0fbd648c5f45d3bfe9bc23933ce48d15f4f7b7c31889e36c4c6952f7dcebd9d8ada9ec391365618244424af4f7b7c36093e6fa5818a8bc259df65f923e9f3ca79fab0e51923ddff63dbdf4fe689bbeba86ef2f1cd84377d784,
0x398d5c3583e47ddcb4277a510514b81bb5c26e02242d00fd498ad9869ae1125a9b02d00cd2c515aa9316288db5d70376b84510b8cdc0514b90b485e16be87e448c70674a4c93ca54515adfcb1b991c55256c511bdbe1c175af1b7387fbcc17933940b2d22d32d5466d2d31c67ac10398e903544c8cf4ada2f2319b71ccdedf0ed78d8e618b24f2a5382d7d8066965867ea5881554a87335bf9ddad738f5e56d6bebe815b43e99c8fd23dafbdbe1c671b9dba6d77241cc2306fe9144e281880604e77bdbe19253bb46df421608c16aa1f5a633023465a37437245018a230dedf0d6b9ce18636bf8c6d94b48b4cdb24a5aa2161ac1e6644f8f5d0356b95c5afaa58bd08dc4f9bdbe1fa71b8ce0606f95a15a8d6201b5b7302b64e27768cf5bf89296389eed941dd9610d6a33dedf0e230b8a36b20694b30b28b24530b0cb1506c68868cefac7aa94e824ad8181be586696,
0x77fb4bb8414839b59f1fc282ac6eddf8a06ce7a47f4b4de3a4fd7d5aeb17a2efdb429718eee140b8bd7299d83f0a5f7b7c3255c05ae6fe8df7ec70520e6d1fc282ac44f9fbbc1a6eefa5945036763da65e8c0cb64accb752e4b7cf492bd2b926afd314ebd33dbffb3bdbe188f3e796f07929b80a0bf7f8c99e32f16859466c750add26ae4f613810dfb27b87c08582b98fb0c0b60da0b3cb451153b1889dcc9b0a219fea65bb8502930222c7febfed723e82e28281669698dffba185089eee5f08921f7d4acad7db5c8fa0b9d2500504e48e70ff1ce8883d4ef7183067fec2847f1145fa673286d62f2d7dedf0e459691d2a45236815a856e5aa9089def6f870c0758dacf2d12d84490c44f10cb393b8babbd12991504176ed64a231651643775980fcce0d09ef67458c9d858a27d975862b06223aeacd2cb6efbdbe1cee3719daee70ff7982f25a4c75a65aa2d4804,
0xb8add7b2b645350e187f5ddb82f1ef7b7c389f3d20a6df38cf382cb9d47b3a3113b387afbdbe1d5bba3b730fae520ecce6d1fc284eb2ac44f9fbb4dd2212cb1f1f6c5e882ff5f778929af5f7b7c3efe2726d24a47ec85f1933ce0b2e75017ebbe1693ebecef6f86eb7749b8dd592cbec5e88bd23f74e2fac4faf138529dfa2c8d2487887b9b89939f59ef9e690728a147084c4ebd9246e6eff46227ddb521c72f97afae6c52169c7e4bbc32586c2f274eb1606558b4ec3290566c1a6eefbae5c9550bb8eda5ec28f083dbaf49e4b75064aa5f7af38aa4cea2e1973aef6f870c0b3d124b60bfc46308c44ee8c5e956bd113ddb902f52992b767e814ae0e94dd076ceb446439c8ac89ccd8ffd3ad592f3eff11adddb9dd3d96c2a5fbff5c47bdbe1b841aa14839b59ec30fc7f0a14f97655889f3f77339834b219a4823c85f1980a998
]

private def stream7_1 : List Nat := [
0x9fbc586376735211ab82b735fbdbe1aeb4a92ec3fb1ddaf7d888256e91ba625246eb6789213c471de85c764a2126ea4c3f5d77b7c31fca21dadb15d6e1fc22316f0c6a1b21ea02b4de75542a25aa83d3261a17786cb0dcfdd492f287a5a6f3bf52d56385e42cdb4cc1e558619577471f42f4cddee6457056456c15e3e95114c4042fd7326c22b67fef0e2ecb564bcf93636107eb98b94b8cb80ee8a6502d0f043d4987f6a56476cfad277b7c397c2de90e613b667aa4ef6f86238dadcae5b5b67f05b887a64887c5bca7d69a1e16aa12c795534d5d77b7c38607ee5d630259e86e8dd5c5ab42670ebfab52d32dd6aa02530bed4980c77663d6fb304545495bef6edec950d15623dedf0fdd0b115d67824fc476f3926ea77fdd56f4bbadfc8ea8fcebd75a182ab2638f76316f450e0eddeb85eebdedf0ca41d9a374f9d675e5bc,
0x120937235723cb6332c3a79eab94b7304808c99e32fc13a89deb0467ca6a14312c818377d910ba9031947474ef0f9768230e6f0048c44e6d8f1d7827f85d66bf7b7c386059e5a25b09b8dada5d5e08eeadcd7c453c4622788e35074c8e221940ef9dd9ed787c86c87a5a45a6f3d3eb554f175b86525bc7b42aa69abaec259088fa9f50a5a8399008d3490117d6d90b34d3b257415a176af3ed6d6bef6f873b8da15e62d72f287a5a67eaf3ad545d5a132ad451cc84d5d34100c5113bd8bfa642cdb1be1ac1e55d03517d7ea0fcac8ad82b99ccf22fb564bcfb9943a5261423fddb572995af6bef6f863f9443b2badc63c462de18d43643d2f42d353eb54ca5c2f69091ac1ea92aa46ed8d0bbdbe1dbce5af5ae11b2546d6d2cf9f892138c623a20a46e98943bf1e1f8bd23fa4eaadd25b2de35fafe057c7d5707d8884189df7b7c307,
0x17e8bc3d8695c43c09640297473bdedf0ddb9855512b1b0912d74c80e602fdbdbe1c4e44f30cbddb8131787294a42c355e21e1c88521aefe3ac3b0cbc3a8ad8bf41e2b7a4c84b91e48b43b03b1bdbe192c12d12230cda2c4c7a6e47003a83a9bdbe1c5245646e15302fad0e0738b64b78b743adbdbe1a6a4d9160e46668a4e383b03ac8b46e04c8391bdbe1c1e46c760759120991930df08b35377304d421ed4aa55c7407d476e73091c5a40320586bbd1aefe9b2782a933c7cef4f4b122e22f75d9733cf4f462278bc5d865214f2a055c4aad1e0df519024717de1f2ec40edcaa86cccddbb6c25725645746788b46e08bed59403b73c55b9d39d33b1889d9ba77bdbe1c4e3784dc8d5c9b19d3cf55ca5eb6e609011933c65f82750e9d29a850c494a3201e5cc1d30748e48174ef6f86aad373bdd8c44e6ccd1d23640c1b0741d4ef7b7c36f089c,
0x1f292011faae87165870c480408c86f6f87cb92c077204c26d1235728cd2ab9ece88f6dc2a3533c574a59c623f4ce8cfa96dbef6f86d741dbc14dc1ea91abbb2641de1a219f23d32aed3fb6019d14aaf0780db9de5746c3d6835957c8401fa1f81903d447ea844971291ebb4ff9e1319ba03981553b3a98cf5a71ae952354805e4d333a8cf65eeec4b113cfa8092df3dde09919d1d01cc0970aa8cf977258d8548a4264dd6e960fb981551a42ee4b9bdbe1f2e1dab948d855d1ae8e31d01cc01fa5c5b15decb9ece868c67919258dedf0e976092eaf72e88c25251391beb44f44e17c0265eef03e4978e807989a9f7a6b2662e489bdbe1bbb33a23846df3bd34dc2a734574e803e5af4067de9ef6f87096da5e2681804dba001ff7d9cf10cfa2f8543c07d26642402428ee1f61f237c8bef6f864f6b43619d82b912b73a745dbc3d3e794e2b6ae523,
0x928558a5a494d5d38cf6bcfc25d111c0ad8ae93cce8bd1cf5e44aa51a8f787679d88d5b91e311394135a48d5c8a38a51cc1201901767abba3476ed1fa570d746194a55a7c3b714a6f0e7cc37303d5200ae37b7c36ba9b2944bc5543c4978c8187bdbe1aa60f34a9b4803bc954a536aec1b929228ede1f2e6ccfa8505a4889784fd0e7133a7ce3d7782a97ce33833a03d772aa244dedf0f97244618da3eaf3eedce9c6d1235726c675daea0e9b095d93e15e39f07c53852189b16402f82f04095dbe1ac25d95e905a3410505a91fa0fb983a03203b38975f787cba3dd39d74bc55474097bb726a1e2458c81482b931b3ea73d1fa4b0eba3f2a782f9c674ebef6f86354dc2b0d8d74c891b4808b257275e27a270125b76e3963f48b03d76570ebeb983a024032782574dbaed772aa258d26ee147a5e2aa3a04bd35231212320ae513c092d9321e61c61f,
0x35979a219f481229290fa1301c25063e088d1e0579dec832ac0c84be2715515ca46db4bca6ed747533a0ff0ef096994e36e15f9ea00321b0d8320ae513c5b300d1ba63bb25e26a38079c6435ae9dd92f23106406436e4a385fa471384beb26c26a3242b0a9a21656ba73a82ac1343b745bc2586c88efa6e6997615c6aaa44e26eae48fcd74a9268d51a8f6ac979f6d676e45efe2724623b986b69244d40f9313aa15d3f09a232a2868dcf11f7b7c347e6de6f82cb9d41316c1d08eab081955838d333c5f633a8ccfe154f8e7a3b2269f1e27364b02eab11ee697603848202b93111d47608fb1f94866e3dcab9cf29a448f1186dc47088fcdc0fae057d8d18ba898822d2a1470504023bfa28915c47d05d9747430f5f5a271d325eeec529b238247d697ba63bb1eba4bb928e53e30091c4df585fb49ed6de0e9cab920dcf29cc3ad63b748d5c9d22fd3bd730740,
0x10e0610999def6f87cbd592f3ec2edc6d1239db983a5d3b42d04e9d480640c494d37a73dd774bc5d3aadcbbd1b7a52e32eb99e4a63a5690768b63e04d4a1ca283d4e9dedf0d8224b24aa3639c3d449c8943e1a3e06043b44d4a1c3d439cc151d03b5b2592543b43b5b01567a600f86f6f87cbae741d46e76ba8ba0e9cba4d847989f117cabcf49029ac4cef5a0b428f6c23cc4f88be55e7a4814d62677b15917caa900f9ccb99e23f63fcdca4343bdbb79ca3e7631138f85592f3eee8eddbb36c89a29a91e25cdac4f2ab90759bb072ac1e77b7c3730dd94d30cdaac66ee9c954540969a13bcc71558f235943cdc25c35237315cc36a884834c33cd54f3ac90d68ab0c1ce61148c89188ab923ceecbcc8e5fbb33a28e7e07326228bf7ca88a4b463e1bdbe188ec911b56e5195c4ef85d10b28642122fb5a4d4cf4d455ce7b3a1ea5288e0524ae4d74eeca9,
0x12347a3f7b7c38b5689db096f963b52f4ac89c554918f872f7b7c30ef9723619b89c4e4bdb2c1b94a6291f2c3a65340960a53c42648bcf01f4999090890110b97bdbe1c3e43d4a346f0e4b04c8494eecfa10b07990f99d1983e93321211202213677b7c30edd71e08a39866df8a5fcb87c87a89c5546de1d33084c3077cab44b0544778651d18bc2ad954227684e41841c206212edcfa397b0917ca5252d25287aa7fce4b0d388f7321aaa4ce92017947eba03981553b3a9258d56e2585726ba8cd53079691296ced33872d94a77cc31092e46f4686afa780f868ed2a524b3210f50f81b138768d901cc022339e60f56f6f872389c4530c6e270a725fef94ba33147d67626742586623928acc08f86b042d743e47a3ae46eb861177b20398044673cc1eadedf0e2e76c25b75c89baeef0539874a655ef7c9712e9351e82149371dad87c87ac3c24a71d7d,
0xe60779c1d03dd724307c22fe89da01faeed5703e050d62603150a81fbdbe1c5536d45346e674907642b17819cb01fa8f03e2815bb832f61436275c8b9dd86480c0cbb56664097277de911faaa9138398ae48fca9e0b5d36fc1d1ccb0c90361f1c8a1ebcf618f92aa4bd8500f4c81fa3e4399a3e49a0eb807bbe39890062c07e8d5370aa403e7704cf07cb5d3990a1e8a433756f7b7c33cc4e46534c31392f6148128b954a655eb0dde1a318d8a521ed1c294677f25a2ba1d494c56d6908e86a4589a88fde1f2ed7c24a5cb47d5db32389c97a4b24a30797a38051d0f50f94fb6c9607ca5ea94eb8470d983e291b3b2189883e1d1238d55469c1f01ea8bfa25b8ac4c083c7cb6ae9218a9a63e1bdbe18f530c42a2ad3091c0d42b5103441f6e7a870f56aad3321233170f56a04d333a1dad77654a8ac19e2f4906cef6f863d4c32f4ac89c554,
0x4a42d866afc3cc364378e929ae7aae1352874770e72ef47886c1199d3a3e977e243329a2df3d4515709ab13aab0e610752a8ed1e60f923f7b6df916945d86e8f558730749321bb25873d573cf61d9f0fcbb4ce19638c84cbbd89c8e141c98a68a5f99134fc9aa6e9d74e8ff430ec53268f3764a4e7e26ef55c71047ef6f871391cda4d2a662502c3c8fd5dba747fa1876296d89384854d57313cf29a5deaac3982ee272329c850726c4d3e52fcca9c9aef4dd92c39f89bbd4015728fe7196290b0d773b5712c274c38cbb706622735def0ece0993ba796ada3c9f5775029087c87a6dd3e53d13e792e079414bd9b95505582a15b64b5922ba3179a6ec818f545632941f2e1c1206212528e5ec674680e37075319243824b92fbdbe1ab430c6df8a10b82150ad925ac915d134d799d90332841c8d0edc558818fb055b7b7c34901f09b,
0x48873d1e811da954d360e4dcad8bb17da1f7fe51ea7e1a34fe8fdedf0d1ec3378956d561cc1464fabba836cbf0a40c61bd837f7d3c8a7a062269605b57e6cc621e64ab89d08a6e6503b4590d9d03ca739f1355cf3d86480efb2227c1a72f61485651ef6f86d7c31bc4a8d561cc1b20786e539cf89aae2a68705b57e1b21c653844042077c67957c6a16fe292310fc95389d70e5001566da64b6e2a7aa00799189178ab6d3f8744a6a045b69b880fd2f464819056e6ceb21129424a4ef0de1e9d2a3674618482e7a8f53512f1d01d3b89abe27641a4019091fbdbe1b6d866e378929228e6423186485584b00ddbd8b6e1c9e4470afc365028114dc718cc10809db13bdbe1c4e4757619b72636881497bd0625560971df4dcf30ef0dcc0313ac850921e87a3462977a99f13b564bcfc56edcbb45efc4789c0de468f8ff42521623dd89,
0x23dbfe5267cce56cc7dee67d55890673054e272329c726c3a269f6e231455c63e08d4b1968e1f7b7c34384b06144b7ca739ea00d992224c506298fa2a7aa252603e8dfd7007d02b603f67fafc64b91b3a8f5589067306cd5dd42582272329e946c3b4f13c4bd1fad28d94b044dde535cf55c500a3f9ec39dab89761621a72c91490fb676272303e280a69c99d3b0e89a7fe4c018f9db9b88379fe324c8ec9b57bc6cef6dbeefba73c136c365a500f47ba039852c1f4fc8cd7cd191fa0a39f716cc76e62c8fc3943aa34cb17b03da0dded9eaa1888890410388711fb73cdca41dfd6d8b8c32ab88fdcf9da4797520583b92d60bec5a4edcffcf788fdedf0e272329a9b54c72628c5aca7f0e896cc76e61e73040caac1c5dcdc49b0bed19e8bff3de01fa4fab9485cdb61b3028a391089c8ca78a31138769227861e97b4f3675d02970b0914c2cd9d55c,
0xd137789dedf0e447fc3c6d561cc183a311910e29dd97997a771b61df35d84b5a43d61f7b7c38a061e5aef13228f6be1c3d5e6b1391b9373d5609712c9b66001b93228de12e327c2d3e9b0c483b5d10ac3e850bbdedf0dcea6d2515325ed3d71d51d3e9b09a55f51ec0570b267811813fd7cd338d47b0917d5311db69b13fd7dd90bb82bcfd43828e9601c084b6c40a28dd01cc01f11e970b09f8bd0155e430caf93b28b4d77b7c3c38bf096199c641d01cc13f13fa32f4c23d7c1f6dc2c2a0d7a39e451d1b89193e14804d5458ac07e87e0661790c31852ac3ee3f2ccfb745c4627a81dc930c3ef6f86e98f38c3398c849449136c35637c931418a63e8321b5ffbd3f13c2555e6e363ccfbd95b4e7b2912015f9aa7e4884aa321b1391aa6e4c23ba63ce7df5fc0a6c1e02264e6799f41fa5b981a41a32eec312a823ec7f4804d553d630,
0x17168a8bebdc29cb1f726ba538fc1efa258ab96521a38b71473234244ef6e447f3c46447765e65e9dc6d877c9ef6dad1df55c73099e455bab25c7eedc9446d877ccfa8f87a4b44fc99f76c206c4cd0d14eed26c3850133ef6f864944fabb6e0098426ecf70a29071432a53a23a5aefdb3f3acbe8770375125524ec1e424e43e4f66769429a61c44fedb31b9267d74eabb6de093f4fc29e714fdb155ea684494f9d33e92cdd9dd3768fdedf0daf873f1b9aa1c23e138791dad1570a912d2aedb73097a7e30831538a1ca23e3bb1253e84d77b7c35584b073060e50055c9b8d9c573f13cbdda3ee2c20eeca33646a6ebe327b5e768a33a7da1d0236a0f8f37a0dc931549281448778958e191fa66469433dc75c000f2b6ebd47adbb924a71434ae7ef6f87bb13b0cdbbb1ed1e44034651fa539efd3ee2452c5516ce81f9ed1a472f63119118602b776,
0x1212afe74802c66a2daf2f58209f25c77e4ee8aa5dc6b43b1f33ecc5ef2aa7645dc9fdedf0f9773060e8d9de1c548f0cf272362636297f3f7b7c3e5f96c2ab9cf5007b297b3731457e2fd54f2397bdb91e79b03ae272025c3a769ed5fa4b6059012418247117bbb45373f7772f55466e674294eef7c2a3e492157afca639fbdbe5f3e459512d25f5f95272f51e6c0eb8930099df3f7b7cb91479b03ae025c39faa775faa524b3202483048e02b83dd966ae5ef6f87bb97aaa30c6c9719b99d0f28e486a8fd7b297eed9bb964b88fab95157e949efa3d3de77da98ca428a1f97a538901efb0c14b2e4f95823f4970a39201889a8bdfa7d777e8e5eb5a6265eca8ee8ade1d13bc3f7b3f2ecdcdbd0ec61d09c4ecd6478955873060e91e9aeb5a47e3bf09c4ef6f873599e6e36ab0e60c1cab8715268f5004b0c4f3d13bb362280,
0x4de7f0bd188714a908af3088ed4eed67cbd79a40b82650498dc3cef6f86795dcdc6c4e319ad9d13cfe5ed51f4f55c98aefeb9136075c3bd9b9c3a1c2769ed77bb731012e47117bbb1c553f7772f66e82c29e29aabaefaf64a012f62866ed5555a63bdbe1f2f62c0cfc1fb618dab36ee465c8d81391d70ef4f6c0c5e1203bb1471c618d45edb490f5ed592f95dbb76cdcefc8fdeda3ec581bf6520acd232e5eba7d3f7b7c3f7e9ec253cd2dbb75c3b298bdeecd3f5821ecb76fc053c969fbfdea3de08d8a5ecdc944aacbbd0e5544fa7faee5d0fc8fdedc8947d7268f36075c04b373874edfa86362061454abbc8e1dd8af66a7651fb4fa3c0043716e4f61e8a38a8190347ebdedc4e46504fa923278fa4a277e7506364802a0618d198a45a4275ef9db5dedf0daf873f1be5c4e46504fa9232799d5724798a22f39a3c083f03eb,
0x36c7c081840431dedf0caf2dc619b8da0c2120ae0db2063ebbdbe183e9f8c31b2bcdc2ab23f1decb966607d6fbc57a9b0db1e684880509faf5b08621564a3f0c77b7c33ac8d95e6297ca6e2fb51855647e74c6d8ef9c29842082069a88d018ef6f8679619b8d8278337a452ab45d5f3733d1f9db9270c620923f2cc84419d3e9f58cefe751cb189de5bf5bef15ea6c36c79a1220142679dedf0c1b35d866e3683057ef6f87eb8d8618da9b0db212427659f17af4808848f8a61a33851bd7bb555ade547880883b99e80c66f063aa451b51bc418ba1ff6d77b7c3de547a6e36818e9c6e426aaa5682c40c8f83854426a18e91911a23023f61b1f851ee5edce36a378871743fabbf7b7c3de66e368187d428c28882d73d5fa5fc9369505fe9aef6f86ab9379bdcd7679648cfe17a310ef02279dab25bb75869f09baef7b7c365648,
0x1b28128436ccbefeb3444be83fadd2cd30eaabe758573bdd51559f5dedf0db098636731ad83e7550faab23f1dec98aee8eb0b4eb15e1fdedf0d9099218636add9f99e179514be0307c3fd139877670a912a1e0592f09f9feb042ae3f053eeacfabbb38559f22464d0f9626aa758668fad2387f5aea2c22915ca019f58178ae7d76178638337a4541fb718c48a4548c77b7c313b09e53f862c90add9f99fd155c83d550c9a5f0133296c7e029e8c9d653ee1d20879d83fd6ed4a9776b3e5f135205c120624804fb20fd7d47e87e0975726ba76a54bbb41f67af341fb1392f808ff3bb2154593eb12fb3fc642a688914c71013589ee2697995caf6d74fae83fadd2efb48a3aa2b9d630b6aa5d9d1dab25c7eedd1350483155c4f8cddb098e3d6c2d3145b82a18ec9c49d0e17af7b7c3d6c1fa59d54d8c796751ebafc67a2facbe578de8da174,
0x23ab3fded839e55633f04f066f48a556b18bab8c51f9db9550d9a47179b61a61df2a99245c7df63bdbe189e41a4926e33ad83e751cb9562f2daad6d6718afde63723410305722fd8bcbd06f0668f78f885a22fd9c88d02068bf61316a40240e906281659fe46e0ba0cfaa6ca3c40507eaad6d4afde54da27a114da18eaae67e278fd92346114dd794da55627d5ee5228c00d33be300626d90959fec6227c4aa8134e5f0134a63605f47175776ed1ec1e5c1a3d1ed592ddd1dba0eb769f0818508448ff7b7c30790661a7fce53cbb89c05921550da15b8229baf24d0ae4aac914c19606ba2df5f7b8443bcfd2608ca1a2263a37261058854199cff7b7c33ce7f1fbba4dd592e5e6d86cd17bde09e0cdf088598698339e7576ab99bbdfb17aae27c66ed8561fad85a628ef82a8bf7a2fac5832f24840917d0e7147e8bf54814786da2f,
0x3b7c389a6157291b5d3bb2a7df4b23892f2874960fb7bfa27dd9a51a44aa15a8016caecf18bc2fde99d7e545efa851280f02877bfa4bc4a8a1c7103d9efef6f869791889f0c269cab2f33d2ca4484f00dbf99fb4ff9cbb2d3afcae60067ef6f860f8304cde67b0845325fa551b342646ae47117ff34b277613eecd2352fd1efb0588933b4ff9ed32ba5821c37ca884e71d25e26650e2ff55d229bf3dedf0f5b07f873ec2691165648d54f8c6964272ff76544870eed060ae82fef6f867ed1757f3b0ce02593316ee2f7b7c36080797c07f3618dbbb3ba1a410ea41f5da7e838c2bc9553258099dedf0d5512f1865f01d6cd2135a31b532ac2b16257e2f98015df5b8591d3e50867ef6f86ab0c31b17e1267a552ae4be039fbbb1cc6b74b07cea8d221fcff7b7c360886c4bc55861d6e878b04d692870a4783889e471e83307d2666,
0x6c065e53c50cfd50585b25ef6f870c1564be5694b0e6db09db82adfdeb5a489a1fa1f86161b5a091f0cd63f514f6eeae43536838c86487842157bdb0b7984ae6060dd599bca5cbefc09ea55f60a8b7c3bdbe1af29bd8845866e36aadc39f89aabc8c3736c13a5651e9ff394f586914db96034cb6714afca9bdcf01941d87df5f2aeb1dedf0d6b9921869eadd9f5726ba77654a3f13eaec1b9b3e110c01798b7338fd476465032520557d80cbca18cc9dd8b6dfcfd503090d9fdedf0d90b37619b8dc22586915c934ce28ef092af6eed094bcc545338273284ace1dedf0e3f5dbdec2965e7b1dedf0ede0e7362c31b7446be1cfc362b767e9955c8499e115e537f7cd338a4eaebddda472fa1d2c8e24bca1d2583ecd7bbb3440ad400b657e16bf50850a18ae6543a87d2501e050eaff7861dfbf2f80bbb19935d3255c8e69f5bdfd,
0xdedf0cc2236364840880dff8d427e4bbdcfcff5f344abf538de8e5c83647f480579d1f73f47c54cb7884ad853fee090867f6f6d29f351f49d931b837b2063e6cfeaa5f399395b7f4cc6ff57d33233464d5ef6f86bcc065f9f612863323ca64c0c19a29348df5ac76c5560f39bd592e26a4757278d585b849faaac4f0dcb73386d84c8c303f4279ca92827ef6f870c0b50b89a7ea57e9b29e278d42adfcb48d75eb5a05721fa1f856e31a9b621a1c69780dce5b02664a5cc2d5f7b616aac9156186e4f36c13c9425640c4f6db8dcca071aaffbebe55c4f
]

private def stream7 : List Nat :=
  (List.flatten [stream7_0, stream7_1]).map (decodeChunk 11 256)

private def exportData7 : List Nat := [
0x1c090a1106b0e0c193,
0x1a0d14a540103070291,
0x1c3a03c3136,
0x88224487812810b0c48173,
0xb81a0f0a11a0b8221f2,
0xa346e14312070502246,
0xa34318501e01e0,
0x2950a343c0c3262,
0x513a071a0c2a0,
0x341411402030702be,
0x1e091824282202bf,
0x9802050d0318700c5,
0x3214658d1d020c0411d,
0x348a4121082200a6,
0x6781152822c670104b138,
0x13010408658ca2844924896318c104b0a4,
0xd70150b19478883831a30b5,
0x63850a80472844b105,
0x1c25212160609413113,
0x170514020e38e0c313a,
0x6170123a016d,
0x6b80a858ca3c441c3c3185,
0x5a12144a8208a4667318e0c31dc,
0xa290bd06b0cd81e6,
0x1452124108041860c9815e,
0x2e04217432c32c31fa,
0x1c19989d054cb06143216,
0x2f40850181821b,
0xe162810f419b00cf,
0x5150c5148442020c619ccb020a3,
0x2448a66201e8,
0x2140c28711a0228a1ec,
0x2a0409216c11210191,
0x90d1c3601f7,
0xa9a11045c141210203,
0xc712041040848280a5,
0x2d0102310c08a1242413c1ad,
0x41890c10961422211a18963208,
0x685282c13213,
0xd14a741944a8d0a0c3217,
0x1a2944303e021a,
0x3090624285008241040d3,
0x90c080424408250a041c6,
0xc29b8122111,
0x28b82944922135,
0x4089504428195,
0xa68468289220867094271331eb,
0x48a85826022e,
0x581428119306387810b,
0x35282148a851244506094a1113231,
0x486832e02085008104233,
0x5120a8c28114040b0243,
0x604210514104265,
0x8a0408c23086280838b960428d,
0x37c02c0860810440838a04326c,
0x528d065c08911418114ca3166,
0x28a0844401010b104,
0x51900820439c28292,
0x68a511e0421d0170,
0xb450446011b38614321e,
0x52341878120504080d4,
0x16244e04408192,
0xb444361425110142,
0xe189090a1101ab,
0x14114a48c82e82681ac,
0x54241c142e82681ae,
0x52821043c08a222808250a320c,
0x10c2300c3273,
0x3c02a25a3c33c0f3,
0x7848484a9228502295,
0xee03450a0820e2891151431584b280,
0x241104850506043298,
0x121d0a3242683194224b1b6,
0x3c69008a8951100c0,
0x3c2408a840848281be,
0x4011e0b0139,
0x120820a18a500c314a,
0x30a0e174112c1329c,
0x2d020830985094680c329d,
0x91810082245050e08b187,
0x1a29414144a8d0a0c31c7,
0x5b80682a00a00cd,
0x4221c38041901de,
0x303044086284b40b020b8,
0xc809450d027240df,
0xd300aa1e1204492514719143201,
0x2482218b828682848299,
0x161a02134042482c0,
0x168386a02221ff,
0x141122031a142ed,
0x230285d0cc180c32f2,
0x827c0ac1310a,
0xb450a1b0a1046cc5094531aa,
0xc38242068a1f9,
0x5a288960d008d994db4132f5,
0x194520ca1138462f6,
0x848f063c041902f7,
0x241131e0421d02f8,
0x15c0b0b8261861212210f,
0x306224450c6690a042f9,
0xa320542042c134242,
0x6a0a2909408881db,
0xb451131a0442242194c9484b1d1,
0x5041c094282851282204,
0x1214131e04a190248,
0x2123c760410225c,
0x61850d0089143868a1d0,
0x684840238a32f,
0x161760410218a,
0x78e5e0410224e,
0x31300428234a,
0x12603420a0684803c,
0x5094e184a2411e,
0x541302208a524141892023728a04182,
0x2c0a140903387061ce,
0x60e24450c6690a040d5,
0xc168044420ca,
0x7c1fc03120c8120583036,
0x484d0dc2809b,
0x16118142a09d,
0xd1444d43850425a0c5124a04112,
0x52148c681128451449182130bc,
0x69050d208e0b00d6,
0x2468984e04408123,
0x3345190244a536719143038,
0x19a2940c061134670923098b043,
0x120898f02e8268114,
0x2426818a30c0c1,
0x78286a2268b0842820c8,
0x68901831122291a411c24b0de,
0xc2300c3124,
0x5101a294d0106112225224243137,
0x150f0a141042114a50a0b13d,
0x700104c090240ca514241584b117,
0x78183604102143,
0x7848484204382682144,
0x15f800a003f,
0x1091418384a19003b,
0x2b025090a0c3056,
0x90a190250904860b098,
0xa24010084842428a040ae,
0x1e3433c6860ab,
0x8514414821350c48280c6,
0x87014a0840812844a5367092d1b0ce,
0x1fc00b012058300e,
0x63d028b027,
0x1f0c620c008228404a18cd0a13028,
0x89231206250946cac18444b02e,
0x4b8124a122037,
0xa11e088b4075,
0xe01a8185002d,
0xc2836088687023084,
0x5c0228d0e28b058,
0x24109021c1ca26084b086,
0x147a0a129ccc624808f,
0x3f801202418083029,
0x1e0010c28302c,
0x4e4884041022c68446030,
0x145430604a34284810e,
0x240a0810dc624044890941199c115,
0x1410410861890104304a64a08cd99b0e3,
0x3f8050410426a8250a082348480ea,
0x14ea05094a870c0e9,
0x1f812163182e0116,
0x3702821438c16071c0eb,
0x4209202090114a1046e31690b08a,
0xa52408a1111100bb,
0xc78108450482212d,
0x520a1900a0131,
0x39224084a190054,
0x6535c1508504822121,
0x272d024150140,
0x1451503063146,
0x6830c8128a5810638b0be,
0x18f010080424152,
0x429c48104225121428130,
0x380251a1d0a244a28704506315b,
0x128239a86811294f0c4638b164,
0x128d0cc458018,
0x114250246a03d,
0x28d40208d062108c066,
0xf8084a0a12042212b,
0xa08b40cc48128,
0x6d0704a1900ec,
0xa1e112a0840c30f7,
0xa39025050c4480bd,
0x1047a06f806b,
0x2808041202246850102032,
0x8410a0a1a0b900aa,
0x94686688071,
0x185c04b403e,
0x71041c5141411142204f,
0x7a05a808aa0cd807f,
0x320482514b80af,
0x5a246d1e38b4682734220d0,
0xa3d050850cc4800f,
0xe141c51414111422039,
0x218484842110059,
0x1d80422340602301c,
0x4f0e8288888a0c4c301d,
0x9e09a36144444a3070035,
0x668582210810482204d,
0x246860a044224104822069,
0xc0e81c2826088,
0x25b832220878410e00d,
0x12f1a0102251286388804e,
0x13c320d4444238ce34305a,
0x7f002404894a6c183009,
0x1be0250680a0013,
0x58d0444088a150185801b,
0x1a08912044251501858021,
0x3c0402010041bc1c3026,
0x4060a17a0cc0e002b,
0x150224d011450222060b0047,
0xb1e014005b,
0x42640910240cb8049,
0x121c538c560045,
0x1458a329b0a5428a04055,
0xa2c1332990489108805c,
0x170a40a1224c130060,
0x1a0a24294d41c58062,
0x1281034044894e6c6334300a,
0xa1a04e34288888e19cd063015,
0xdf0070c43090440838a043031,
0x2254248114442081010303058034,
0x101240409212160b0048,
0xb86102812804060b005d,
0x1bc6a0a23a0063,
0x940828c8112250c670c51c2014,
0x26005025c450104de18b2c3005,
0x2602890dc48c14124a9e18960b01f,
0x4701d00a0041,
0x76050d0671e0a290042,
0x4a68d4271a0411a331898102017,
0x23028041c1828680c3c020,
0x4a683142628649112870ca8052,
0x5d802687c044894e6c183001,
0x13c0c64089038343003,
0x68886c12d470ce268006,
0xbb004a08d0a1e044894e6cce343000,
0x1a341312c282226a718ce3c3002,
0x51614250a110004,
0x1e0d110dc248a2831b3868007,
0x383a1912942539451b666dcc104b008,
0xc083a1a94a129c222536ccdb984084b00b,
0x181028228d1450882c68a00c
]
private def exports7 : List (Nat × (Nat × Nat)) :=
  exportData7.map fun word =>
    (word &&& 2047,
      decodeExport 27 (word >>> 11) 0 (0, 0))

private def stream8_0 : List Nat := [
0x51d1b0f1957dfa466caa1e3265538113afde09c41cb2598792749350822fb9444d4d94c90400a6a6a2214614855d1137e4334fbe61cd9c33b7d315303c63491137e43322cb58f1ce95081314f313d4df9f62e01d61c232d4ba939020878839fe50a408df90cd3f425548e6ced7c39f04d3725ea00d8227504b813204cde70ce3395c29d95d3af6a8266df90c876889178eb5678d28baa7daa0e195d2678bd5c2f587a6465eab7bd31db5c6b8d3fae24c336d3cd26a1331336bc5ff4ecaa45286746fafe7f4888bcd8baa7c1f6499d3fe2f02f1df52611d626798298894c2b09988bad99e2d69a68bcda864f894cc7008ff45d45e1f9257175adc13018f34c528f18d275a23a8fc760fc3ad6fc8643bebdde82f60e5ac39b3b703541c319924463d0950eae8bad31d5fab8417066bb52c13b4018bc444bcd1137e433500e2ce94f31081314723ad5095156f3c2a888f69909989c2990,
0x520e58cf8d21358f1f644789a4d50d1bf4363e11d4db5b0dcf24e21bf21969653283953478e33c29019e9f3982bae56dadf99b6ca4032ea96e0534d60860ec3d54a139bdce9f1219a51351428ce8a419e9f59fe9f2c04c44f86c8b989bc632b0fd7ff3e3993d19707d92a15cb3c929933515914115443a856d2d4374f274542b6aedd526cdc09a9a0992e64d2f408c3f3f098d2a7fce889cf9a64f89204ae9fcb5a2f69e2bcd00047f8fb8fc8fc12bc3f5290ce8af3f9dc2226bfde2674c493fc4d3e10237e432ca8f56725d5d21a6738669e4dcda95e273c89f12993f99d3ac3fe5ca6a24801b8a6b99f140361f87e9334482773665ef1cd140855284d3066e5214fbcc3e642446c63dbf3f3c4a22a3864effcb234f18a68a6d419336cab33c5ef1c810788888d709a74b7a6a17028557f4f94725205a573f25233c94ff2046c6c4694f83c691942b6afe78d2890,
0x2348f5a7fcf240520901f9a836e6f4745c0900e7e4b665ef80e48f1cdbd3ccc4dae213fc7a8d62d219203556cbc43e43963c541b7e432aa4739bdcdb6a5e4a1564b9ba50671050a83d3d9fef178e29061ea7e5d0aca26818dc250d8ca7a73e26521364a15bf2caa0d4451010fce18b355f2bacc5eb69aca625641b1941b7e43307dee4b8e5bf298a0cf1c67856033a7b3c587a5d2fb4228aca0d41b7e432ffe79ca7b4ba27c24d03ea0dbaa4a0e2035250df90c92851d59d42b9ea68ff9ba4f49748e65dc1fbd52697a87f87e9853e2976506f72bbeb1f52172167ae4a1bca7992dd7b506df90cca637e66908a2b28349adf965b9bc714819e53ec407349f1caa989bcb1dd46e15d8989411e89f3cd235bfe7e689194f1250df90c8cedcc0bcec1583641cd9de29343e0a0ca004a04a1bf2195d67a4689cd9db69c421f1ab754e731faa7ad1db2f11c978e,
0x2b62946de2ba78d3ed9d47c51c4783c84a8eb13403fc013e23eef7254ac8591a919860a7bd25050697a6e66f733ba404cf3db4f43746e15c6bb589b7727c4a63ad326bedd065a4515d3fde38efbf219a3432e5f0af9bf3191ba0f197a818688f175ad9e41fe1fa615ba0f32f6dddadb5298819bf2193bd592e6e8e6cfaaaee688bd4f1626bdc974a636d464d39084dea7e8d075af321628c93c40c9a8b4c718af14c77d49a07e4228d075a2b05025c1b6b5a56b09650c9f1425cf899dca31ddb1298877d7c086e73c173136fc865899b6b56cedf99ce193706bb589a7c25736f23d6ab7b61e78c6951ca624893735b773240ddcf161e6dedf90c92e6e9bfaab0f3c634a9f290e7a7c2572ef77d1e3705ee4ba5324f28d0753b74226dadf90cd8d5fcf676fc693fde251cc3cc4917eab1338647a4f84ae1ac671267cf08c4dad1506a463285ea78cf7816267c6,
0x14c0b44b3de92a458858a33c8cbdf1553a0227d3bf31733ec62eae6045f4e813db9247eb8c39857a5d14b047d2cf4bc856572668f708307ea563d3bf21942c6e4b9a34a06847612acbd4f1f4dbc6f9cf0d5ff28c2d6a3c954f4ea3d7fccfa4d1788a8179a7bdf90cc1d42737a606fa432d160d678e48a902e9f742d4efc86555ace4cd4f879ddaf873f095529ee2eafe78d2788c15233880d61f75e83ccb61e4ec6c99c6a53e2266ac5735eb79264a64e63f4419ed1df4822fb51824cdc0c5eee4b5917424a8d420ebd132ba7c25732753128be467d6f6ccd13664d24e63f4011e21e42383d637821cf4d198e10930958a665ebfe5ec4868913d562f4f886e62070233e182df9659ec60a1b8e69b81c4255a5deb24697a9e9a7bdf90cd221cd9e69b9f133568dc7762bcce948c7fbf4fdede8131860b65e90133cf6d3d0dd1b8571aed626ebc9f134c95d7b91a,
0x18392e94c250a5bbfa99524872d24882d51331846392b3a057c22d552890b8e41e76a7a79a3c7ae94a266df904e2522193192563081be9483d83d61c6d4c5722e353dc774c256d699d4ab2908cb556249537e69c131fb9327b05e3bfc820c212886fa262299331c63ce250df904b665edd4520e5cd1bdc2332067e31f2e61089c3bdd14141544dc19e08cbdf98b825af873e2f98137670a67b665ee5d488e38169d0eff06d73c275ebde1fbf209b9c2737a60e5d4d2cdeeac9ec178ef98944d97fc9c6a7521af64fc156a4a58f6cd243c76a77e41325d56d172486494cd4c4e7b308b7e39d83a03cc57c233e491121cb49220b552890b8e41e76a769fa3cf94f7bf2099cc4f0c77fbe61486a759b9b8296efea7d3830accf9b3c2d5e7e3f9b6f4efc8661e1beb1c16bd0b19315e96be1cfba042370a67b665e548678f74f79e9d83a,
0x8cb6d77fbf21bc8f2f72468f2590063308b787fabac77d57c28648992a27a3fdd387823f1d84bd23efcd3fa554b066f0ae476be1cf87fdfcd563ce23a536785f4ebbe67cd986429e169b3ceae9090ae1dfe87eefb6f29c67cc7b6619385a6ea7d5d21215c03fdf904cd537063f2e5ed315388d9480e17d7d78eb54507fbf209486ffd8c5d5f1f9772447a2f698a1cc919c46e097a91f5df6de3267da921c1683fa91df90ca031eb37e46470fd08353bf317f4ea70fa60d4ec62eae67b9214038135846418147e41065b6eef90615e67dffc7e5e628bb8730708f33701193a40a400434effd3b25d29839837d2a0518ca4418974a38158e328f1066fc824bc21331c82347306fa5406fb7e43317049df27837037d46ff3683429c428ce5e2f0b308ffd2f5ecaf1be1cc20892e3da41e1c632f7e413ca65c9c43270b13ab25c7f374e457b,
0x1a54867dcf7fbb348407fbf2196dddfa5ad4e5af873e5493dcc7b0419f2f173db33393c0ecd34cff4b08ce0fd2cbbf4f40acee0af344011fe3f23f02521c4065aeb25d38793bf99894cd4e66bbfdbabb332c4694b91d77eef11dca104bddfefc867bf391dc29c9a9783ba61e36c39c3787e9dfeea63f4c28047fb633f24ae37f744043054476c264c3f7bf6de66b531fa614023fdb1a2d1f92562e8ea1ee8c08811e0d683e4a8907cee9dfec5545045610fa9eca60fd30a011fe45a3f2750f745eeff7e4333dc24e52c03fde1633a7b91f7e43290cdf608c195f054aa4b50fe4748092e50a94c9b0e7cba4cd21120c21310eb5df90cb665f674e82b9ae1ab44c3fd48050a92e49a33c974e7c8fb4c0b59ee476ccbca31ee96bbf2b50dc3fb99845bfbf6ccbdc90a31e38cf1a3c92b68c9cb4a93c450d12912d2272d74a6190da24ba26f194c4f4974,
0x39bdb0460e0a95493d9e3dbeab1ee48d9676e495d1493c776fb56e4925c685299a9cba5f7dbefc865af873e735f8d4deaa49ec2fbc4a525ee5cefd5fefc8670f3987ef607bd176eab11acf1afccfb9ed99a6294aff7e4336bb1015d59dcbbd72f7f9dc14a0bf34d5faa917544ede6c088857f7d261d48938971402bfdf90cf6e7267dcf6ccd30e63b314a24077f71bc5cbbd6014f61fe3f08bcfc92b3eeedf52b92ca12399bf219b5fb74803997b64c987315493da1306cf1678780edf70348934c65906c29f61f50e10e66ca66a72e1fa997b3fb977acee25fdba8ca505f9a65521bc94cd4efbedf4325b4f61bceffb75542bc4e193b7d008ff4cc1f91f8158256993ee7662f1bcdf90cca677fa9d2c59dbe2d0aa883c82113fd7b78de6662fedf7e432c79cb977ac9f9787f3fdae5555f94a3c5563bf1fa6147f8f330fd94cd4c753bf,
0x366698733b79a40ad5493d21267c66979942a2992edf7e433345299a9f7e73676f8b40e703680480cc1c7d94a0915c6c8d71af9ff9ba5876fbf2196e039b3b810a33ab2d61fbdbd11587acaebce5012fe15d8098098bb794cd4fbf1cc89df665a6f47345e28db398054ebb7d2bed733e6cf3c730519e2ff9f881e9385522b85734534828db2111cddf85734828daebc52deb5aefc8656a72dc15ff2bab76e6f1aaa55493d9e228d7b03d1e8c98972f6ee7f94a3644a66a65219f9600b4109037025190d247c499c4c57fb878a30f03447c87e9853cc3d03ceabc51b7e4321dbaf4a66a74b0736716806efb35c9743e85ba1409124105b22bad714a6715b4da3922647cb7e4334bbdcbdbb9feaa473299a999e1483640b452e5f7c11407664c6898d0fbed243c1a8f464d3c9299a9d2e10903628c7e428dae5c4fb4a4f24a66a74b84240d8a31f961fbf2194866e0,
0x8caaa27a5be731fa3da3d63dc3cedfbf21994cd4fbfb38b64d44690ae66e67b5f17d624720ae5954c117dbd4b2dfbf219c3ecf83552cdccf2fa49889cba27a4646ca589851fa2bcbb61fb299a9ccd0d9699f23d7fdffcf8caaa27a61f39b0a3f479c7ac7b879e1fbdfea72994b11a42d02b99b99ed7d4a5898bcb2b0fd8a48988a6b78ae44220045e2b9b87b7023d76f0fdae67dcf7fc8447379c2b4b2efe731fa3da3d6f190e1fc76fbf219c19cd9d5493db3733de293068513974c3f51ea1fedc7f9851fa92e3cc2982baa043cc7315b607b7df90cf6f299a99ce1eaa49ed9bbfefb4b228cc4f6fa15e1ef17f9a140e604b030fd6960eab6dc90885697f9fbf4b289f3ec381c34d3130fd695ac8ba1075e2982ba724f3f7e79a04293004b22b68e62bc4f9f17b0e76fad79f14677e96dbf6e52cb529808b5b05e4bbb2aa42f8a3695e67cbc5cf,
0x2fc56656a80256e90c91c5261d48f86147e8f3057347f3bd6b0a7852da864a3dbd375cc30c7f9851fa3d05d0a0cf3191a2da00af321656a4345665b07705ae4d24d098c5737e433ff396fb391de3fbc61993c1f12421838519d991e89e4babb6f852deb79bee2c2ca02a57299b9720c35c4b9da61feb5f0e7c3f25abf6ef19f86729aa6a047c25d9088e4f39dfc2f6fa1907d6f065794d14c4258385189f0af0a6794e077bbe73d5d15515c1a095995aa0095ba4324714987390f90eaf30ff494df710fdd78a5e88ef25df90cb070a319e18d1cbff9f1c8ab0ce43f9deecd0cd45dc296e1876f66e998f587fbf2194803960e14633e0fdfe07b373d12ac7ad9c87f3be19b85b78ff005488fc887095018975f5f48a36fc8668d1bf7990b20b5bf5ef9fcee3d3b4f077f4d7f6317571463d5c91a52df4b37b8143f57fbdbb6eefe1e57ffccf91e9ffcf,
0x250ff0657eb62b96317571962fc84233d1f0af0a698386be7a043c8f018043449e5e7bcc4e15b4fa57c974572ac9632c5f8d751fe85ffcf47c90886860e1ac976f31412794b09109655fa3d1a152267c16645736f3204de6272268f68fbde77e4320e3fb391de72f18647c49084f06b8c3d8385195d11d95c1a0a8f6f2e26147e9dc13494e263196df90c838ae2401c948d4ef1e019678d2614a0f91833d567e8f82b9a99bbcc007cb64221a22632c32daef4351ae8ff30a3f479c7a1e316243e1e0d196c3f825203a9141145279334aa95f196d21c204bccf62268871d4df965876888549dc57c659b696546979a667cc830cc8b60cb6e1e8f851832d084fd935196df90ccdb2f25b21b90ad88b08c16b90396c8982635b830e30c5ba1967a85bc4b25be7681d81dc46c196d766c3f7e432c1c28c1527e1da1c0cf1bebc0ba8ffe790c8a4842aa2ed3b35dedba0a15c,
0x6ad09cef918d0d0fe8f1a4c82a292fd7473c460116461a190789cc7564b2f82fc6ba9abfc8b11f234233278aa931ecc63a8ff74493c4b2f3cf731ebfa41514a4014645e1ef98d44e88dfcf198f4ef6721fc3f8647c4ab25fea39dbce0caf1a01fe9626147e8f324b9550f4183b128f8e74381a3446682a0c7036071e53f5d48647a33e60ede4682731fa3da1ced22c89e8a28a016cde75af873e1fef317571ce33ee7bfe1a06585405437065794b3af14d0458385f76473b4cf88b228a283f59a806e32aa839c80c87c2a02a1a15fea76d145140aa98199a8cfebb7990210e44e44d1eb1f6459aa5514039dfaec514504cd1066fc865a618f39b3b7dfd1a6978b9eff36419606c7509f41a95a9a8de77e432011feb3a1f21d5e632dbf2191d4396fa0d4504d44cd036c94025541ce06f5dfa5cf654987449800ae6fc8659c8ef3978f0b23a5579c3fd,
0x12813f4f9312f010ae92ed2e817e3292900eb0d811d0d86a66c2d1a1316b5f0e7ca6b85849306c3b44b49c13e531c5564bcfbfdae894368303c2b40f04938cf0941fef17544947cc7a86c830e83d23090898c9437e432d7c39f39b3f0b0998ca691f033a5ee4ab093b7e4330ed12c73271ad93f0549e052ffabcfb5d507b8fcb8a8506d93681c07881ecddadc714844446d64e3d649c46090de71c0d820c7e1cfd1670a9816f1fe6148e90c9d324eda0ccf8ce86b41efc864afc199e1c9d74d7507bf2193683978aac0e011853f4798edf7137b0a3f47a11f861d06475578aa88c381a86516d7991d68650bc2d592e111ae15c15d08c369ff3d1ca9263d6bcfd1770be7a7ca90c3378e06f06d7888150df90cbae37d7025e4adbd2ddf1501c0ff91815f8398c7f8781851fa27c2a798ad8718b0cad4b08accb045f84ba1907a24,
0xdd92dbeab521d490ab962b5d3744cd8327e4b895875105992118a2206a58944a0f7e432b6886b44df5b890a73c5ba05512266d77e96549639ba5c186110aceb283df90c8d42e637caf296fff0e7ca78598e102122339f51741feba8e5d228351a3519f26075e69a1a8df904ffee3c1d064f90e2f047c63e7c2e163389ab6ba8447fab82ed2b15d0bd89f92e1d48a21a89f42661a8d7085a20b9182f6d7a82f0d2cae16ae3f2fcb8f7e43331dcce4c20b2b68330ca69f33f7c2b1f12e83da0f85ab8fcbf283d6de96efe6ef9854941efc864701bf044504ba941cbdb2d1764991d7ae252c381acf4e5d0ecececd560ca834afb5ccf8a5b4df7129a294d7a2d6ca0b7e4329290c06b072df8b3a94861d339ea9c899e8e389936832501accf7103f826784c1ff1b07fbc5d51251ea1f31b20c3a0f7e4320e095d6dd9d6eb1c5210460df,
0x2b23a49d31dc6f98f545b84bbbb3a9301287fdf30bc19e86c0c378bfdb21252477e4969e89173226380efd2db79197b65a267c52d8333c8cbde0cc72f8ffb6be1a2e29afde9ea51917458911fbfde8cc05aa53dd0d44243af2b83972ba3840cc6be63dd24a32246845bc5220a4b46351bf219198b3b5f0baf4e114d33d1814d52e866360c0a322f0e911095080bb198df90c838246a1bfcbe387ece5564bcfb6e4897d2b816d2ba15e52cb28f56267c64bb34233015da645883461923a6104bcf98661921c3303413997b1ed3580cc6fc8648b2cedf89e206216a584123dc3ecc337e43261072340c2a1c18468ea4511846fcd3d065d89711fe8422dac760758bc96d6fcd3f2f8ebbb148848664854ec283df90cc5e637429ea6fd0657ac96d58e6f490618576991620b45110810b48a1e1f723b398d030b2316569efc86683,
0x2f348069e8a28a01abaf2e0535bf21960e0ac8ce6ce7804c9bf2380cb564bcffea5f9085ff76a570af8549895d24ba5a28d246f334e23a4799994f87b2476676be1848d40e06fc866975dce6ce780361a530534d34351bf219a4a6551ffce57a92b177af857ce4c4900d3c3599d75244782f6f81228e75d02b68425ae5665c45b079092c56c99f7e43346872dfbcd06106a5c2477e4320f045448df5d45cc899deac979f68b9235d17c3fd5c1ae15d0efbf2193b9cb7e5ed978e264766131b14f94736e8ca9734dd79b42b6bd4f11641e2b34b289e4b317b3be9282774aaf7cd748c8cefd119884a3e62b30d7309077df90cffce6cecadf7aba2b842106717310331a77e18495c15e62adb3be855d7bd6391e323df90cae61d776bad2391689ffceec8472dfbd857ef5d438e4f898b3d5ead9788d81df497a24c123ff4f8,
0x6fc866ac979f6fc213583f92e82ea48a1326fc864991bfffedd909753b7df90cc24980e715dfe87bd51f1e2db4aa264df98b825f33fe4fd3d48a2e842106716acc992627ae51a4da91c79090c56eedf4ee778ff44913264edf1dd728e051983a88a5e15f59b44473c69775e4229fb7cf239f16b264efa47417cfe1533a6cf6e4bcfa3d76fb1211154b91d6fc864da13b8e5e215908edc98aded3c4754ba9076fbf2194f839c7798264ab25e7da33d4e48ff672908262b791d0d021c13268641c9925ed978e9ea7652fa102618ef3a24c9bf20967278c8479c98aded3c474a41d1488bbdbb17db855924a099347588ea4e2aa1b11d6fc9de9dd717025e4c91b90d0f1a4c62461ecfbae775101eb5494d1df5202c6afe7cdd1f0ae9a820f29adf90c83b2ae644d3e06c0990a6a46af3f085ff570bdaba1c32bb1326ccfc232c575469e7262,
0x2ad351e432fb588e1c023224a54253c1e41577e4320ecafe828cd34c1cef9cf4f80ab27ff9f848cb0368f841957bcc810871a7a271048fb99a1d021d018f288c89295094f07939fb2044644788b8465bf219a242bc89b4d1cb7d730993b78c8567f6499e7fef59fc6cb5f0af525579e9f26269e5d4a5cb40659369cb9eb9f01cfdbed1a15b5e7eb8a29822d0dedd3e3b7df90ca771cd9db32f78e4da68b2e33b6515d19f3c52b0336b5707fc83ef6530579be7a7d1e0aeb60c23420a0a6b7e433170493234d37fb729a84e2a5708f9438d7af86e6a85d45742b65701960cd36a6319fb7df90cdcb6ce6ce1995c6fc8663da450e6ceba0198eb51a4515e656dbf2198bad67fdf31ea1be4fb212db2bb3e57456d15d16b95c2100be3ce4c4acc997ae4da79056e90c91c930528432dfc661d37bcb40a6b7e62e09ede5ed94da72e65c677fc33c570a1c3398fb7,
0x4aa570f3d3e4c4ae8d3cd514bc9c7acef478e7c99e7ecb64cc51a1df7f6aac77e78fe77d122e644cea9f18ef31339e22770465e9b5fbd99d369cb8230f533efc8665e6d0df78ccf0dd0f4ba8b2c11dfd65164246ac973d42aadb2da2d71772c12ed2c24ed2c30ff2912943a733ec1d1ce1d52d13debcacf3b70abbf2191fd6b0bc8ad9beb5d24cb68b6d23b8fcbf0e7cbcb97d0c8393febebced26747a25d5dd1395bbadf33efc827873f09a2c6ec2f4bbfcf4649113f533efc86632c9bd61e8f10e6cef1f5b97054ed25f4b9d52aaac979f2c43aed3e4c56f94073e6c64c9d77e7b7a775c97f3ceb1b8ef90d0f161e6ca75ceeb9fab99135d63a95e2e02d627c57f196483f7aaf53c45599ffef984b5ddb1a45cf7b7c03aefc86573376755c097a3e93c39f848cb1a20d959dbe524193bbcc81227104a8d05a8fb99a1d02788b45ac,
0x1558e53b9b32f78e35c68a6d38b32346c05ab851e9f7fc4b64a254c3f7b84a791473c661af575c70341f4f80be46381bcfa5bbedb8e01ae3459195c15d083263e15259b31787478e7efcc5e92409ff8d049478c59062401d24153655d9f69868ce1e21fe892091a868e089688335cb82a910e10bb5fe20cd6be14b65fe72e708204df90ccbecedfedf85abcfc227fd5c0af57406e4b8e925a15e15e95f22710495516a3ecf5870342a4fcb43840ff49f0fd05c572172aa0db037bf21998ce6ce2aa567fcc19fef1c195eae18af1cd94678ae92fa055d8abbafab29edf613c39fe1c673fdd252c67c4c1831577e433190a99d1cffdff9f4aa91d556e795e27c03fcfdf90cc5c991bec8cae0ae8d51eb72e27e233feaf12fd33abd05abe20844e2090b503fa011fe52499f55f28d0ebb196483e5797af3de3cfdf90c854cebfe4c872d9646,
0x57a3a8ff0fd4574bc63a7c21752e6b9f10e069dcd71a29b58ec8d3d0cbb8758afb506ac925077d97a773393c4ee381564b6b0457f241a2275c23bfc5ebb54f496927d1ec495144ce3babcf28f79ef1c82c23bea1545826699ea3d4b51196fc86591a33acedf570f3aba34f3542bc3733917afaf57a9e43a8e06fcc6daf873ee1d19cc998e4c5e7a7e8893e1a7a8009ff5d2eeb9dcac28f13277df90cf3c1dbf044ba8380438d16465705d057491457872e93857a8d86c91924b45e1d32521414d6f14b68e4bdf3f68fe73ad3e96c418fd14843f7b8b0849932bf1473c03332c01196cbc87385ab25e7da088c3feff78e0da30a498fb3f21cd4790910614c7112f3eff78b0d7ff15e3a9f2bf06565c19ae33c21cdf90cc9d041cb5d1cc1884b7e432ae0ba073676faba48a2bc13feb57affa794ceff57c67a89c4123b655484a3715c419bf2191c0,
0x92a2c390118bd452af8ecf623bd16a3ed553d65574718958a5b94af22c1c847a408e469030360de9fb454666391a9995f831c88ca3e0e366e42040d150492a42e4c48e368367b07a1151659086d2d55072312a31158492a430f371c8d47a33e5940c648b15507222b0feb334cf645174282243969a4416a81b5168f208c5ea2957c767943a9bf219216210b3a16037ad6082bb4bf8ea5042b8036ae8bfeaf52febad4997ad62ad4870ea57eab8578543f3bd33c793e26639c5ae08a5e52839d7fdf90c9d159c223803fc3f4c2a1628c5e642c6bb327d0bca67bf2199dafebad4997ad623d38f19f11937ebf8caf3164b844e29fb0ee1fa678f27d1e43a94b078c3a9a381398ff0fd1ee4577af799fb267b1e91e54b0381aaac771c035c68e3b234f43872b858aba3543973753cf1df7e4320f2f396fa773393c55628e4c5410ae0ae8d51ebebc9f3b4578,
0x5d4ef933aaf18d25932b7d6dddf82a4b66b714c7afcd73f39d99c5d77e4332f820396fb394ed460dc542dc932111c4fb14683aca204ffaeaf88263603ef33fc1481d03e6e55befc8641db7a5bbe1fb7ebf556ac979f43e271ac15f29a22195e95e15d15c2822112cc7196fa11649d157fbf219695aca06a105bdd684b9749cbad49afd0bfb8dcdd122e644f9e3f9dd7f689ae32363cf42b838758afb2ba476ac94e12514ba0ff7b270e5cf3ce28dd5578ef4320f2f368518371d8ff0fd30abfa1621412642238b1e8fe742ea0835c6d95c15515d02a17d387acfc8f8803cabfebbedbd2c3fab25e7e9517f5ff7e43315072df8ed560931c5e7a341d6262bcd443d64fd5f104079fe1f30e872c77bc291867c93bf21993a39d5bf410af4ae0af0ae957efc8641c3fa5b6eefb7eac979f5fd5588689c5d41d457c57a578574570a08844,
0x1450319436394af103e542cbfe8641e5f041cf646abcf97150a2ffaae0ae92d1cf29ebfd66351047454bf3f6ac979f6846b8e57126b0704286afe538c68c611ca9f199daedaab9fb410c8cd75742913df90cc1d2ce2e759ce32e2abbaefc8641f9623396fadeeaaad1368a6d3232b82ba3547ae240f115e022af499c755be8641e5e9dd040ce428cc1d4453b06fd69f115113c768ebaa70347fd4d495c4e44f7e4320f136fb459195c15d25a205a4e1cbaeb1b1124af0af47549618d3375d97b3903713d0413b51c542a643b7f1324c843ec3a76fa7ca1a779b621313da5bbedb87e7b04bcfb8060c73a27bf2198f29686faba2b832355c1e42248751d69a4216a2bf3beadd558eed14da6465705746a8f5c481e255e118d85be8641e5f041444ce49dca3ebc9ff5bec1da55f03519c90d9f3befc8641d6e72d164657057496872e816938,
0x2ea2b82e81d57495d15e95e333df90ce6672e9a49a943538038544d5c39eae8172d02d452a7915fcfdf90cbbf10873676fabc2bd2be20a2092080b50b56fc86733368396fc114ed46ba8438ab04986ab7e67b4b77db7edf85abcfb417fd5c0afc1aba18d4b475ebfe67ae64badbb8048266ccbe0d1af68b5f0d171340e46fc8641c47cb6fadd1ed164657057496872e6fdd34935cef0f113315e15e8eb211bfa5b35d9adf4521c2a4212da8e7918cd7d6fc520f1136822dfeaff4b148df90cc4946c59dbeaf0af47518d25932dfefc865b777ce6cedf3a457857a57c4144125557fdf90c83addbee9a4afedfb459195c1cc15d25a1cba058f122413315e1f615e8eb2104f1bff0b1f66b7d0c83cbe081bfa22f5f5e4f9dd1da52f460634dfec711e26ff5fb7fae14e00bfb459195c1cc15d25a1cba05a4e12da0a9aecd1f1a11c50f5762,
0x198a632a48cc8ced0e67bf21b9b44ed46b73662820fc92ab16f5be87eefd2cd7866570e15f395c8979f47b422cdc7834fd8f9761febbf4b7d898e478d0cf9afaefd2c752638ce84acf87fbf2198200fd6e72494f0558ccdf6051adeecd4770a7002a42976ab7d6dddfa587f564bcffebbc9aee00e249fb1f2ec3fda1435cd7df983a0dd68a5a27696795d15c0753333665d61d05daccf6083338e277cd7ccf4328507e14beaac7536df09919d9f1d0df90c83c103073370a31cb7cd738855824c0d4c799e87f4b6deac96d05fabec6f329ce086bedd472047cb5bf3da2c8cae0ae92d102ce5cdfba6930d46b9e22664483ec55f2111a1bfb5b1fcfdf90ca3e5e73cfccdd34986a89ab82ba4b40e8149e227855e7c23bfa5a26159f3f7e4320f93213feb394aa88cabc7c8631d0df90c9b42772ab59dbef12647d869e6468ce,
0x3e4322fc46072df789b40f33b31251b10288105ce3a1f9cea047d263ec45fb48724208c1258634c9186d1fcec28f33b3124c7b853375be1f814230db89bca521cd36885c7c4b7b8c30bbf219a5b6eefb0a72df789b40f31033e926763c292d08c31cea33c2b82ef92f6cae92d04202fcff4898ce82fdb31bf7424267a4fabbde15c4e81036fc8658539b38f310318124b0c6ae117c94ce8d5d09e25a385cb92b20a85f985d7d89ec81a34386124f040dbf9b6592079b7e4333a851cdf2104cdfea763cc3dc6e08902fc2fda3b84703b46d8421ad31975b1f2590578e5a8e40df0d38ff44b84706fc99efc865f627b39b3866ae0ae92d0e5d054c7b5d9b65fb8a3276fe06b98e40db4b77e339f3a636177e43747cbd6ee9a4b803854354100ea6669e0ab0528a34c7715befc864740e4634aa1f21d4dab25e7cc01a0976e249f8e86d2ddf7d8,
0x26d344799d94ce890a7e8fe7a345d475c7a0d619218b08694da281d349249c4ca57bf21969bccad8928da0e5bf14513ca96bc75bd71c263d2b53628a4a0a0a87c8a1ec82df70fe87a19991309107a348d88d13e87a37e432fb121072dfa7e8f4689590ec2a6d3453b079b02ec94b1214bf458ffbd3c87a19218b08694d9061d349249c4ca57bf219bcce5bf14513c3ac2d8384a6c514dd98ef649f83d0be8a803d1b3bb7b2410fb2fa344ee368216b7c5444f3624702a643a56f7cd7202257a4952f36878bec1241246fc865369be113c4394f59256fc8665e6d09dc72f884789556fa3d1a43510b41045444f4f74ee27c2a695b24ff89236ac979f2647f26b082082423cdf95b86ed117e74d25c2a168d619231e764609c8ab0439c198c631f25befc865dfa5fbe736730218c7cb4693c95460167b4e3fd12f0ee3784611186fc865f6198a63392a449ef7fdfd,
0x276f17d8352e79ca43751145eebd3d70e7e8b93fc54ae2bfbd793feb72e88e47c0d24370ccc4253fe7efc8660eb9edf8dadd671681739855a224834a5a49dad41a757c821e2e64badbbb7c024134243660d33eb7d7d88525d6b7aec48442436f29d9f7590410468650a0e6045f556491bf2191f8b3b992eb6ef77804826834e1cf93418142585df90cba69272df3481f8df90cc2a2ab1cb7e775f34e5c051ae11a64292eb6eedebb12110910004bcf89cbf0822081d71128cafefc86536892acfeb3c43bcc0bae620f113c8410f5fdf90dc72396235ba56e9a4c2d1b363d113a68f978ea0f43ec0fc12f3e4793747895f089dd2df5a60a5a789ff5d181dd18d52e3f1ad31c4e650a51c0c1debe582677511c6354b8f46fc8664e1cb9a2c91673c44cc3bc9dbae774118e09086d06662368326f01f88c274f7e432aac72df2484ade29d86d12f,
0x1f3a76f1ab1a0478ff124d493377db7a587eaae3a210e81800db5e68801fecbc83496688f345fc463e4e8d322abbedbd2c9809ef7105455467415262d9d44fe32334f7d21c4c1d7b072d1384214059306bd814b1e71306c6c3b22aefc864980da0e676f17d835cd4b1cd711e4c4efb6f4b9ee47ccc55258d00e7267832bcc69838f68f38510513487242238983a8f4f8a31523376b7eb2dee184ccc27e4c5bf2192823935ca813c8a52bcd7df90c9072f39b3b447988227699bc5920d71f60969df6de96aa93022139733d5e70e411546522f89306b1ed6f61490f1c4c1b210ec8eb47f12d6a2345c10b267a0b9033bedbd2d33208df90cbb272df8d8892a3f9e051020b9c731f0f82fa190720874d261aa16b1e889d347cbc7507a1f639e788778eb844ee87a37e432aac735f979064943ccd17654c14ba3607588237e4329dc6d072df
]

private def stream8_1 : List Nat := [
0x2e4cda3373bf2199da66726b8aa85aff21c0cd0275fb95309f739f9565ceb2b09db724a8bed3843ee5d02d1fd1b11243ade7a7d1194b9331c27dc814b5db25bccb5c227df90cc1d7bedf59c5a05ceba92430ab44b490a8b513b34e13b992eb6ee002099b3068de9efefc8244ef17d88525d6ddaec07f175e26caf21a941005b293ce70c2633a8393f13ec5c3f56824ab34a752c511fc18fa0cc78be87ead0acc288789120eb844a7930103034c7c1567f1251849df98b8243f854568592908566590a7c5109277c43905d3194b6bc5f43f85456859256659014489082e297a2c7c1567ca3093acf5eb4c0144d72e68fed8f8160ff7e432391cb391fa118f407ee9a4c2d3851b3638a27bf998ea23da26b44613bf7f638887242051bdf1f21d418d1ed1f7f65e6b4d11e69d9180a20a2682f210318f90a26fc8641c510e49215c15d0988da385,
0xf46948c7c2c677ae92996364c21e8d78ba4da07535cbbd63fca2849da5429afefc865beb50496df7faf9e243d3a79efb1cfd83a24d592f3f99d382d32ba2cf2b841e12761fbda3d667ac8c52ae009574a7065687dcbb9feb1fe4781f15ca998d72f0ccc4253f24e9bccc121af3009f82a7befe33f2144dabb420277e4332f20e2c2ced1646570574b98b8c627cff46a2ce5caed4e12fd2ddf25c12cd4bc5f9af431f2f313eaf29d73a678098ccef1504e845b28cd8862327b98a90d0275b71389f5331aa1cba2facbd4e0e5d1b09989903d259d34933413efc8662ee9b3d25f604ea2ce5caed4e0d512fbbf4b25c22cd572bd0bc4bcd29cd76773b72678cf53b4cc85a3266444c7ac7eca9dceb2b31b09daa37f72e3c413ec5d459cb95da9c1aa2209dfa592e1166a98c12bd172a98bc5f9e8f3f5e663e30c9f17d,
0x3e432c8c736757004aba73c3797c040ea42e0f425514d5feb3b269ec76366de924391cc6d090d4e53b1cca3ee7efc865cb8e5bf74d258da240f11332afdfd33837df90cf3e530e47507a24e12a875a8d11f15038442cd79cfdf90ccbc798e6cee5ce90df9df3a6929ed1c12af3f7e636b794cbdc3fef92f3e8f5efefcfbe1b8ea0f449c2550eb51a23e2a0708859af3dfd978f37bfefeb3737043d6feb7d87ef6e5cf402a99d7be998318a83d10f963fbfbf219691d6f390e731500b8e1256dc4e94f6f7f7e432855bfbf1bba8e40fd08f97723a90b9cfaf9245009215c15d29c15d9aa1df8848fa0bf5eada26003fc36c85d73b19c318f97afafb0c292f3ed11a01fe4791e45828a38f3ea4b95e15294c6822cbf6ebce3a8c7ae280434cc9995e6281ac8d19cae14fd1d5d29c1aa27c985de79242b82ba32b0f453835436fcfd1e825e7f33,
0x25e3a895452794cfad2d04fb1718dcb84e29096d1b07913efc8664dbf39978ea25514d5feb97e4f5cb9bf4b674d25aecdbfd50ca62877e637298a19686e0574570156ab25e7db72111c92108752041a506d89243efc86611a121bc9bf4ff9c75943a53855b48768d592f3f2f8086b01d48e21b624c226f209a5bbf375caaae0cc6a2a1e2a26a322aca13de50ea611e204779d24f9c93b15c6842e5271d3bbf5a5bbfbc8db6cf74683ad120789150f1517bae2aca13de24efc864879381d4394aa80817ef5f85810a4c3510fa3ad46915038442cd782fdb2f81672e21c79a0a8501adbc9ea28f4f28c7ee79875bc6778e4dc6b94921f53306384682a17ecfda11d2c7c691e487d1406b28c47a7de7595e8dc95ef3da118f140d8160df6352123cec78d606b9fbeff3e5a15796eae8ab8ae0ab5411efec3f7be792f3e8f5cfd,
0x4bd1e3a853c2b9a7ac13a4b1b1985151636d7858255cdfefc8662f02ce5d27064c73676f856dbe06360ef95e15e95f1051048708fba6a40a3f6b5c878c598d9e2a1df90cb7e72df97a3c7521723385fa8f4694fca621246d932372e80b2ea2b85da7edfefc865cb8c98e5bedfbec42f10ea1a3d1a53e0da1246d932372e85520b6e22ead1b7faa194c06f642212234a71b3f21f7e4323ac1d9cc543c50e12134e363a792877e432f1749cd9dbf271b077c75a3abd2bc2ba2b83264a61ddbfd7ac6de4f7e4323ad0ff9dbf150f1438484cdc4aa50947affbd937663b3e2fd1df7e433efd9c8793968574570646ab25e7db72110b8a109c928f0203a8d8077a48366d1efefc86542736713d592f3edb8d60e488f3a41d44f0932fade55c05215d24f7e433579cb60256526040da13babf9dd2ddfa681c693df90cb231cab82ba4989c63,
0x113423c49da7a2aa380057dfd3346e7fdf90ca84e65e8f1d485c4aa29140f5f5e4fc230c7c2b9a68f3f3cd24a79549b128c1933fbea0d917546f47bf2190ec5fa8f4694f9cca621246e6d932372e80b2ea2b85da7e281b27102ce5d0544985e1b614050b5d1dbc8f58d0b37c8c76ccba3f74ed43a5308c31c2b415025cd18f7246b1b6df90c8a03ec59dae9f472d2ffa3d24559a071e33493bc508573b4f450ebc5d2fa4a1b1e183c3f3d59d9bca3615c18315d0840fb8b8c783e4aa91277e69efdcfa5f9b65767dd1346e218fbdf90caa433e59d02f6c7787defca85f4a1193319e0a03855c23611e95d1ed88417f67c8da875f48502c785d74728c8d8fce4c943bf2196ffef5bcb41cc6d5d15c191aac979f6dc47a72447d0f311d4a024f08e65d625e6f9bfdd6fef87afbf6f70fb7e4bcfe66dfeb7f08c31ab867eae8aa4a1,
0x1c26defc865e2e99339b3c7f1df46c3ee6869703e052d7fcdb2444d4c45080c01474ffa3d13db6c138d9315518abdfd4cc52e1d6d0efbedfe8e5a15d15c0b7564bcfb6e39223c75217a7f0ed8202a9b85b294de43c62742f796168f7e4328f5ff6f8d5790be040cc21d0e5975a9903bd0c8771c53f92554871a3f1ac663787ccdc2d948e4b1233bbe5913fefc864c69be57d2d1ca16304471b5bc9932531b80558b7a192de8da3564bcfcbd1ed603a90b89e13f9260f55231a8fc6b191c66c08d0a4e39b427a4ef47bf238cae009712574a49b42774ec5227b8d92a4a64a30e36fcc6eaa5639bef2ef8e34a646f8f3a80b1c6d1be555949e2a2b071b6240f1102112aede74a1a926d13b4f4488652c4c6fbaae0cf1093bf2b28f5ff85c856b16841ac671d3f8fd421119e7f3c44ea26e9d8e727a46c2ba669ff4af8b0102a1df9,
0x34cf3225d62166be1218a2e4fcaaaae42da57145c9f90c6fc865faa93ff96ab3b7d90176954905ad9ef0e2b1e2f85e3861d46cbf010b6fcc920449787287c0b5528db8732032316919e67efc8647a070acedf4dd548c69900af6a8386394574e88455c0ca2120c0991a9331c6d521ef4cf4c99d226f1f565d7897a26717991e8b7aae3d1bf34e0dc0ae91b5706461d6df90cc1d14d9dbf2f20d45a36b44dc0b3c38c35a5b2e62870dd11ced3da63e731c6df95bc6d9195c15d1aa29c1b71c2d6fe3727dcbbd7d78ff404147866628b93f6ff51eaae3df29f94a0144a3a532f20e05a0a8f6a736120263cf39add8a37d87ef73fb977ae5e3fd0102883a919cdfb6f1bf0ccc51727edfee67571ef96508f8a37df90cc731cd9db1013a4f0a6d1e74cc75910af33f00094794f81bfd299790702c64defb6c22db9e24ffb1cd2111fd8152c4ca,
0x20a62760eae746b390ad1fb992eb6ee012062099b3069c39fa2e268b9d74bc61523fd8ff9623d1e8f5731cc8722e575a061faa3fdd18fd37f564bcfb6e0d03924040ea42e113358076156084dc2e1f954a4921e23f77defa7a2c2a4e25c4994b47bfb8e22261ad2e069fc889b61724a66aa47b51fce6c250c79d492bd3b889b6f7f7a67ab28f539d0e7b50befc865bf39b3b7c70875873a1797c040ea25542e26646044c35a5c0d1c337fa44cbc85e45044dbf2196084dece16aa50f0efb542ba2b81814269f652230d1d4330a49b470b3b7d8488486e1218228d222e1a2e9984fc89b51e921aae445acb8ce4bcc6aa508c31e7e99ea66355e42f2164dd8215488799028ba1785f6178bab9eb0befc864b51be5707af27e2319ea11115f3dbbe7987250baff42fad50ae8ae1090de4c994fb9c3294af1770cd1116c920442e1e9358af21e,
0x3650bf1189ff46ae9003e9ad79f3587d281eabbdc3a4657b510ad592f3edb9fab927fdfebb98e0577e43228cc1cd3472678634bba79544bf7f9ae54742ad7c395aee9994c05762526a9a8225a392068c69e2e9a5f2b03e0520a9fefa595ec121dd27c2ab17f094feaed2cbd1e90195efc865e019c0e6cedf65845244a1f4694910df11587232b1fa009c02991015f68b8d2ec8148010d0e46ffd335ddef86a31c5d697b7e350a8575d2f17bc2c7e86b0542c52f47a3824058bdfaeb8f0c7ab2a1ae7c6079ffa76518fa4f98334aac79d83f19e821f0b10b16fc865772be0f6f9cd2efa63852cbf5529a6ff7e4320ecae9789cbde350b81ada9c43dfa62c635aa85efc8641d943781a393880aec156265e8fa4c7fa4114b24023858bdfbf219076565481e3d4d71f48e5758a31f330eaad099832bd768c6a76884196240afb21a,
0x4da23665c36cddf5d7bbbaf4bf7fc0f1ad17fb3fc520e590103bcbe86506d846dbbe8660e90a77cd5673a23f0e64badbbdde01209a0b3873e4d02fc260e26bb0b10a93be8ecd5cc975b7700904d2f6bdb3068d16be1616268e4c260e26bbcb11857a2bba66cbcd73eebd35d4dd8397731a65f7e4320e2c4bb9c90d43525652597ab2597c3f64d53f5d9803434f644d6f1fa1a03ce9aeb051131136b2e4054b27b3b4ecd725e8f48065f688955a8ec7d0032f03511ccbeaeee9788fa6242e5ef79fab360b10b169dd27604489b712bb85d8cbd1ed302c5abb85bde6247e858b13bff6be1cff45a69839fd0c687d086a1a9b24ec405445eb88c3baa5fa3a2b8db90169deff81e3581f4d1f486a21aa49014bd1e8e0c44901d1e8ec5d5da11f61a0886b7e5730d71362e676cb8466df493b20a9e8880b5e395cbd1eff272470,
0x7d226a17de3174889edd2efc866738c99bef00cf8d20238c57b289c891d29bf1ba17eca007d2efc86622ebb3d592da3fac0417f374d08fb05f4ebd72e60e69414680825d5cce888b9623034634d3c6f88efc865d67367a4ba539122a3982b954ed377549134ed9225e8f6aeabb423ec3613af61595307c8f2fb0c7a436670fa3cc582accccd044da4683bc46c6d815d7585676f135c97a3daba2eaed08fb1088ebd0a97e9144391cc1599a364c72d722647b5735e3ec0f90574899ee8f52de8b226dabc1516f37153e3e444da1572c1ace75be5e8f2969ba66cb10ae9eafa44216fd33a47ab5eae62c6346fc0a4318a4040575559d68f5998d42b3b789ae3ec23dba1d7bf2194ec39ddd3d9548bfcdee6fdcc796951d0259c15dabbae39b774ec9d9ae4bd1ed5cebdf90cc5f81b39da6efa5fbc5d6e583bdbbcbd1e8e1caebd,
0x18d1316ab8394cd4c6c9e2a5c0671ac2c61acd19a1fa1a03ce262d7d816c254d27e2311d2285def64790112fbed9b2c5201a61530354b88e228d2268169dc153065bfd96687f67fa23cd22880897df6b3622d89fe6e451a4fabbdc2402a606a9711d7ded4a8f444d3bb7fb2cd0fecff4451ab1a7fc9e4e9ad1ae52489b49f577b8326f664a8778de0db213a9759f1a4090bd965036cf675b81d6bbded97e973eebcebd1408089798e28cbf0b1ace77eacd890163d2efc8643768c151c8a01ea9ecf8daa8a0697ef13d42df49cb08405037e432eb396be1cff4b0112f14066c4fc5f84ac62d8f19d88e9ed210c1deb6c404e927703988fd4bf7e011fe3ee54dd7b16d090882d9bf219abcff1c88feb14699833a94cd4cbf16c78a4f635490889e6c4140efea51f24a64b29d8a06df6f1e19a627218ad480470da88fbf21972e39e953f,
0x397193414604a7b47b0094c0f20ef4cc0ff11b2310f7af0064c531a4fc1f7b0b7898e1072f3ce816613da292d47a25d5c779fee5deb80816c7fefc866533536fd2c0b420e0b468ff1445b35ff0991a0ed2384bcc98de08d9ffad2eb80897f291118e08e634e97f9bd209e39ffa64c6d846cebd75d5b5f0e7ca428896f4b77c9c8a493f17e12b18b63c67640444c4ed2fabd6bcfd5dee18f6081e833a9985e299c292d28a64a7e2fc256316c78cee800899ab11ba0225fb511c9dbd628c2b858c54987290dabbdc32593a4fc1f7b6be129828adbeea5f58a34be660ce86c8bfdfd924ec7742b8c9da960225f7ddf7b57444cdd4b2542868cc3e43a05757a8f5832bcc68a1b49e4babbdc4153040f411140412a6c448a1a3564b808ccff52fc9526eb946b06b1926e2721fa1a03da3ce61abd94cd4d5578a272d19ddf3ba26ed46e,
0x1e21fe978bfee544b1a311a6a3f4cf70dd8f356d1a147beb9d8d03e81ed2434e7ebd9dbe80ff4bd219acac62da12733744704fcf6b37f1fbfacaf8d3409ee1981e7493d6696b5fd7b4ac46c4693ac8c46d90d8c87328c86e565a8cf59b0ad7a4aab7af4f51dc36c37884e77a0993e3bcd7c39f1ed1b93fda8bf0958dab276f1938ff4bc8f89d9df174f595745b424ca14e2aa27a45e894c844eca73b361d13492aa6a4a5ca70abb5a59d1a9348447da38c288c7b9d342224a8955297174d26a72e63e2e4fa47c4fc1f7bbcd1b97d0668f3bde4fe33e223646245a17427f49e4babb1f3ccfc4a919a940bcf51e8779d63fd01044451548ef69933ac8da1337875e9493ff873e3d8051b93fda8bf0958de33b9088e629e808978ff18623fadb1013a49f861f79bb21f745e09ed8c5b4267e42215a3989a9b0a5f494b2696efed70aca5a690c3d26a,
0x117576844fe11337e0ed12525d30b50cc4352f1e668b8c2268899bbafe8b0732e28c67489d82a63dae438a19689e4a21ba3b4b21cebf5cb91339d0f87ed766de47abda0c69982ad2046613c3451083273fd4600f72277768933a350748a2032ee1218a2e782908e0caac288f8788530ccc48848d17c89d83c92635bbd350748a2047a33a32632e782908954ae1850c6a9f0a94233330c1201223172277e69e892923174c3542d63cd77e5a5732e66e9e6b56e64badbb7ea8188266cc1a35f0e7c9a05f84c1c55eceb55f447e2af7e59447565780c1681fa44d113703863bf0d872117d5ea246bd7ce743e470a3f5cee0f97a3d87dc68113a79c7b4c2c3baa8e163efa6f07a8ee49f547eb9dc651f6bc2e341ebd9dbe84bd21a17b16849cd3f3dccdcf33d677cb312090349330b5f446d7c39f75e008f231f274fc7188d1a1273,
0x75e7788fd54e3a3f02999257788663e0a8a575e34ecdc909babf18e622860a211fa35c0b8544331f05469a05ae8a1c90e88cd0b49ec022c803809fb29086075fe99819f89099762420925587dad2db03a8f24aee6348fd32647b8525b41535a3d23f5330f1224288823819082968e8fe1218a2e2e447c4cd0f23f412c308f41560b3323cb48910900db91fae1cc31458e34cfc8f54b2fde96cf9d995e998a9df90ccab6770a3a47cd02ff06686449f4484cba99912166819f033495751e99a5b4155994326623f7e4320979eb3a3e1f0fce91f3b340a6619119a3fc1213fd2fe2a77e4320947ab393e0a98346cc6c5a45107792ab330f518d1221201b523f7e4320f3544b7cd187e113bcb11f0512f0c77cbd1f0d03e8f125aa5201fd2a289df90c8d606b6a73676f9c451152d53b035b55485c466d7497038f284bdb1,
0x4ec5568dc75e2f552cde8bae7cb7ee2b882a2062d45bdec5598cfe7794ccdf633638e5ece40f30bfbf2191ac0d06fd7d9dbe70c89d86484e86297e7f4328527b992eb40241336603068d7c39f268a2e848bf0704fdf90c83a26373744949748c619a1421a3972fe0b459191ee5c4f1a85ebce05c2a9d8607f4dcaf294c49df08cc414432023932bdf0ec0ee31822a13f4c88cd067088fe3feb5f090c15553efc867fec30e648e987b3cc43204667b09e07f44b2bdf46c7607718c11507fd86e87aa228bd65b1dc3a7a186176e345a8cfcc80c1c57f37b4c528c48e18d842870961640de965303a4f81aebe1b89fa4f70ac0a6e5798d13f4c99f525f0e674634d7c345c430548558b114bb9b6074a19860b798387288c3ec3743d51145eebe3b874f430c2ed53f795513ecd1f063cfc9fa64cfa844b7a4230ea9df90ca3ece3581a,
0x19323201b05f7e432d15568dca223972e3c475e2f5524f6a2eb98477f32882a3a840b0314646cb4a549e22869a40648732524583741f68bdb18bab93558ecc5cb99ea871a85efaf9f025a8c80bb4aa483836e05b90b4c74ae18a1fbb03bf2c8d09108d1bf3cf60bf9f555a1ea1ba2f552a2eb9f2cb51fb8ae1f5df90cd0e73676fc0a1c40f430615f43ed2319419e3eb43efc8666273671ac0d4e51df4c77e7378db231df7701415dabdfde4996488678234cea263b7b4b68866b409695ef663439694497090c1a65a97bdddc0a23e21befddeeec3704d5c3f39d10cc7bf733c35a5346c5bdd4b3f25e5527e880eeed1fbbd3688544ec5568906bdd77ee8be0a8ae183bfa665a90fd1b1317b232631a80e0a9df7e4339b9041cd9dbe94c604ea59faa912e60c2b77247c394e714033c27e420c9c8a19befc866051d20e6ce77c8fd,
0x64060a7e50dc3e7d49c548cfc2b552cdf6119bc991a41b9ec98fb80794152ec549c4dbd5568dc3c475e2f32a55208d175ce3621f89f28e990dd8f49cccd931eca02a03aefd3cb9733d50e350bdf5f3e04b5190154b064b9911e74f3e7bbc6a6fb898d1e77e432dbcdecedf8deee0377dede0933249d21cb1a777eb20306139548a393f7eec1bdd25314023e363b6f6cff51843b8de0dbd70e964618bdd1630715c692999e3b71b0ff577ea7646e45eaa545dcb3b8d6068f3bf2bad4986484e6bdb32fb198bc61a2179138f174f72e67a9c86088da0aed16935f0d1710c17553f7e4f34fbbe3682bb57b2bd332494a75119a7ef459baefdf90ccff43e72c78db35b7953e8e7ac8425810ef8d19bbf553a87888db483fd3250f853f4b491540ddfa792bc9263479df932674821db71cc41bb92655de7905f3f4ae2ea2248dea679d,
0x1a9cd1b49d117e6fb1b8aac9d90491786eaa4bb84dce9e67ec1e99b0aef4778b49034fdf90cd3ce6cf166c43a917b1fc2b1e77e433631672df748c4d50d31127986872ec7a226086db1b2f21790b19a45efc865776770a3c43bcdfe2f8e63cefc866138e6ce233c9aa1b22271e2dcb9822889b6c6cbc85e42c66917abb70aa388bfce2f58f1b66bb35defc865e279396ffe6bb72e4cb6c6abc85e6484b9cc43e19e43c79df90cdde72df39831a1e82bdb7a4ba6e64d77ec233794243264f6dc0c1da8287a25c230fc99df90cdde73676faec6a1bce540d1c42ef7e5b72fcdd90182aa49fe0c2b772e15dffd3293818612bb1d33db8db8d46c3fd2ef7e5a2337a268dc4944336f9befc865bca419930e5bf3e0c7a04e3a1f97eb6fcf2b576be163c9b1b74cc6c36f4a1aaf05407eb65a557d,
0xd31c4846f68e683e929054763e1f1de326e178029ee1d84d3fa232b8b44060fd106bbcfccfa948e21ff5e7faded1cd210d9a4bb92ab17053f1889499fe7fbf2190ddcba18acf496f67f608c953e427f4742482490f608f7e432d2570dda362c2567a4b4737b3fb0446792a9884fe8e86044901ec84e9933a40ef4e37e734c67ed110f33fb0ce116ca3364ec9fe8c9c5f49f9a9fbf21974bc6ce6accc8571681faa790667dcdadcb9af5c302bc1bb94395cf5adaf6888cf72e33f69ed6e5cdb60ea7edcdb7a5b1f054d63b0fa47a8cd0ed7c4771169af5b8037b991c43f3fca39ddcf4a48c99fef01c2fa573d624a228dc5565520ddcba1373a7bd63de5be9fb4f4cca4a0a88e2774f
]

private def stream8 : List Nat :=
  (List.flatten [stream8_0, stream8_1]).map (decodeChunk 11 256)

private def exportData8 : List Nat := [
0x208682626286a1128d8b0203,
0x6848020445010a0c3269,
0x2818241c04678248299,
0x2086890300a0387,
0xe3000808e34020b0a24312,
0x44b4041c2514140cb8205,
0x23028447088a36ce1243376,
0x2086827121a8888466690942a0c0,
0x582202220464c0b0125,
0xdf831868061,
0x61602281a012a,
0x302e090e0c2184e2a0de,
0x2021a2208428120057,
0x142437c128e824809b,
0x5408968b200b7,
0x225a0c80cd80ae,
0x4c1a9422e8731838130dd,
0x112d1504a143c0f00e1,
0x97204ba04980e5,
0x497032424b07c,
0x44b454123a00d8,
0x1022439c220038,
0x81121c3e00a2,
0xbd02c81c3c0d6,
0xe241345342c86d8700ef,
0xc4e004c,
0x248110368180f8,
0x124046b8120705020ad,
0x38904e41b71c3c30ca,
0x38222010a1a1b70b0115,
0x1023a0542543043106,
0x2944303e00a7,
0x10a0906f8116,
0x28a8108427284a2a83c3126,
0x8208212050445083127,
0x48d170160140,
0x18382a04822149,
0x180878421d014a,
0x24484c6e014f,
0x4891705425110159,
0x121a02141a06688164,
0x241d038906177,
0x708c0f602040954333e1b132,
0xc9838082822e8686330e8,
0xa104134108427284a2486c3098,
0x220918c22c529a0b0033,
0xa124140428b1a0c3821430cb,
0x904140950534220d3,
0x4408f01e00d7,
0x51a2891852011c,
0x5380a1242851383c1c3131,
0x93e008a0468c8343186384815a,
0x3100c23815b,
0xc701208504408082580834314c,
0x22202346f815c,
0x318e4031a308e,
0xb0047a06f803b,
0x7010080401071c3c3069,
0x29c026104309451b0a0830183070,
0x44830c71a044a0c743093,
0x1241098c0850a1248466666c30a9,
0xf006020d051228a04086143101,
0x4a7014080890e060a823726063105,
0x48615016023108,
0x60960214a8528a3118,
0x3130042812009e,
0x21419d0313031b6c30a6,
0x342140e111451c3430a4,
0x240f000d,
0x240841858120020,
0x17602410280083029,
0x138218464041022e023034,
0x1802280813184500e003c,
0x300450102670500e00a3,
0x3004082826b820e00b4,
0x48e0e81225282141c30e7,
0x4600c060a174333107,
0x242027388d00f2,
0x4481c1212a2410c3102,
0x282081181034110124,
0x42084228c86114a2c881830dc,
0xe82e18500fb,
0x4e2d012023123,
0xe01008900828a84a28f812c,
0x28411a3e08889a046c30ac,
0x2241a054250448480a5,
0x2f812089e04118c08514222620823084204312f,
0x461514140a0b09d,
0xb00a1a06828a14284808a,
0x89010b063091,
0x58a2e0a282200a1,
0x350b03348204148582430af,
0x19c52a14280e4,
0xf010080402010c183073,
0xa09082c040b00e9,
0xa0202814850618611430fd,
0x42082110486828480ab,
0x114111060a0028,
0x20082811204385142035,
0x16030508d0082,
0x147412d08c226251118e10430a8,
0x1f0268d40943299c1430be,
0x3e045090d82740a140aa,
0x114108c20204e28239bc14302f,
0x3c68e4842110088,
0x28082418a54142480b1,
0xd1105860a0050,
0x2404a242c2f14253210845811c60b8,
0x28e2104848409c,
0xa08d0cc5200d2,
0x50408650ac6a022a0db,
0x4252102740a14087,
0xa021c1424946238a04307d,
0x161a0a1a0a2905848018,
0x2831464125a19c44ca1218143019,
0x2f0080209c52413c1430d9,
0x28b828a28e111471c343095,
0x1284641a2063c1430e0,
0x826c082108020b0e2,
0x4c25010041042413c1430e6,
0x94487422063c1430ea,
0x150304c1010a8a281830f3,
0x895044a8343110,
0x129a3861870101031ac143117,
0x1a220b0160104,
0x14e009425a008308183015,
0xd10836185001a,
0x14e01412d00418483016,
0x39224084a0d0083,
0x638090410232d14a22811c34309a,
0x2240701e005a,
0x12c430410219a1138a8218b38214306a,
0x280804140201c1700e3,
0x11244811236e663289132599ce0c30bf,
0x449041122e0a920d0043,
0x44904106221c544216838130c5,
0x12e18222030a1f00f9,
0x920237e070502100,
0x9621820830c0813115153259c34301c,
0x4b10c1041860409c5410c59c3430b0,
0x2082419701120d0062,
0x20811101c1f0042,
0x682823846003f,
0x8c018185442168a043081,
0x6e0660c142480c3078,
0x50b0b404168a0c2,
0xc0c0b50729a15861430c4,
0x4b41040866848c2a284ac34309f,
0x4b41040866848c2a4859c3430c1,
0x9025a244c0614508d00c6,
0x9689061a0e28a11410c310f,
0x41023204810b0112,
0x109424146a010,
0x12d0411634246150464ac34311d,
0x968208b05030a8218b382143113,
0x4b411207030a9234343036,
0x7c1a1020de3c33130,
0x92824830c5212811216f194530d5,
0x248086683e0136,
0x89282340428120138,
0x2d121c14108540838a0c3129,
0x58882a48d1428142,
0x12d04106085030a9209e10c3114,
0x782e06143144,
0x12d041061a06152411c31584b074,
0x12d0411f030a8218b386684b147,
0xb828a28e111471c3430b5,
0x224a12b200b3,
0x3018a808a040c2a4859c343037,
0x17028107145010e0c314b,
0xc0b828107140838e0c30ce,
0xc881071450a9e241314e,
0x12d1204208708922485ca66043152,
0x7c1312d1234040c2a0862c18306d,
0x81702810714508d000e,
0x180c0a0a041c52411c3430ee,
0x1c0618a42430904180c3109,
0x3e087018e0406120818304d,
0x2d1236438a8b4709c4942211e,
0x25a24631a16109a0c70502156,
0x857028a168a04303d,
0x10f82315061125e142a4859c11043058,
0x43e0989684824bc230a921618043049,
0xa042b8145010a043096,
0x2240b4684b4682143097,
0x826c0b42120094,
0x345a00830d0004,
0x5bc050088b0013,
0x30f0a240d004b,
0x1a0e80448082c306b,
0x204740a84a81c3006,
0x20506040c084a0d0047,
0x28685088e0224241248064,
0x9643011450105a0c04a,
0x38884d1454a1168521c00f,
0x8e2d00408483000,
0x51215024150008,
0x440f0a08508d001d,
0xb41121b026508d001f,
0x1c814110408a14026,
0x142082c3002,
0x286858882a482808c63024,
0x3094415246890a3007,
0x1474124c0904a1402a,
0x4505050702250a110011,
0x128d0d83204a14012,
0x735428a110021,
0x641c60808545088183022,
0x451681a185000a,
0x4a12d008109218143005,
0x826688864500e000c,
0x28408120a11150023,
0x250968d828d091001b,
0x95184641c541092d61143001,
0x2904208c68099084483009,
0x3071540c11040c226508961143017,
0x12a309a042286a2261092d61143014,
0x4a9cda321a88884248b001e,
0x180c6890842286a2221092d61143003
]
private def exports8 : List (Nat × (Nat × Nat)) :=
  exportData8.map fun word =>
    (word &&& 2047,
      decodeExport 25 (word >>> 11) 0 (0, 0))

private def stream9_0 : List Nat := [
0xace784c741a83cd85a87086269a8e08e061f51adacd870cd61a54d36fec49a7713a3d4c2c6af43c421080db530d5308dd5357a46ecc0c49564bcf8b42fd51247132654857932a2986b184aa3decc1a7b50fa8d6d6a93863124b88418936b4904a5518c2bef7ae94e516952c29869ed4d85382901672096d3d1da35f4da544ed8ac3553dad7e4a261e8d8fd703465784983d7c56e57e42e3d0c4954d5ed1bb481ed01f605509435608d71393fd6042fb0e10c50b4c908a7ef2879a1afceacaaa3d9e12063dad8da9556e5d5981921721ef9c29b89b627b5ae754d47942b2090ce3d1b5fd1b624aa6af68df79690af285ea100fafa1d4ac285f63e5387086285a6489b08a8eea9fa980f421d21f42f0787b59fc2fb50d5bcfbd419756602487966b91ce5afed954690afcafeaa67708dec02c0aa12c10753f3ac2afcd2b8ab2ab48f2f67869f210b04da521daa9eab8796ac41d4b02,
0x15a0e644210810dd1bbad5330b0db0b546e0959e97c5a26d09f52035e04eeff4b9f782413b2bc58c854339d735e7e9f16c5f636004d232d7204cb36e04e827c74406d96b82763e153beac979f8e25cea5224d2e3184aa5493267f32e3bf4e25655253693f926a5aa9aa523649d8dc5a2bc893b1f298557231e36ee154c36d1b9decc0fec644fe8113bf4a6c48fc8ba5571568d7c22d95594f4424bfcb3c4210f8eb1885469fcdcda88317d8ef24dd4b1902eb92219f61dab87eb33614a78efd8f94d0f906cf9112e863bdf12d5783f06dd8943832c92893bf8fb1b322a1f649d7e685a862696487742bf02cb84546b6b7564ee18c4210cde9f2222649ab1269a35153184aa57d939af866e084972363e53624c75d285683c64e3b4bab5f0d4f55043eb90b3d4d468c699bf9a36c7ca759d7b784c7346856d83c64e6be1a9eaa0212210a6acdd19a0f363e53,
0x11684d9aa3a0e1e8688fd4da13e79d318fb61dd717be23e123345d02a752433df21c91443ef3430c2ef0c971080fd6c7ca72498e6f6b87473c4c04e233c4e41f6d6a26ec51ea5c7a368b9a422314741cd1ccf86491cea9da53355d720a966333da32a30906ccf63e53a561feb81ce6f4e4f1d6e21443842ed488bd11938c89a3d0a45e81500244ebc9b0b513f93f0cbd29a154739c497f24e219f029b85a0560f7dadcf06f342489d0bed4f1c5df296893b1f29a151f37e36a445e88c9c675e73a2f40a711584ede11372772750a5a7638737fd4f02bff1e94d0aa39cea16f1bf92710ce9b8ef0f08f7cc845a93c1459bcf5f481e3d3beb43f393ca1a94cf1ec7ca6ef0574e6d367f071460354e1cdc841bd1ad20aa098788efd43eb281209dad804b492733b23c13c96ed46f48d7c39f20e9f95ccddea013b1f908aee84c2fcb118f44983a981df63575c0,
0x14c36f3a1a6b62abcf46a5fd0f34627e8a8c19faffc379de7a6215b88a8be8cbc79c1da3045722a6b4822a2fea35303ce03eb5a869ad1534fe105a3c977cfef3e175b154ec1222986de6420f2972c1218bcf4b38bfa9e3ce796738454d3ba3e3d8c407a1bb28c97f519e75712ae15c2302ef3e117089db1f29cc64465172d94db481fd1b721c46b7e7279434d72988c06a8715195515569e72435712304304a835f0a3f96490d173654cf14ee13421c6d2ec92b03ced8f94cfe26e7eb79450a3e36ed8f94c7f2f237a735d52e0cb310ccc9b2b71c9a230f7a6825111338482cde03527d2b8b512c0cbda0cadc26c27dc10d51af8686891081b0f2b4a2490ccbc9144d9ad0d08931e1cd536b70b38b407a2ba993c14fc4fd5927930353cdb84d9a8fccd8572626c9b427dc11a23f4eb29eccf6d77bd058c436748910a7b5bb147a8ca3da672977c04605e66be124a512,
0x8dd1291185d0709193c7a79d5d45708c17995835a7b4592cd3e02452435e7afd8eb0ffc57857bf95830bb1f298d063d2d5a121922985c557d2289ef03e37de5978cd9120e093d8afbce7f44a1c21744641a0daf9e716823027735a791225e7b45cd20c2d0301f1bd2130ba7f065dd4ef79b0ba90cd705e882cb75fdff0f8f43a947c197b4185e550c9cd757406147a2839a32853f8fd3a33212d553b3e23ae2c04140d00d06c7ca70bad95321bd393c68bde3d8fd2d5a1218aa922a17d8f94cbca6d39aebe385d0a3c7b1f29a14cba5ab42432451551ca2f4464f562b144f781f1bbf522307679515c0da3022252e0dec7cae89d3693f93e8a98ac5119b19e6f31bacd2230766f873226c073b1f2995e6d36b284fb86f8046b4d848e7a046049038b5e59876a98928ec5bcc6f5908a9a89c8a95b975530c557d0f39efad672c8ae44ed69077cbce590fe1acf39efad6,
0x6c7e0fdac3e6988c0f084b9a7bfb5f0cf64be56117177aea13e52d2f363ef6076007bdf5f49455ca5a6029825e4fe488e20495897c02125e6479d86cf72b41ee2431dd229f619783b55cd8f94e7f8f38b3a6c4f69cd05d54c36bf07ed5180b39af844e488424795870ee6aa2c925363e53428fe0daed1bd750e093921e1371ef9908a59151127747cb81d80fd3821d86c7cae3fbec1ef3f443c076899e04dc2929ba454d29f2e774789eb417525b88b0ec1335fc851d86c3fb583cd21e10ac11816b903bff089c849fa2ea8cd3899b8d4ec0b522d9d00e0b63e535b237a724f91be3df5e73e94c86f9b1f29a14aaa6e1e1371ef8a5a7d1681fc86740bc24e11be6c1fb58604789dde0aab63e571fc1b9f29c6ad07be64229619d6b90289784139223f42144ec4dd17f3c179ec7e973d40dec7ca68568c06fc63408bd118c2bde07de73fa9052d5a121922a28b15,
0x3cb0fd2301aa52e52f1bf6a0b2331be0f44fee08d174637cd57c9ce79c4e637c24d2e54f17f4bc6f9a8c103102d0c03f54c46f9b1f29f8d0a6fe588cdf2ac979f8e228848648a5843b03c077e0f07e77b158a27bebf4bc6e36c6446e94b37e4929ee0eca411285d3c7b11c8b02c4925b1f299bb214f01efafb24f3a7f374a599e4bb62b408781b1f29a16ac968c069cbe8848f754b86f48eba9dd2419b282211084279aa40f0363f23bdf5fa5d9279c81d3f8766e8cbd4b976a04376d8f94ca3182a6fdf33c4e42048853d69c222ecf3753c02347f9ba6c7ca6571ff3e69cbe88486f46048e38dd4ee92081cfd01dd2e5d9248dd8dd0dca4791f58216ca6311e27595c621786a589b419c9a0ec363e8bc6f876097807bdf5f5649fe2f520a5d004f71ee5d4b10b21d00df363e533ce2d29b46013b59ef4dc2b26c7ca6bb46f4bc4e48783324dc0af7f64256e2b05d44bc,
0x14732f63e538529b9e6de51428fb79d89f9da48df363e5342c27c7260e6f95a5564bcfb465269a0a20a3211118121bdfa5ca7048a2102b25d9484ce1bf78f63e535f42fce307d48639bcaca79924123a03af76bce11bf69bf1be08cff2721059749efaf9e71dd16935f0d344dc1091be6c7ca685a643c09b3b43529b43ce416d5da3c05d27843fc3b47fe5d4dfcac0ff35e10ed17521f2b034cdfcff36990ed26d1e10f036a195f1fe9cd7537c9c83c0afa0b1fe52e52c53849015743a5002601be681ed74af88c1cf6be19b8a66212416d8f94dec24c1e869a41ae95f1e5a6dad2e96a9399d91180f829b0ff363e53428569926cf01fc8c9a5519cf38b3a1829a0f0363e5377c2487969b6b5aa3fc3b8a5ca5e3c0d8f94dd69e70df26e9929a0928506f9bcba0c57ca86babfcdf2720df87a1d59c107e8d511829b8dfb63e534285673a6cdf9fc8c986777837ed77c,
0x155d32d8511a6e2b212f3f1c5534a353164c025eb3d997aad08bca34ac95f7bcee8b49af844f4d4424ac9b4950fed6b89592a3aa9582b26c7ca67758ed7c2ac866ca92c6ba9ee66e5084213c4ac9b1f29ab222f4da0bfe2312163487c8c55936eb3147b8f3d9be8ca115935372ac979f8e275451a424ba9dc89985195a52bdf46265f02a28ff3e22c8afe59937363e536155a1769178de9b89c8a350f10fed4d31e129389734f7f2d2e12b013cbf8121260c5c12726e6b4644622f52528d52630a078577a99c15ec2ec7ca7cbc768c56848648a32d5900f54da4146a933150accdaf52bccbd8043e8c5681953a4254f63e5398c9bc7690a2e3fa3504bc9eff3bd4ce0922e2794fd59353629510e2b8ab9306d7c27d08a0a951afef9b566fe979aef0f00ff4fe3391434eb8999e595282db1f29afa50e639bda40d392392437975832e3c8eed29a3a3427c,
0xff64c3e2171135d556b585ab25e7e6f97e99328929ca5fa00a909aca9455e6175853ce5647bcee8b39af8565a9c8d1aa8985d63027c9b4520fce4f0ed33f1c4c995004f9aab4c29e72b21dd1da35f0cd843e59d4e44250c4ca4ebacc5d66909f26a1cc1fe4f9b1b8db5114112cc6b6faa9582b26d592f3ec30bf4c99449500ab5abb4f08c9c769c353d3610f9a612fbfcd64bf188c2ed433463fce2185abc0fafaad4903824fed77ad3b02efe157ea8f1e72ad5261243cb359d72ad6b1855ed2157eb0aac9240e09328d74ecc2ea8f2ad3f63ff6feac9a7155556b58c18569061763e535a259468e5ca5b0c7379c44175392ad1c46f2eb7a832a19a31fed1d57a6e57c0f7bde5a800920b31adbc886a252689c6872137358c2af8f8716fce9d9aaaafd615d62d75dcb2a652491c5bf3a8a6b4dcd79cabdc5bf393c6aaa76617555a58a5cabf6ac8ae155a0e0b8e42af,
0x150d757fd1937647b0f41e727720a2304640fd3cb42fac614c950c497ff0d4f7eb1a54fa310d06c7cef1a0932f2a0ca86babfc7a0efd8f9df265e54c950cc61419757f925a387eaa7aaa8efd460a5c2fe9f893b1f07cce6d0e517a2329289f24d2c1b5687bd2192299783b97e66446039d43d750bc918aead486213a19b92763f0b92696ad090c7291473a4924ed2542ebc1f9b4849e54f5061244291aa4a642fb1f2995f3337a2f4465755763fe192231036f085e5756a4310cde75276333d8f9de49a5ab4243227245667a9b05e49cd7531026cccc93b1f29d252d942f36d205e54190a49cd753bd1e494283bf63e53c1d9e2f8e6f32e4eaf4dc1193e2ad30a7004bcfd4d4711923ff52e52c3a615827e30e605b7185d59864e3b4eda8d4d802659d3589dd1b8db0b64644111c01b57b9c06ab23c22ed2cc6cda13f3fb822e92905005ea6719f9be2d68e2a72,
0x15823e9e163aafd8f94e050fe15a31cdfbca4324824524778f6b40e5a49399d91e496fcb51b463d235f0a96107c9cddea1ea9ef81521922a8726328b9a41e00990efd8f94e13378ec2f8ce796233bccbabeac979f9be28846028ca72486f7ed384448a462210bab25198df8e76af3fc5d2afbde79cc9c59cd7c34e54d442557eb1853255f57eb49da23e6d2b52afd8f8395cefacaab25e7e388a21219228ec1610dda7781f77ebef7cc01ba52cefd8fa2f1df57d2e7aabe07bdeab892877eaea23155e340f7d743fb67e1db0738a55fb1f2995dfb17d0de9c891490c5299ba2a39209c8c868363e5787e0fda9a41a2204e094c2afd8f94de2a928de5549c9799dfad18726597954355e77dd5fe3410bb824902900fd43a5462601ce8d00d06d6f26e1df41950c497fc9038234735c3a10d346829300efd5e0630a9e2492763f4b9332ccbd2f2,
0x4ff46c2e94c9f1a97f3fcd449fd062fea3d1dbd7ab79d8f94c37cce8b9a421724d2e4fc6ad0e7852438fce4f2869ae5311810b1930bec7d85078d927f35e093ca1aa9ede486b8265b8f23c93a49a9e2b88d2abc93b1f29c294db0a7f1391398f2c490859298c2ed1c920bf8d2460462cdd85dc1c5e1785f63f494c612799ec7e1793a4a77cf1b0b0beb183be666c2c6e1777afce4f2869af7921a649968f3be85c79a51c2faad10a5028c2fe73dd0d5ea7908a7ec2e9e725e57134920b28dad14185d8f94fc78f1b85ff393ca1a6bde4868cb47bfdc7a1c22a8234779a6363f251b792b94d2667ab1d51141465e94dec0376b4ba42c84a3e9d963b79d24b5d4f50d15c55f8a2fd3e5090be94c3742cabd1e771faabf4681a30bfa5c796a582b077e47f05c6893a57075d57c4d77fecd590d06ad82e577eaec611dfe94c3742c,
0x8f24b04ae1dcd8fd173486f23b84d8490f2cd6a308c179b5e4fe4f94b93568804bd422c971e3f8479de8db79defdb796c07b844479df551989f363e536149b31e9726c845004d9b1f071dc2487966b64251846048638a4513e52d533f8a3c2223cef510a3d41546c3b9a4f8620c97bd189040143b3d64225193e6c7caee7469c7f0a319e9e8b8621adbd5347f04f9b1f1a97e0793f5c08c09f95c22c091fc70d3ea34623cc210c0877554841134a994b51054a1dc7cc77363f838bef326ad090c4d8915434f2d008a9d0e35bbf53ef39ec67bd49a1e7b47bce8d4bf4fd173fd1afe7c44d9bbcb0b1ba1a7966b77ebcccb89c7fa3eaf9aa153172bbf56cf8ef3b53475ce894b8bfd2c45523dc7af3d1a93e5f95c5af505359608c2ec7ca6ad18e90dbca4519e50d3cb2a6d7438c2d3e7b19c9a2f5d1bcf6f3a53a2e690738a1e3ae68ca0c5fd476f8aa5ea,
0x1af866d09f9fe2f52024a56e32ea5c9cf124315e40c91456d1458ac6e2d843c351b40e042fb1f298395cbb2d337cda1a72432452fa62af7991076fb47747ea9ba52e2ba5f9180c8b5c11a11a26e9b3fb213e03df1252b74e162667278abf27cd495e2fee817d9a76c7ca75d98e6f3245f478448a4862945687c0a5ce113e6a4aead3d8f94c0f27d1ba6d7d29311b12291a92195b9f009f29428c8bb11e5d9b1f29e0e2ea354998e6f9b49fe2f27d480cc9fea4d3b2ba0af4862b648a4e68a2c553aa3726844a446174174d8f93603c5ed3310a3a8a248648a26cd8de920c4346a0793e8dcbe88d89148d490cadc4f85745a91e496095d69ec7ca7753bcdda64f9b1f298ee639bc9b26d1e11590c909b363e5324879637b5c3a5e69813fdeaffc0b99449aa75d091490c4d9b1f299d71e71be970cca960134fc4fd3faf3d8f94c6a0793eff0fd86f3324b8dfd2d8c351e,
0xf190c0554f088c0771889dac7ea75a2c16b95baaec1b926885f5a4ed0eeef87b427f8e94d37ae085c9b0bb3e2a006ec2e8a354988c13684fa904fed7c2664add12c495895e6212478ba6c7c77117a4e36cc46e86453fcca3f802e6edb1f29eaacbe39bcc90dd34921e59aef3322d8fd1734822f49c6d85a1a7966b21ab4ccb89c47bfeaf9aa153172bbf56cf8fc74eb8e34b06195823ee2e3569ec7c1caf1788c45e2ecb4c2b9b4322a5ab42432452fa62af799d4bf0768c0cc85d9ae084f87b864490c914be9428f7a3d97b55a21db421916be03803214e14ce5161255ae5795f95d3fefbda8fd4ee641f68c8b63f99c463be3484983c6eaf2487966b21a1c032d1eff3b82b2c39c563a1d1918a2af87509b36a68eb9e70e34b05648f1c0d2fff31a00495c35f0d5f1a52d18317e9f284abf5a49399e09d9379d8f94d3785f7950094426c17432251a460a4c,
0x109cbb5378eb18eba3c6eea7d88d085d339b16c4244112167e4e52cceb2aadab627c424d64ce4d5b1f29aab552639bc9f345128df9b9488e14520d41388485f63f99fc6c62eaf43c420ca8db7be930759e38c2e4d5b5f8e94c3785ff31ac47bfd1a185aeaccb144d20ea46f5844d5ab1c4183a03a8319870d60d66d89d753ffaa3dff55d0bec7fe30fed60f85caa8a564c63664e4602b027ab260dd73629394856e9e2bab04a10f709a9da258a2b0fb820f8e94c371d689447bfd1a186a202ea8cd1fc563b41b168db52214bb1f2986e9bbaf0fd7555ea908d8ab31e68a250dd9bf8dac71b91bc0ec0eb488e149ca53621f01be43c43ef5c75b6789ed8a133f376d8fb5f095552e4d5b8bb11eff86261abacd41ee4f166e420555abcdfa94267e5d9b1f2993666737faa3dfe8d10c4c35759a89a46288deac0aab69f17d188a1234b064d9b1f0778a,
0x9f2588f707d363e0e5778c4606be13ca0efd3abd0f10814a36fd3d8ffa74b56e2aa784a8c084be5608160be7753dccdca091331c424311395621d0fa0f818c7a7b1f299554da3dfe7bc6c44212fe7f9bc5a2fb1ee1de5d712590488812aad9e2609de4ac45a1a609dd662a2e1d724e362d5e6236cfd188841d7609631345d4d39ec3dc26a9c22aad8f8fe1d93e1ee66e4213c5189128554f0951afc084ce6c48f3def4c478ac8be2401afa7a4d4474b2437837d3086b86b5226c5b1f299554d8d40f26a479ef7a623c5f15569251a73d9384555a3503cb509ab63e8bd260f1b85e6d24f3f39fe27174ac4841678e23588f7f9092323144d246f5850bec2f631757a1e21097d951b671a4e6ba7d7dbf524247bff7f212aba46442a05e55a72a69233217da7a3b4e1784a8d7df52b085e963825fa3dfe4d45546c4bb5ea3e2464bae7eae92cceb85f63e5393,
0xeb6c7d17a4c1e36cc46e87696357a1e3a22106dc2f3fcca3f802f0bed2e1d735d3ecd4bec0b9213f86ff0bed2e1d77a7b0bc3f07ed7d33eec62eaf43c4212fb2a12d36e9f6b8c25f625c60e56e24023ed6e7291eff21242a9a475e57a328fbd8f9f675cd7c24212fd3f9bd448d97d91eff212e964eaf2ae8fbd3dc05ba9141d462502489d2ec7c9e3e9271b18264ca4e460294ac1e13073451283ad2f8df87e8f7fc0f40d440489f66c9090353ef63e53e18c49a2894c737b7e1fd3e1b91bc1090e174b1008c8304699b60c16cf1155546be560eb98c70c620fa11d2b738c4ac4d45d47d363f572362ac3761ad2c8ea252689cc29f08eb63e53ab94a8c1378328437656866c05236ba92b23cf70f7a2b258a080fb318d8f9dd70c620fa52d5b8a126a5d99bbfd99228ba9556c7ca7129345374f87bc3e8ff8809a805ba9ec0fa6c7c8d8dda33a97831c2,
0x3eb178c158d0f10836defa4c1d48353b1fe95ad5599381f071824628ea05182d8f94c928dfd299428d3ff49ab71632f35d51f341d2ec7c1c60b845f21020ccdd1eff212e97a5d8f8feaac3054a07bcf80315e6182d7d83ca13fee63182d8f93eaee08495273c4faec7cf37d7536343c4212fb6def98424c1fb669efefd5a9d8fea5ae1d2a699393017d01d5a122921b53a304c9ca35c3a969e210cde9f25c5f620c9ca47bfe30084b53b1f078b8c1709e54be4201d82e6f4fc721ee2fb10612e5d4eeff9ca8c04cc60b63e57a3ca9a07d7d118922a58121aea528adce40e48fb5270305a4fabbeafaed7de11fb0f3d8fa6c1e672a34c9da98c411e4e36304faebeb191a987e931da93b8b4b53b1f0711e7887585b06d8f3e13ca0ee390daa2f0f38f3d8f94e28b1d229218a51f02ba15ba1a22504711f4ee81f77d188ef092a581fe4d575,
0xff2c84cf63e534d8ab40e4622b09bf7c89aea848f7cfc40e0df3e926672ff42a6f8767c067cfec84512473b1f29cc13de8c537839d03e02341d6afd33d138c46f06f9880d70d62446fb6aea68ac2962049093028f7fdd5851958b21a70912671f4d1688deb205a34ef0929feb543adb1f2bc8e84891575486656292e9763e7db183f73fe49b2e1184e8f01f3ef4b5a1791f09ec7ca61ba6ebf54487de3cda0c158ae042e421efc27d2c9c6e25268a5f1bf378372251cc708d78dc06f22a90b28e2e27de8b40b546e6bd0be9fb20102ff1d92c3eab988fb1f8d681485e9ec4e3198e352e74b3f6e9763e53071fd54a2ef84f786f426460479c4abb8330d098de34a6bc2d0399bc427b1f299dd3264de39590c4ee27212ae98de1b837346224a2685aa19cfd33f752234182d3ae3895952c23cfbd8f8ba3b526572fe27da6942e99da99b40ac9f,
0xb593f1fee289fcc2bedd196625075b0e9de3ff5cd5e98763e534de8931ce64c1e36c33ffbd8c2f43c421129345efb7ea137281e1c2251cd0a8dc177e0d1c1cec7ca6c6cc998e6f1688949a26fd426e43851547792e5efb1f29a6c55b165651d71147a78e6f686393bea40ac237129345c16fe290dca458763e53399bc737d8c2f43c420451efb6e7f0fe9667833b4a998462811828e0b18b5a2f7597a47b8c212332adcbe4ba2241b84c40bf40e1bd48fbb0cbc3674360fc1cedea288aa48c067c71b5c939a5d89c8940fd161a58be0c51268a01023f197c9720ff4f59f11a599e89857a98e341a5d8be0ef5144d38b6def91828e30717b5d77888946bd668a7e2ebf10fd5b97c81c424370916197839c5ca75c1440ff4eba5f389146c7d9318d85a07d103a7f4cd188e7dfa59135eb750ed090cf9ef39d3989439d64f06049090b5b0375,
0x2df672792eaef1c8c09945fc1f45c491a9d299be1df6fde613a9ab25e7d8b1a1acf3efa2bf547872a340fbbf36917c5d18a47dfa1e6dbe14953ed076af51c973258e8ec7ca6cfc6f51a07d18bdf268226b9dd48c84efb41dcc8586f7c8e9d71e728d03ebe91746248af7d219f08e5b72544b8fb510c1d9ce9135d5c81199f69134793839d8f94d37e8e3cda57cf3a8bc21d74bf448561025521c193078dc4a4d137f1486e523d1d39500e893f3fb0d8d0f42e421efb6fdc95ff9fe993d1d8f94c1cae3fc5cde9994c4953ed076af561dcdefb5d8889763e53460a3837c5c512d75dd109ff9948172d297c3569bcf7d556617fe7fa64b0ec7c1fdd337be974107f60ed8763e75c79cbe891490cc3624212fb6fa3e9a3312e039ded74cdf69fd83be8ec7d87ddffbd304e671f41689ac9361d8f83c5fa54240eceefb1efa35,
0xff5905801e28283bf63e534e04e24c037a722621f32631cec7ca7279378e6fd4a5c70d4f1c9701dfbca3cef22994ed4274cc7ce93a8db0849f14b0768926c22cd4ec7ca69bd4f35d5eaaa8b9a409213193095a01d63a4763e53a9e3bf871d32862ed4998514f659be0c83462a1093a8d23bf63e53a9ea1aaaa37a632612b4039c416f3fcefd8f94ede85b3d4f1bce5329330a29ecb374c24c69145d487cd2102b5c48c94494073b1f29a16a79a42aaa450bca720de57098c9cc984ad119839cbb0306106a3cde9f7a639d8f94d0a15a10466a864309b7f8d813516a21b2141a90f04edcd0c08778e7626d24f98d7c4f63e53d4be94de39cef28f3b9de99427b3d331f388ca36c2052c89d4e94d37a1a26a4c62fd3091815a22f1b1a03bf63e5339c74ca4cc78e8cf0673b1f29a6c26d50d1bd318bf4c29924607b280c5ddb8bd0e21fe73a53,
0x5292fa104c2c1e6e98c8c522857c694a04ce4982653b52664854bf6452b9140fd752a256095ec5f074e5228fa1361090e68d94af4a76f42d9d363dcef0fea7af6f08689efa4910fc1e690815ae2444a24a00ff63e532fdb61360de98c985404f640e8f08f4dffbeeed9592f7da862e46ff69cbddff2f2e4f7d8f94fdf1cd120598809aa03efb1f29b9b39a1bf7f34ca785a25803905d838a1de4ac33f7d8f94cefd4fbbe96f38e6f259794014a26160d31a8b20f84c784736613bf63e15078d96f16e4ec97647dd329e3933306f65efb45c4910fc1e61b0c5f07000671bffbec263e16ff7792530ec7ca6fa58e6f4c64c27b68cc1cb7a9c9fed1d958e71c71c82a248e94edf676e27ba78ebbd59b0e99545c779221251241a677ec7ca65f93e131639c837a7d26327c26127a3db277039df360f2877ed3a0d4974028182b034c464a78,
0xb5945ce015c13858e6fb5ca493e9ce9f0e6c9e93b89dc4957dd7fefb1f29a6e5fa6312d639f826126b39b26a2682652d638036613727d6b69f05a89e89689dc9657da5748ec5f06fa93b3be6d3f38049ecfa8512e61198de60ab9090b5a9735b76a71c689dfa77c023bc39b2127a6f3077ec7ca74484d4f31378e6a0848ef077ebd93dd60f53a53b7d9dee9b3b1f29ab74de39be26ff7d26c92ef252c5005287747a2530b063f498d459b587e0f5fa26e84c47873647ad6cae9ffb5a122d99b4da9243675b21fab25ede12039b3b17c1d3922b42423de11cd09226c1b3a53b7d9eb41ff369f987effd8f94db28537f0cbe42151cde9f0fd6e8a508313191e01dfe9848f4dfbff63e537ba78e7c256637e1d3299545c1f97f44898cb1a6127d50127c03a7a37e9dcd9bedb3b1f2992eaf279378e6f56e899dfa9e1a9ef77d24ac97799e2296280,
0x1bf95627e23db70891b330f1e042d49cb7d49d1ce6d36bf9cf71f04907d5638921023c8421ac478e7af0839d8d5c8a073d1cc8930e42cb7dcb64e1cf51eb1ce6cc9871f4d6fbd9ab21cf5ecab4245b098c0fb224694a6ac3b7854aeb1495be380a4ea3e9c9cd9b18fbda8e919b478491d8f94c9231e890bffcea729396f8bc0ef7564891d29dbd0b673bfa2d7b1c256ed249ccf24ec9d1d29a15ff29cfcc5ddb1f4463cb13acb56635ed84d8ce6dd1dabcfb64efd29a15fefcc5ddb1adf72c4ec3c77acc6bd04ab43a3b095b9013ff63e5343dec13626cdfd14da4de4ba4be3997bfeaf3ed95fad49706f24a77908479def8523369f9b7e95a653b509d341e1935135a380902c6e75f9164bf63e535ac700ae020624a37ce121d7e9f57da7c27727a257b1f29cff3dcde39a837fa534de47dd3293413513588f9db24763e533a4,
0xabcf9446c7bcc2713aff56e83e7e63edafa4d277796d67dce59f7a8f3bb5e7c7ea102af9ba3132e11a4b1837f13516a3cb3bc3269304f49d27d5e4f1cd8b50e2ef0db027a1aa4ec7ca717c1c1d48463c2712d19564bcff2e93265f0fc877c4eae7525b098c0f33aef4ea6a960ac25f7fe4fc08e06c5b7192899259b4349d8f94e8926f1e925f423efe4bcf6abd2fcd654852751e7770a7e211e93b1f29bdb2b71f78f498d9ebc2adc2161db331308050975a7d921a517e9209328f06622b895e11e276af5c1cb11acf48f6fe804d2eca149946f15c08e57a478ac097b7f17ed479dc7ea102afa1cdca111885f79e56f5ecab415b6c26303ee109a529ab0ede0eb0b7dcb3803ef47317e69456d5bd5bee59a30bf6a1ed20fb9434f953fc098be2b0b0c4ade9de9c9f796fb9682439ec7ca615a4e3c6cf51cdb098c1989e102381328,
0xae1826ec82cf3c7f05610c54f08f590594f8ec7ca76f42d9cfb9bf3c27a35a08c05f8fb8771388f965f0835260e79d5a54e1368769d1d6924e6764792dda8de90fbd8f94d0be784d0f3f32303ee23cee2711f2cbe08ca4c1dc92b4a9c1799758f03a3b0ddd117ec493dae0fa2e7de0eada188596fbe2d25bca733c93a562763e53f3b4b8f26b9df18423cd1ca2a102377561691e69c1a0994f8ed122b64e536833cf658c804719a41681a0d8f94d1e7713e3b851ea4c6f0cdbb9c711fb52e0cf812b0f8ebf23f11dda5d8fb21499f67deade12d25bca733c93a50bf6e0cfb692de5f5939b96ec8f107dec7ca7e784ae7639f708479a39ea5d58585f95b1a9f7a4ecfa55f4fdc7ab818404723c2fdb838b92e11bd55bd479de101b6ff6c2f4dcd8fbda4f2c46273da7feb6ec4841b7b45c434fbc65da749d8f94f1349c7,
0x49649a2b665f46c26d09f9ec6714456d3f71ad1a3cee4d14f3f8d5748e672b640abe8301e61b0dae0a9af4cfe2049cd8c3a3a3e8d06c37e2340a34d2075d36815c5effc4cce200a420341a7d14483b8341b1f29b04dd8def3df151a69032ea4c0afe3b2487d0f08354ffe3a7993dbfae5825099fbcf1586ff4b8ff550879eae728c0e6d84a0079de679ec7ca6ef944969a431bd5b9ee2725412e1c793fabe97a3c73d1ac734ad1c8c8bf8e7b1f29fc4df2634093c4f65d469a40eb9ff26d22f2bd270998ad926925997d8523cca643132e114fd97d8f94c680dea3093c358a34d2075cff93691795e9384cc56c93492c341b0a47d099a247fc65c229f8d66c7ca6c13769b37bcf1984313483be50d47c23cee7f45f95857215c53c1fc3b937a0d06b183483be7c6449ea31448adb8f23ceefff8ec8d0d46eaf91d852f893cf34489fab7f1da1a2fff3a24,
0x6cc7af7942d44fda1bd73dd7ec1268174d2986e9bb2e094b8d4c5d14681f4629a94d1eb28dada83a636ca5acd4f75350c9247b6a7a8f3b93e749908fe08d1939fa316a7b2484904d4a1d3cd8c1a4092cbec7ca717c1bfcf337d592d8b12e1a1846d29dd49a8d52e32ea16c29443ce2b07364b033208a7e25730e4cb325685ffa7997e7116856e252688ab9432e5a98c4739ec67bd63a9934f40250ec5246311454d6a6b8533a016a7a879e6b9c5087d535cfe7b998ae42721cf4f33ba6301c02fc60997d8fb2e79b4ac9d26ff118d013d1a88697391b0731b07fe9e6d848dca00644361a79c903274888c683645469a42932474f3912481dc91d61686a474f364e6305be690912790d5122b6e348f3bbfdffad212323b368f0879eb4850d55f57ec7ca7cb37b2e79c9a4f0d013d1a88691b06c1469a40eb91ba6d27b19c510999270af,
0x1c11ded520690aec7ec32f63e537de8589bc78d8d80e03485251e8385f807bdf8333aa4ed249ea1abe93afdcfd4f78d86c7ca6361378e6f8581c0d4d1e8385f8f781f8333a33c4ac97e6904aa2be58d29128353dd4f47a9ecda2b20e069ddf9a16a2f833ed469a42931d927c2b2bc5106c360520120480f3ef63fa9c2c23039e62c93ce51c4627d492a6ab544d0f8917d2cf3d4f63e538be0cf337a8d3483b2fdc57d26197057a9ec0a402124f3dde4fb77f63e53f3d0f4de39e6ff2fc460479dddfd1d592d8b1a184ed2bf03a903c6ca41ffb1f77c47cb6959381ddfd8f94f46fb9366fd4da401f77d188cc26a4926824a8bc9edd9534efeaeee746419a3d27e8c893b1fd4e4c1d63a972961b0a9da4f353d8fb4ba9d2c5d214942a384f688d02ec6726805a7a311fc32753d6eca9a1a0d3cc73d1743e87965aa174
]

private def stream9_1 : List Nat := [
0x91d8f94c737fbf34dc5f07d19ae6f4fbcf2166a7f193920917fefc4fe19a9a43e3a07d0d0a2124576057a9e9084231425dfd1d8f8e68f3b8fd3ef68d82ff65fa3260f1b630abdffbd17e2e8e925434344955d815b2fbd19a89dbbc4f71ac4d1d1d8fc5d97a5c5735b076bfa8dde9f33acdffa3a8cd9ba316065b09a27b7fec7ca687dbd0b67c4cd97e1777451e7713c8f96d7c35b4c1d260f4f9fe0e04e44e54ed52763eeff464221343cffa4adf72da59307d4eac971c4b9c3bd4b877ba93e15948e33611332b60c84118976ca45094f3cb113782ef63e538589bc798b24f3918b3f32d070bf27f1441ded4789c8d1d48cbd8f94d93a6f1e6d0701661fb106a3751bd9deea4f8838cdccd844d8397e2ba2454a5da832014cfa9ec7ca6d19378fa9c983d24cb3bdd49f2b710714b877a93ad28e351e43504dd9144,
0x7e7448c708c0a1cb55b02805a407594c4a3221538e4b64e079f63e539dac053063c823a71b8ae1cd2290e162763e5343dec013378e6f4b897aedf20b692e9518ef01c4be32ef63ed25bcbbe9cdc39f60c76420f779bd3f5a0f50f54f7cae090cf594b8ae7ae0ef13b1f29a1f895de3b5f0e7fceb2dbcf2d6e5c4fb9835dec7fcf09a1ea4bfd6fb96d2c983c8a9d55ea34a40fcc42458583e8cd737a7eeb4d407bdf1b802f3ec2c2ed3f629d5d6370fc1e8b8eba04cf86abed35918975d8f94d1ea758e5d8a3583418abf63e531ce44ed26df9884948307d19ae6f4fbcf2161586fe28807afb2015df23a39a3cee275e63b460e1fa5ae51a520609361fb36d48ec7ca6ff919bc737d6e3f320e45f0757f44c9337a7da428689d86affdd4e4a00f7bd9294143457cd3157ec7ca68f3bc2c4de39bf465e0380cb99334840a4983d5f1b,
0x3ad4ba173a92ed5cb13cc6d9476d1dd230b7d8f856b8086aa22ea340499fef5a4bfcca0172606ca98d473bb8caf177a4ed0544e2d83776aadb1307ae33431bff422d84e09c34ed140e91ab208a6ca3a4e9313183863be5125eb8180638acaf90e62022030ff5d763eadc5d0b7b18babd7036d161a19da84e5d40eba0381394b7d8fadddab96272322ea6ca0764e9b41c01ccec94da431779342545bec7d6e7988b0790d1e4dd4f101e378963024c9054c47b2df63e5393c64c38e39bd180ae16b4f0b60b2870cb4989edc558520c5b13a4f0794b551a305071c58c2ebb1f5bdd41e5e49920a1a1a08f6a985beb1842850d17f448c708c0a1d77ad56c1650a116930f6f4c4c8210f28f924712fd8f94e9e128ba9f031cded20a3326a0e98dc02ebb1f298e78e6ff3a7228492d209c4b707e1d4c2df4ba946e7d41cb7d8f94dc318c31e868bf,
0x1e746029851abbe02ed5cb1391948636548979f56af6de776ae589c8ca431939b2a4618824d073254f3ef9e29b76c61240dd9e7df3c901263da86aa63cfb324c60d211f0ef8571e75f21cc4044061fef3ef9d1629e312b28b611b5a482ed48f7e7df3a873184bd6c1a40e36f48d930625a9bcfb1f078bbe02303beadc4f5aa77f46ab55d176ae589d838f293362d7d254d10efeb8010d5706ee634cb184edbc24a2598af3a3b7793eaf0176ae589c8c8f2a3e9a106bbbb63070424a8e47b12540760f2fc9228bb77ab7e13cc3c8a7d6fb1f5bd592da31a19da84e5d531bc34983b655cdb2173a3631b13cc45861294c92a6308eea8d121c64094d9180b4ae2b5a1ef55be89e38884fd862b54f84b577a3b225e9b4f5c6d3100c10c763e5343e9d944e317fc7163ad4a624a98c1b82890f6a6d060863aef47d4765eb7fec7d6e4f5aa7c07c293,
0x143b1f13df69773b909459d77ad676a321e516c3bda5dfb1f072b8ff179e229680bbed20c61498e0857d84a45efbf7f5092431836c37b1e161ebfc823bfb1ff3d592da31a19da84f31bc35ce934b932dbbee9c096206dc734fb79f6462371039b757b6f593238998a97e0dc757ec6c1d751c46a4720275181f09b4239a299b323a24a9dfd29d3b65524a39739df5aa29a7b8c1d8c710c629a371b11b949d77d88241a7f27c901dfd6ca8ee630b8ceca8926d060ac5162380e3714602d2144a1ddfd8fa1e0e571fe2e273b94c48d34431837347745452763eeff9e4d5b9f009eb55e7df3ae7056b81a3a921a5aa7c27c0c182692491a038e7f8dc8b614010d85ae4c0578d953b98fcfb415138b60ddd208b6d3bf5d1906319891d8f83e0eea09d76ae589e636ca3b61c09caac60aed704bd8c248068353b44945c4912fd8f94e9c9f57c7,
0x317d682057189a788dad834d5062d22c043f62763e53278c750e5b05945a43925fc35fd75806e818e76334bd4470a35bec7c1c7ff3f2ddd0a691806be7d80a302d5d3a45952143946b6141d20942d87f9f7cf0dc39b6daf873f15c3f47988b157cde9fdfc888f239657bbda43b6dbd8fc1f2d56f564b68c68676a13bba3c34c773bac996c12e5d6bb6e6725840b6f7ced2d4983e0c9752e736438546cfd86233bbd4545d763eb79356e8b93d6fb1f5bc5c1d7382b5c0d121ad4ad55d4681b0a7f915be9dd1ef6cf80b5517d8f93eaef6c0eb776ae5b272df48596ed211e8a415d8c61260b7d76e6ea5da856c165236b56305a482eddb1c0f6be439880880c3fcb7d4d85bf9daf873f15c3f47988b157cde9f238e595eef6908f4520aec630930f3eddf240a18f6bbf58c25aaa7a8ba3e24513f2b8aaabbd6c1ab17f6f8904c3eefd43f7f,
0x31231d1ae705486aeab768c3a2d50d4ae340499fe45191301b0a66a2523716286a38482493e2758c353414b6057460b5cafb1f29a1e71a9e8f821a9b379a14057053fe49f14ed602410e287b0afabe51c439880880c3fd6be9d752c1c753b491a06fe45301b08f31aec7c1c62ed5cb32e38917b3f07d18863b1f1ff46d121abaade1d16aa923413f8c517a231d3a2f29a4609ab722310c7462980cf0b61aa3e52093b519e12a44e90c762728296c35641276a33c25489d218ec293183485277cec60d212f5be92468092a7ff3e94e9d83724ff3e25dab962764e90c2369b456490acfd32508534b5c4ec06649182eab5266284cfd6f89238fd5b29439635b040b7a2857c87310110187fb13b896dd25439db91619638f8dd3c4993186275ba96c236b4941851d0fcb0149d9b48f677c630bae933626b79d76908db316274a6caa1248630,
0x8b0c1cfc823f551f2eeb8980ad8437ecabc18d0a379c1e3d1e5942c61f9d595ced074193180e879f64130fc4edcd592da31a19da8cb8e2cfd18993c107ee3b9d8f94f126fa5c9a4f16ee7ceed5cb32e38917b3f07d18ae7746434d1f3ad52dc6826d27f65c2b17c7213424e24b4d5269188ad81ff3e9e68bd8a8cecf49144d09385292d4f49a2345340ae9276b415008339344d5189d21c22280559bb997d8f94e1496f366f0ae2fdac724da13424e19824b03e93456cb7d1ab2e341e79b4f3ec7ca6b77fc7ee63037cda46b4f635893c9384d11c80fa4b15b24d32fad212f1aed4d4b66a5ff16fa4fb966660adddab962723223645e3768ec78c460b9d50e5b9246b3691ecb7d65d42494dd8158d7462b7a2e5becc63fe3f72453a4384148ab0a4004c5063b278d210a50295c85a92d84baddbd30f3c29049dadf56720996fa53a7,
0x90d19bdb12ea764f28b9b690c910b750ef39e212b6f61919d219855009e60c632cb7d8fa877b28b0ccc3a14b5a8c6610ded1df9f63e53ddddf8e6f252804c25aa6330bcb1870fb6f5ee9ec96b77ec7ca789378fd5deed4277ce98d2b1281299d092ab533685985a5c138a0862763e536890d5703461bd4291e06a8e08f88e48fc90481890977ec7ca64babe24de994ed4272dc4cc4ac2dddfc27992754fb181e449e25c49f6274a6464bb4a0e5d95299d092aa4f1b80b3aefdc4f0c571e622c53f9b91c5de90cb04cd0910a393c6908fec4ec7db60e4b77d6f5dfbc24f13c4f81015aa603bed20dbdc4a433059a12224f1a41df2868bfae496c2b8462410a78674c4ec7ca6add7537e241c94b78e39da7347a2743cb2853198c3f34c2ddaab5c92d8d34b00b608c4b490fd89d9e27b680ad518313b1f84b6d21b4743d72d7c39f8ae1fa3cc65a,
0x7a277f63e5387a2fc9996f176fb4b298eb60b00a9b95a45b62d42ba30638e1e065f63e98417ad43f4c6d4ebdb3e02d70e995ac684bec6c87b9db7418b2df63e535fabbc920de4a98cf6c985e7d8f94c975737b6d329da84e9989a05b9a94ac2dc9e79d2192216fecb2ea103a08b0dbd18cc3997e152992808b33f4621f02ac2d4d6d97d2d02ca1f065f63e53f39bdec96a9855a898c1ff9f63e534d44dc971d35a788a013093189008fb7f736f3ec7db68f08f857a2e77f84f3337e491c3cc03f9d975ba6d26c36f63e5347e6684c0c737a4124326214024226303c2419a19c6fe57da2e77d2192216ea1dece568b06103a0efec7ca6cbab71bc1c94b79e6276ef9e67ebc977f5439c096017f16d95016c1b89155a45ac7705cefec7ca6f6d3c4f806f4c2c3a631221251241a6cbeea5b7c27987894fe6e4a4713c5bb90f36f63e534c0668c7,
0x37f9d429d7668e0f68b1eee9f49dc9f09e9e7df3bc3118599e64ccb18cf81955cd95611d261a1c86f22411d858b77d8f94d942fa5ad5309f0931bdd2b9fdb9bcfb1f29d3c7f8e6f4ca76a13a662683e72fd25679ec6879160832ef254d42967b63ee4d6afd30b7f4c62408ff63fe732f46a64ea59fa503be8c494ccb9da3a11426ee0fa9f3ecda2b21d93bfacb9de16659b7f7125ad4e94d97cf3697b6e025af3ec7ca6ef8d1ae037ea77690da38fd2219747877d1f13b93c13d1634fa4f8282936674266cae829422554322ba4844808ff63eea4a64e01bb7ce2342df25188a101ddf9428fc77f6149df8d249654849877f63e17d2d6a98498c49049507ed5491c19281b6928997d8f94f46d158a21cdd9bc921d49d698c9dd3b58d3093d1f413e81d3e1178a09471f90c47fb1f29f9ea215bb766f5b839296f1c7a99da732743d11247e6cbea760f,
0x7942fd467281cb497426c2873b434ca948b35281828e6bd6020b0e286a1b7a87c363a1419ca41a0f135fa53b7bdd3e14c787f3ec7d0f2792eaf29cc1d5ff0d4f22c53d1e55461f072d29ae6deada3e1266bfd38dd7b13ad24e1c9cd1fec7ca687bd81dd1ed7dc9bd2e92fb12db1faf7d9a130102931121931a12023811cd020a88a812e22793992d93a12c89992bac4833dfd8f94e3f37d5afd57f6343d20079977a657be9a11c09a89adefec7ca75f9bd21b46911e776a13996f0cf9cea4a659fa5616ddf4a04624a67422cc08dc7824ac4b40bfac979889419c196b5fec7ca7a377c6890e1bdd49d69dd3b4f47d007f3d9c452c70109f543a7c12514133a2840c80e71c679f63e17d2d6a98498c48849533b9dc33cfb1f29dde6f25f3a6509d341e1935135abfb3a3825aaff63e17ad530a381f093188f9db0739ec92abffddf75fec7ca6ef8d121c,
0x16a3d6d7ec7d0f6da436efc39f8ae458c4ba446275a83ca07a5c6bdb79ca2d27fea1db7b1f29a1f519ca38feb378e6f4662d217e6c287a7aa9434c8b35281828e6bd6020b0e286a1afd8fa1fbbea44f2374ad423010cf7564b98ccf75028cadaa5a452fa45152e925bbec7d0fd1b0767f3dcc69726d7cce53dea1e2398cb835f2aa2c91434f7b1f43d198f7262c90724c2908744784c06c033847e98ec7d0fae0c4baf3ef52da4bd2915290be9144cfd31a5e37458444162d4ec7ca687eefa337c8f96275a846083ce281c8b1260f62d7c4648cc52157879126c480658082c38a1eeddf63e87bef625363d34b93a029fcddf63e87eef896dc8c4ee95a8f5f0e7d160f29b79ca079947ec6c66defdedbbf636fa87d7eb68c1d57ebd8fa1f4b9394e8ae56827d5b432da6efb1f29a1e85c4f2e6cdf2313ad436fcfc39fa9e20c458,
0x9f98c51e1f6520d4ea1f07c2928f3ae35e13fb1f29a1e858cb5ed7c39f94e4489f96235a8fd65b85fd493e7448bcdbce50396b19219912ed7ecaad04ba8424984d44f93fb1f65c1d482552cee7a0508255d3a23b46dddfd8f94d9f21b8ded84d8c7448134cca255d45e7904208bd0259ccbec7ca687ba6a78de0fa9e7a104f74f474517515cc28e2d264658038a82c1a8d4eed60f4202ce40cf7b1f29a1fbbd4f53d1111d133e1be2ea33954394754a1a640c7ad600e2a0b06a353a87c37418c91cb18e0f57af61f83d9f0d2103bbea2f3c86d60f2ce42040ba763e5343d0b19ae075e2f02f29b56a57cf4ad437ecebfbe014a2248b05f4c90314722d5073a61bf65ad16e0c68c98caa5507b87885420d913ab20b00a84e9d8f94d0f42b5e5e15c0ebcd19e974d2e4d5a1afd29a1e856922f267657c479dd6a17f7c029423244ba779623,
0x23e5357e83f1f1598c33662098ec7d0f74e8daf873ffae7f31078cad486971ffa76a721d3a9b9d136e5a539543bff2d754826c0b3937d8f94d0f65ea78e8a9e8df518b2d29ca28e5cca1ea50d32063d6b0071505835119ddde7be7b2facbbf122f10a4503e498b0931d43d18085d3564b28c98ccf74ea1ee9970d1b074c73f74ea1f2e07b97bd8f94d0f38c1ee960e379d103d8b5f1da2332f44db5edb10d29600e2a0b07b9d3b1f43fff5c0d18ebc9b1e948af9d4d2e4e32d7c29bcc62fa62a07c4b4a925034c6a750fa2e88c6900bf7649079a840cdb9529bec7ca687e8c8999bb1e38961233318be98ad7d470cd8ef18827719d8f94d0f83f77374f5aa4663fa54e33a87b3b2be1794ed6a1bf67d4b5f0caab04990be63255254b53b1f29d173484da84fe82fd20665895750f52e66e2262328e2e555495a5ca5246668a,
0xab16a88a086979b8d2451163a3754c31541f331b8b110e7304be94d0fb79d75423a5639afab225f678a0511937f25cab1d3b1f29a1fc9c74602f6d8e36a55a33a9eb2aa4d582b588cd4964a8e0f41ff6ab5b2893424d7752d1dc96301e89ffefe4e94d0f0ddd34b9bb1da27ad556210d4c63a92f956186a3cebb8a0011a72793a195483aea76651fe9fc017fbf50f74bb335f57d565278e9d43ceaa90d1cd7d5f55949e3a750ff64750eb9afd43dd79f7b12ad45e5e99db7e3d1a3846d7c2a12485e25e4dd81d551672a65f92ea1e5b191047a879131191dd684f4119997192c60ff4a3823d8f94d0fb7a15b6d7a436a44fcb11ad43a69726fc4f20915f3f792f3e8c131cc5610cf65633c424976b1c5697a0697df38d66dea1fa33dc45e6be98a3035fdf8acc64063107dfb1f43c2f6b0f9674f41a21a6819fa51424c2c626afbc94befd,
0x7b820564184942feffb5d5260f781f12cfec9e49ec07eeeda4142490bc11a53908cd9bc2a15c818831325bd43dbd2aa96c0afb1f43d6afbcfc00e1def2a54a248b1bfb18125423d069c15e8c92b7fd6903ca6f65d9241d6720f1919b42de97d9032677fd43f52b59da8d8c143241db93051edfe4a1281a6147a87b4854f2d492143f98595c4be40c41925c2fa64a111902f854c1efeb1d1b6b06b289a26286eac8741078c4acb51ce6618a3d43dd3554b1c17a87c7a3471242858c3f3a9e2ceaaa97e4ba87d6d9125b16bb1f29a1f35c74ee9dc65183635ae8d8c1470924948c90e8dbc9808ccce0f7b243b7f69aec7d0fddc1e71d1ce913d6a88791988d19964e7e0f0a88bca3cd79aab60b5dd492ec604905fef9fe33a87a8f3763df4bac675c5709e4f2c9ed10c0bea1ed204b82f1f0b1c3a957c4bed7337fa346405f50f25cbf38eede59478c3,
0x43ddf346d2079a2f1d54bb7f8520bc924f0b9fc671fc9a160a48a9e8ccf7eab2b26f533e0ed93a5343d946793cab3aa460056f9ff4503a455f32ea1f415a3268a7a3311a3ae29a0ffaa3c75cdd94b85ea1e2e8f289958211a8e4f06ab55bfea1e75cc1416466590f66ac947a3c8a5032c23d43eea23dfd47356be12db18125433b9fdc109288305f9aea1e3d09dc07cef63e879dd08c7f9ab1812547152e09f7cec1e6ba87a6c73c379d9de16468e49990a77a879dd1133104c7a1466712a5c7d8a922f0df50f05c7a13b953a87ea69daf856aa34ee9df3d52c60a192003d47a5343c37690a9e509241632f22a42e5b08188324b900132a9dd4b271dd1d47f630e5d4729f63e535483799919732972fb1f29a1fbb38b481da4d93d460eab5444d26d4f46665240051ed56bc5b01ff50ff4cd5af8547bf96d3b98c092a1,
0x2ad2a9b0679d43e93ab18e39bea1ef20d298022f1ee4d58b978b6ac40d79b8bf07856db535d43c9009322cdd092a0fd43f6ad7d3693fbeb179e51624c7479c1d0a8d0a23e6e454bed750f27b5f28d03e794e9ce401dbdefedb5d43e0fda93cb39af850258d5197df360ab42b760d0826ba879d723013de33066ec4fd8f94d0f68cae09b37cd69726ad075d1a666d23da8b8cc0dd133a87d3daf862ba12b059fa64a102f0ecaf50926764953fa67615214a391d707cad8afd20620460c2750f64e0492a99fdf58492545e4d0bbd3d1988d1c9a97d5912b65348862be4883bbd69fac79522eebbec1c3ae0a032048ee8c13af20753aec7ca687a85f58498840222f2b4639bdae1d0868673ae8d3109a21da9e9908cc891aa38c880e91cca93656c8072509d43dfbb337fc694dd302113aa970fe0f95e56d81d43de521487fd,
0x143fe6498481716bdabb1813531041ea393396755f50ffdd4f1d153d55cb3a878b26a620240abea1ea350ff2cb390269a321ff52e2d918836c6d06d52f9475b36653808fef50fa7aa9e3a2ab96754687d6d9114f39e58cc8d57d8f94d0f3ccde3f3ff7368a40bc876958d4b93945a458d438ce85d4bc6e2d436c6c03903848986b4c4079dfdaf167edb5dbfdea1e8ffdb4728d55a16752f221fbd43d1f9bb47544760e8ac5af88988c961bf63b4ccd5a52ffbd9a28941c8a5f50f3ccda2901da56345d5e97272a632c046619dddb42c404ac79d43cf2d1d9fa8d36d33e76defab442e8949a21c83cec7ca79fa2f6d4df275f53833204f3fd43e938b5979e0bfd6d750fcdebf514663a26becff63e5343d8c31cf2b9ca350fd5d9f0a523240c4a4d13bb0e41ea3281e763e5343f3768ec7a89d158b5f1191ea2337ef3fd56150ff8f336c425091b460,
0x47ca7e9c72f07e6ab8ba5c9ab41d5939fc0c7b55ea1fa36925dd8d3f3fa87a775d753198b5fda42231638967151e2b28bdab26bc97a87a7731813502f17b1fe48f452e4d5a19381abd29dbffeebde9226abb12f256a5fd6a2c763e5343e9727290bb9b5680b6b48646848a5aa98c1ad5ec7ca64643d137a14683d0c3d8ec7d0f479ddb69991f2c4ed7564bcfcc667dcec64c1da38a397386423716b893685ac79a5ff7328d84360d7bf9d5ff7a7b1364cca3273d4f9d6c7c419399e750f16885d932afa879d77a6425592fa3275f4bd4845ea1e5f9c48a2a438750f7903007e2226b1e19b45e48b6268bc2b620258b1d8faed091f89bf88b294e50a23e67ad1ad4b9828bd43e2eb825f2285db437a6dbce53c5d39c8a2a38763e87b074d64c1cf2d1cd7c22fd3f579b45202d63a23b4a5c9ca8b2d2994,
0x1b1f29a1e854865a66925549b950c3e7da80f821c2976762051eaba5229c80038b7e48981b1567a52248a8265884348eeaf50f57c0527c56a5dd9f5356bfd1444635022f6868ec095d5360b4048d9fd29a148cb4253852936cc1870f4d47aaf63e87d8d5c5d2e4d5a0eac966e5e20bb1d8f94eeb378f4efd05f9cf8bd
]

private def stream9 : List Nat :=
  (List.flatten [stream9_0, stream9_1]).map (decodeChunk 11 256)

private def exportData9 : List Nat := [
0x24340428341c423414e,
0x3100826248714281a9,
0x53804c20862851b0a08301830b6,
0xb00984682808482685bc1c309b,
0xe24aa14a8250a320a,
0x2808112828787063c143099,
0x14240968a414508d00ae,
0x4a87422063c1430e4,
0x590b010c105089611430ed,
0x243a0e240b013d,
0x184a02008208485bc143187,
0x142241c2de2413282784a141a6,
0x1a01c042830db,
0x4818b00a01b9,
0x2684202282828622175,
0x2a041080b5821ba,
0xb828a28e111471c34318e,
0x78d1c90a10134,
0x254123c52a14280bb,
0x3284f10810c305c,
0x40c0444210384420c2,
0x241422541040b00ba,
0x13094082808484943167091c30c1,
0xa142820821c3284280ea,
0x3c17031a088e3430b00de,
0x41c52468a48a113,
0x230b04d01200a1,
0x3501830083034,
0xf87380c4142090,
0x52c260e44050098,
0x70cc0d08403e,
0x440c24e009a,
0xc850a0992108444628a08b0a8,
0x70ec07023092,
0x2301839c1200bd,
0x40a01c081830be,
0x140101450b00bf,
0x1408124283852a09250c20d5,
0x1c26848550410209c,
0x1b0e48421100d2,
0x4a141c1c015,
0x4020a2448421100b2,
0x501008282a00b8,
0x1058080a00d7,
0x120240d000c,
0xa4281010f1212094682037,
0xf01828410410203a,
0x68485c2421094512f0b040,
0xd090986a5142a1822d0b055,
0xa0e28a1684968202a,
0x409078d030421408a,
0xd0d09848508d0029,
0xa08908828a04484802e,
0xc5808492062850109228058,
0xfc04412347409214506061c031,
0xe28a1684968204c,
0x340d80a08422890c094a21089ca24236db078,
0xc481a0c410942c183016,
0xf042068442021,
0x194114341a4210904216cb028,
0x6240d071208b0019,
0xcc0428301a,
0xa044c80e08d001c,
0x1b502824404714020,
0x18081423428214024,
0x88060c0a0054,
0x4f0449809a8842d0c504a01d,
0x1208903838442115003f,
0x170482543338e10868678049,
0x48881c1c508990061,
0x5405090b404168a071,
0xc814343870278c842269120c04d,
0x204b40a16432a064,
0x4a06528842a284102075,
0x2704320d449211c70448046,
0x482240e0632211d0062,
0x1020409b0a11d0077,
0x160144824867c289d004e,
0x181701a0e29508802c,
0x12d01050300a0050,
0x32c4a070a0d0057,
0x115822e026a2545a1248010,
0x1090909a0a12828238032,
0x125608704831128a892ce1248060,
0x12d0d08852895168cb42207c,
0x68485020ca510811b9c38085,
0x2290d048329442168cb422087,
0x1ae02a1630416a509c26b050204f,
0x22b010a82854250d008e,
0x2a0e09a1129442111c26804a,
0x14e014241c13c22511124444709228082,
0x542c6082d4a21096b050203d,
0x1b81c98225320ce027,
0xc80d024820ca5142a18521c039,
0x2808684a0c3284c88444c612518c051,
0x7848528842d1428083,
0xd029a38c250c18714a11282040c07e,
0x2502028184d442111c24a1c074,
0x482844e4120c08d,
0x12890e808d4504ce08a1c05e,
0x28d41e1b003b,
0x4a141c1c091,
0x1614681088d005a,
0x12810d11026a22112dc224a1c009,
0xa116432a025,
0x14a6844120822944805b,
0xa12614a81128da08418000,
0xa048111a04d02048,
0x8902410509251088047,
0x225a19033b0056,
0x5c0c41071490b382628003,
0x6c08209c228670458007,
0x6c090c1c22867045800d,
0x7a0e6a485870001,
0x2e05020e28a16888006,
0x4d0c81132221088e1248005,
0x6405044d44212ce1248002,
0x2782340a0b8888844ac2422c008,
0x9c9010e14171112445a1254d8c004
]
private def exports9 : List (Nat × (Nat × Nat)) :=
  exportData9.map fun word =>
    (word &&& 2047,
      decodeExport 27 (word >>> 11) 0 (0, 0))

private def stream10_0 : List Nat := [
0x31625435cff2d3614fec4fd145f932a5f625f5ed78efab131efc4674ae5e0f8b912d2688aa8bf93b2055541f6b4e153da6166183285ee2b9c8950dc2875c5abda6b491b3075145c43286b9da71ca93d7afe2793282ea4a8214a351cca959d424ad17d58f18a0f68c18c14ad98309292297b4f2dbb2626950b48c18bba92c60c950d492798b64608bdb064a836f4a86bca4c5830cca688dea815f83d83e57192a1ae7f96963fc657c76f7d0a51a8e654acea1228e568aa6c3d5026e25a4b83067df78983162def36ca077419bec6213084a833d12f3286dd931351063b5a460c36f30663b6b4a4962b208fe96c98ecc0cf5cc18dbd8edad24f8d8bf6758c76d8f2aa6acebea61c4dac7ac74d73fcb4f2f8e9e342946a39952848a395a2fab1db1f31e2f78fd830664c189e46fae854056c9b9164f2dc7a494c7ed698b80c2ac4ce3e69bd9582b13b1eb5a6d22721da9e52f66649286fc78,
0x2723c609be62c04fe3e2a5d508d72134fbb15ef0cb9793e2d9b33d6b9da77738e2945a14130c62c8b34212c562fd7f19da77f05bb7eab6b9e4f2d73b4a795853ba527af5fc4927d242946a39950a3afab1eb1fa5410da5c1c713286dbf37b880ba40363e6890daa99cd2e3254795cba1b6b9fe5a4ef6ffde6efc9ff8ae63419bec63638a30845921b33d1dd12f21b6b4bfb5467df3917b880bee9a27bf15a5436eca42a6d83b157d26667b46508adfd2cc9f4b5cff2fa57b4573c08525defb8b016526a1f4b7e5a68a2ff1940a39d29e3135b1d2fab9793e3f59918d4405544d13e96b9da6541249dd10a5165483ec52bea61c7c634cc58c7a7d2c7ed4e2e3e2e05e75ef0fa689dd37557befb20fb5fda0f94e9f4b7e5a71c397c5c168b45c07d237c29c6669b69a93b075b25eed818f2c08d8f7ddd2219e30a39359c5268b0830f9dd35cff25f82714dea45a5410a51654c52bea,
0x928761ae7f9694f2a4c8c024afd7b132433330a361d36f465829832050677625d43b0a66415d8146d69b487f6b78b6c2c0bd5c507308d08c2dfae11e11aa91e23367a54f532329a2955d7b021ec1981f245445c456146146d6b27f4b32714d8cca0132cf5ad35b0cf4e28e90c196c9830ec57abdb5333aeaf890d0015f8ce58490db25d23433bb16fcc8e4d136f4c472f27b328d2b447b6b1477ec41d235b89832052d91c536471b7a153b727766349ed9b8b5a6d21fdade0b01dbb15bd590a4f13599eb82e297b6e2748f7edc25538d9eb668b0b8a02334cba46b9fe5a6051fd3c69b96fc50119a65c537e5a79793deb7407d166d344e91320d04468cf5ae7f9694f2f19ba48c4db3d33360038a3fb5bc5f31604d127f52ea8586850119a653cb7e59e9c539793b4d62d5b56559917ef6d628f3962cecb3d6b4bae60061930643a5a75f34ec3852be0cf000e29ae7f969b487f6c24,
0x146fba3c9359c51331ac63527bde384d2a09a28b21ce67c1d4390246714df9697fe4f2e5e4793dc762db95a259d26b18d2fe5ee202aa268a575a5850cb23c396626d73fcb4dfb604160026f5b5ec6e7b6ebd5093db153c8a2cb0708c12a0c444cc6b125026c4ca112b7b384df79b77095a1ce67c1ea636626d90a6a09bbacb6ea0e6893cb4a198710db5ced30f9c714b15860a24a7696c96199b4aaebdb75810f65c31da6b4e372443f95ead7d758d416e13b892d30c3d141c5d1431da6b4a1b35f08a35851d82431da32c5f562d33726668ae2b52c2146d73fcc8c78c1257626852a5c3b43b4d73eef0fe296294495ed121b49f7f62c03b0d73b48a3214a33d8cb18a4ad17d58b4cdc9917e688ec1171833061159d8baf7b6ab49d82c257c19e00051b62f3722cad8f65aa9ba2e6b4d1543a5f44ec1612be0cf0008adad2c19690fed149391848ca97dd0297bebefa867,
0x4904948f12b44843d4720721b215367310883309e4410331ae7f969cfc678b433009b70b7e53696c1fe621cf1cfb829bc9b509198d73fcb4b5dca49e26b29d78c13093989a24a475e878fa3465b93da6731a7307684109e4731ad3098cec7adc2dfa621a09afb824a09b4769bf3cbc9c660fa2cc8822ac9a0892092a548e635a4cb1cc614396208d964c22198d73b4c3e71c52284c5618b6c28929da46710d7051ac9987834a04e13630bac62e84f5a48c2df87322488d3873f7097e5199cb427a9b0a0cc4a9c536a6b092e448ea5e13d698ca47adc46dbafc73ce1bf28cc7b0663e265a2c2311cc0df1044ce0cc6b9fe5a63296f17023e1cfcb54716003ae5f935f78ee52de2125b3b0b7ebd536adf2332341ec198f89cc22c2310df1042964aeb9fe5a5b6d79fb70b7e738bac04cc316e772d38ba84a511da6b9da4ed10d8e109ee957a091167cc4df7d872a85,
0x7d07d48b16c976961baf43d5bcbc87d1ad37608b1bef376c13c497c9ace947d5ad27209116bb06358a80fa37e5a797aba93afe75ec1a12b604be74a31a3cd554d11cc6b48cc21b4854d9c21cc3ae38536240f45e1c26b9fe5a7979191eaea4fe3656386ebd7f2adaf6c7e1332461ed91f19aea68ac347826a24667c6ce398d6938475c3b4bb03902c0b643989a8b0d650fa0e135a5d7b6ea1e32d8517921a264226a3187f3e8d69398bb4398dc1899ec33b4d73fccd43a557d4eb57115d651358542fba369b9f51de026731ad37aa444cf1b0721bf2d3cbc8f5752737e53aebd7f2adaf6c7b247bf876ba60b2d18d4d124436755430a1c26b9da71b21f38e290a362b0c12e003ae3dc5ce41c43449017552c6635ced3690fec7096f0d7c37a960426f6c3308528cf632c5f75694de2d424820e42d3afe87a688d49a0892191a13d69aba93debd79f43b73af34499682ab0,
0xd309f8cee708d7c2769738330ca8b0c11373d86e909eb4c8f27b60aca764b12d92bfb20458d69bd5026b0ba8330e8d25882ebaec53343c44d2f20cc6b9fe5a79791c584493f8e2d3af386acabd8cc32c62d55e1c7875d89a24175e4906634ed0fa177d4db044d7bc9d792180ed35a6098b03060fa34ee77d73b49dcfa0ed10a519ec4bead29b64245884bb14d15a68f0db3b4d6990a75c9b3b4bb02c03b4d73fcb4f2f2308927f19c30cc2167b12fafba6d90a348fa36e3accaadaac8d61df198d7389de38a4774868fe288cc1df5cff2709e30495d0a51654c5238661c3e8b9c462c503b461460865f79bb609e2a4a9285daf51612f43a52f218d1c26dc95ea9112ab067c8a818535cff2d3575272bafe75ec19aa4432a317bf8731a9a2580d19da2c124a2c35ecee997aae478b0d9e2ab1c5153462d30ce3bd83e8133e462d69398c501463b45e2,
0x42944faaf68f024aa3690dad323c9dffaf8ae5ad8396730580b293508c5ae769b78fbea1a637ec51c768e948c490c85289f55ed26b6c71b3b4d73fcc8531327935015e6daf96a90c23b0a46c9aaf490f921b5cff38ec4c9bd758d40096beb6e73c16a8b02981fc7690d1853521935a3690db30d310f7a796b4dbc5ed3285d63505e90b65072b4cb490dad323c9f16ce935a450c697f2118f35513448c5ae76987ce38a51fd8ac3066c8f4512511ad6cc2eb1ce18c18aaf4893a37308769ad2330772683b46b2c0a62e89a90cc6b9da524bafc538442945952e43141eda879d7bb45e4ade3b4d90a7b49b384d73fcb4d4313e760096ba1228eebf146608209a1d293c950a5a90a51bda3ce7bcd4a2ca8789334699714a60c4a26a24639c198d692362088bcb88208d33c3387bc9a35cefec71c526182892b285d635f35039c3183155069204d048d7a467049c331ae7f9,
0x1ef15d0a82563fdef2111c26b4c563fdf011c5be35c5c00f03831ca11c6b9da6302d34296e130bcd60e129d00f9f63329d6b7ca5da538f39826699e9a757c6623c933b8deda0c889138939a370e135cff2d35793ed5f4579d6ae28484cc55907aaf40c4cf5a69f38e7dad2a7586634ae1369cc2bf6ba7d427bf3cbc8f276f4b444caa7fcf590da03382666428dbf3cbc8c8f8f963c99099409a075cff2d3728fe5e3048a32f1404e2213b0a1987f6d57067740876768d7c28b0708c113d93677d73fca1b78cae2e870877cc108528dc7de6d952b1a79976774584bd4e94bd0634bc8769ad323c9f15789ffaf8baf5fc350bdb1ec91efe1cc6a68960179160961a26aab99e2ab1531748b2174d73b49341a71a92041775fafb8e2de91c250a495494214a2c31377353d9494c39130fa8e293e481d691983b43ba43359603db6a6268ba97906635cff286c57462384,
0x50969efe5b1982383841b20bf09ac32a36054fa7d4fb3585475a4660f39f2381b2b0c33235cf38cf6cc694709a09d2cd286cb5a73e470994331ae7f969b5e48879404d0e4f25b901995e04275f53ad494ad7f1f186c8a594d8b684409c27a28d34530d77a64139fd36932b3f1fe5aadf2168b709edaf4b6fcc21ef5ef0ff6f828dae7f969ddd703c68129c8c29e214a2d7c22fd7f3d8a752e0d09bf8a372f69c5cbf296a9f2da9eea59992075a52e8bd9edae9851b5ced2de8709bfa05af845fafda10a1051933b4ca25b84c8e02f6c0a7c662b22b31b4103ad2de8ed0f28f8d6bd78053951c4f33240ceb57d1da2563645b486b5e689328445a009a076f7a5d121b5ce4b77a6530a9c1eda9f2da422d73e3c245be20f0fe365619344eecdf3de1b2d699708f2c5eb4a3b4d73fcb4b7a62ae04a756d857a1c0f6f94647e1334768bc07c6a5dae4f9d6afa,
0x48d1ae12c672e548a5d92e42e032c2e25475cf23c265125608798b647026fcce66925c7bc15d48ff15ec65ec5b916918ddcbdb5a6df07b2e18bdb6ef4c95c0cc6b4c8662929d4b830436e798cea2691845c65856884f5cf0198f879bbe1328c8f22d231bbc8fad38a5228a7559c1d9625b03355ec2b62b4427b312c22b8a1d03ae769a8a05af845fafda10a1307a4f0994495c29d729666433bb15f85b30ff51d73b4e2924e36f42723085658b4d5a117213d73b4c551425a6852db8555b43257b5643612be400427ae7f9e5e4e5191e45a4637793eb9fe4a0927314bc727b0c2f6a7d0b590714e2527d73fcb4f2edfc6723da20a72308b885b2c56893eb9fe5a68494f2d79bd3c65727a07062ee8cc8efa4aa9681df969e5da6a4780cc7c93b7a39055b360526b394e9ed9e729fa8eb062be40eb9da50322922c512591e136be117ebfb6c684,
0x6def40668cd066b77787e459a68ed35a5e98a723f74c38ccc1df238d73fcb4c892b7f19c70c6f0610ad0ad88b8e30419ae7f991fbdb7e5f8ccd9d719a3de4ca716898c54af674a4a4ddc66b5cff2d3224adfc554761c31bc62937945de9af31d3066b5ced2e3951b18baba3c14279eef3c8cd5b27decb92eac8a4792b62b45475ce9102f8cd49f06237762b0cb4ec590a998ff7e05ec338cd6b4e2929d3855640ceaf900099eb9da4964324523cad715a117237d73b481e9994494c41ba07fb4cbd867c0c9d1ac16c8e2df2138d786686ca9681dbb9065643ce46e708335a470471b335338408709ae7f9542b8fc60920ca1452635e204a5c5ea5871c6e419ad29bcc9c9b562c11dde1f8389169fa2ddbe17b6b9da5c692c24331494ea450d3b7f07ee3a5c660678a26e8b4d3342dd9267ae7f969a8824aedb05ecd7c22fd7f6f183c1d9622efa992e,
0x109c6ef6885658bbcabf7e79720c6e884f5cff2d3add9f1af0251e94ebef2892a9e5860ff1591b3831c90f01ca0ae0b138427055e33e046c8f30d6b778dc26c992472f4d5b222224476abf796234c24de28e8dc26c4799458b11146f066afd73fcb4e2be304eb7aae0e476bafcb0ae35d12445165838656856c91f5ce92523c26c104b23eb9fe5a6a3e30495eac979f4886d819aabec51e0a02f4197b643b2258aa3788d09728bf6ea4aeff3c934aa5b551d73d5e8451b65c8e24ab14896afd73fcb4c8d49778c12575ca255c83863788d05c09b8bbd32e24782116b9de52f4262dbe3319a19b055d7422d8d0b3ad5f42a095d5e470df4df77b76916bd2abf5cff2d36f8a63deb8f979d4972bd2944426144abc927e557eb9da494ef6fe338e18de314a2e471798845bf2d3cb9da0cd58a3c5e85b21060cd6b48cd3d310637f5b23ce11c0cd6cc7ef,
0xae852dbf672ceb5f53ac2b9091274ae343d714441e96e3fcc3e13d73b4c6d13d63b6311bf672d7947e2d09345f23adf51453761adde1f34691f7e5a5249b624508a36bbb2f23f2e768418e2d5794e3d353ccda99a475cec1daaa14cb8cc2caaafd73fcc9549678c95373789268bc8fae7f969a86b3ed6de50d7b1a3c666c159191f6342d5e2b97a471522dbbc8edbb5be5ba0fe2b9ad31a0538e5c4bcd6cd7039157eb9da494ef6fe300e1a433148e2a2e85bcca5a91f7e5a7973b425bd314e48dba38b15e53e475cff2d3224adfc671841c31bc48c2b42b645d0b75165d23ae76971c91ec62eae509e7bbcf3578be2b9278ded37b442c9f5cff2d3cbc8b741da49fc64b15554c70ca74714b8157085b2293eb9da75b27ede2c014e8a24b618dd1698ff1597b11b0e61190cf8139293a1e02d9ca4275be0ae0f60f85ad2320a00ae6b9eaf,
0x17fbee28aedab847eaec980d593176e91d78c063faa3ae7f96911f2fc78d87797ceceb51b0a93d592f3f236250123d5feb92c676291bc29e4b938837045db60f2330ebcdc1af1df5cef688528e293883702d64bb6379cf5f7e7973b420cabe4f424e2ca79e7cddd29c48f5ac8d0d5fad36c8db17e4ffd25c23e5c6d773bc9555f1b127716cfd6a3a53b357efc93ee098d46bdebc8fcbb8b1da56a3a579e688f55abafa13deac891f5ce4b19d314a792e4ebd071e7d7d73c8e4ade9314a792e4ebd071e647d73c276c8a7923ded0cf815a94525addabf2c40b66212643fc8fbebec6bcc5e5a19fe8ed33cc8f34523eb9fe6de852d826df2bea75adda1212b08fae28883c7f987ba69a061cf78fe7c1ebeb9fe4cdbc6575abae561350794b484c2b7a5b1a1565abea75add85726a92b8484dd67107bd7b523fcc3e13d73fcb4c6d48e4f58e47e,
0x908d48e394389186bad38111c85e1178c1592a067c1cea0d8d86bae7f9698dabf23bd5015d63964aa2ad035b6218ba56323f1703772fd71af5aaf0b3beb4f2f564b91dc12afddb872c02c22c4489af55fad252119dca5a43acd79621611601c3b6acc5210a00cc8de94cc9e1638db557eb4aa57f7f291f5a79771c5805845889134c35e07f5b35635c5d4ddd2ebad728579cbeb4aa57fb948c8492bf6e5f7e5a7873ecb1275485affcbe0d1b805eb4b8e2c00beb08b11226986bd5fd541f35c356a5d750af975a4fb6140799948eb4aa57fb940bc000bd73fcdf961b15f0a8dab0cb6a17ae7f9698fef195d703772fd718db2f590a5157a658a9aab25e7ea89c1246fb9c40de2253b616355004dcaf3d0d8e2e35df9690b710bee894edc9d6c96e16f16fa4798dc4b582f7632b8664c4c8fad2514ae11fabb2603564c5dba4fad2a9,
0xd18ef248192c9d69916a5cf5cb026e9a52d7bb0956879238d1acebc90d1158bcdc12e892492a1fe7b8908025345f432de1910bd7d6960870aa20b9c0bda49750ba105763d7d696be19ec90a75c2f2a4a87ce22fc269702e8f2f5a1eabf5a5822e72882f57b85d4878415d80bd698c87f6b96be1b787ba9ec3b02c0a4a9622f290abd45f84c3e71a1e48ec56c3a973589fcf88fa2032071030d75ced235c56723af2892dc93c2ecf8a3aaf2849a25dc377ae7204c1660b588ed8c5fa1324665e38eb9d3ca33888c1fe13d697caa3cfbcd1a9ea6878dc12e48901c25f423c32d110e5893bd7d69a3e1e35923a79aaf8363c6abf422cb97455fb2d8529470bd69bfc3b0bf6bd71b9a822385f86282d837375569a4767f43c9203d473941bd50feb32b03b173b2d852850c3d5419ce05eb9fe5a43f38a1b1ba31f146c9a17baf1a93d222cf88209a0f124d165ef24c,
0xf7a4a7d8c3c3bb9c268b9eb9fe5a643a42a3fa4b066a498125742ce53a20cb5ed9223700a9961fac10678f715f56f5a6e7d7ab787fbd253ec2cc6f2d8cb09927a6a24441b1344964934ab73d73fcb3e0e778d4385a85b255a37d73fcb4c6d3dc024af06d87acd2cc2c817817d3ec2ed8c2d367c1d862ac3f5a4f124d12f94eab31f587a2eaade5e4c3f55b9e2f75e67b85e40a9755851a6684adeb9fe5a55bac6f1824f10f39f618c09094397e85b05aa5595bdd4b161eb4923eb89d2acdd2b7ad351d4245393c47dfbaf33dc2f2054bb18a2e773d73fcb4d63025f60fb54654854a293c43ce9a47d7e2a40334bcab789c7deaa90f67c75cff23e44245751819ad8a85e62324909715bd8e47c42fc61095895694e3ecfbd73b4c8648714495d7242a1fc00f5c9ea8cd88a90c954a488a3cf4df2a2b0d08d1a1e3830d1ebec951e34f7e9eb9fe61496a57,
0xd516016216107635ce5125e5efda4e40d0b03c03e98adf316046211813f1995b86852704693784643f9c722217e47177e3cc3b07443b1b31cd0c40dbadb6fbf9741a1586111f4d6984f0be80f0695714a37367f69c9f5cff3bb97e5790058c93f2fcbeb9fe5a5661f00125759a5682fa4bc6582585275cc0060cbe619dc2873b5ced2b296f42d9d659669d3c00b942c07f6dff5b54d86684112bc57c85857e2ae35458058458858c368376906ddc947f9822946ca04db9b3f4da74f5cff2d3bb5b25fe76b685771c58058474f7790058ce5e4ee9eb9fe5a543829578e447d47f15c7f74cc315c15cb9737258c74f5cff2a752cc6ec57dff5b6e658c2b85880bcd507235cff2d3c25045749cafc947f30e570572939b92c63a7ad2938a75c2dba9e7afb21d82557eb9fe5a43f5e289c13bc643a0351916e5d9ee51fc86b57fae7163e37443628dce8515b,
0x5e4ca9d3d73fcb4b826093a6579deec721601610738960087f90658c58835e9174f60087635cff26ec9e05758c03d620d7873b4a00aa8a89d6391ae7f9698cca428ba320aebeceb55874e1793c2fb0dd8ba022ab8b18bc06c134cb10bcac22c01512ea6d576a71084bf2b987e2730659579d3d73fcb49471c969c013004ad18a83fab55a66c59fed6961501b6225a308d19d3d73fcb4ba6091ce5b25fe77bb5b471c5b8580584e5df016e95a0bd397d73fcb4c6d72eb24e38d10092bc7229d1bb0e767e77568c54d6d6315aad35881c83628c035c61b12e5f5cff251c725802e5c123f9b172fae7f969b940495c73afdad20760e2a97f63b0be6bd4798a2cc46e1b55661fd590d8815700bf435c24928e2e12788ce0f10f50a1dc1ced69b94bec9368e47ba764c6e61c2fe63b13890892985879b5cff2d23b05753a37649c7bad6f7f58c1f4342b0d5f1d61157e2ae,
0x81b5cff2d28f97eecd6bc6e3962c9398117ebf253064da61e4cc5f3fd6b95c0fa6b4c6d2ca3ae2c83a7cbf08e75ca6001606204442d4a00b0abf1e6d73fca3e5fbb534282f1b9a0be60c331819ed6a6b039dad277c0c53c60a1cee5d7f9deedc71cd0660ae23db47cbeb4dca72fcbeb49df0322f975b25fe77bb5b673263d6ea27b0f47cce4d95fb2c41cedb8de13a7ae7f969be8c002c2f1824b030f315182222096fe8c5397d73fcb4c6d2c72c915f97ab25e7e4774d0b6759470459659a1e69deec721601610738947d1026bcb10b186d120cb983fae71862075cff2d361543d8f8c125acdb081198d198b2075ced38f4e8e486bd77ac42c61b44832e60feb9c61c3e9ad2e0969172852113c3cd745128db11993e1e6d69bdc2c28f6c541e6d73fcb4ba6092bacc3e02cd2b425e5eb6072e32dd2e02dc2d95ca144466eb5f68e25586155a75c3c69d8,
0xaf06b70cd2cc0e2d0cd406e03fc994a71290bf4aa0f36e024bd0f36b9f76d9979862d851258586c448ea18a526cec2e29d2446b62d9ae7f9690fd0b671e62060493daea52c60aa94f0c5a3e3ef6df1533f7acb116c47cbde8b1547eb9fe4a3aa09a7bc62d89b09b90407a84b5b891cca0716866a03701fe5385f9a595487625416cd6974db7c0060c8d89deb306a08768826959736a7547502d02d871c2d9ad23e8a79316dfef534b12c0bf69147cbf7615850938a3e206d73b4dbc70a9a01e3e9728fec5807617cd6255b911527d28040c7149c2822517ebf4da1f4d73fcdea6e09346b9e3206da90443f066cf43c50ecd29d41d51220b41c71036b9fe5a71c947f20891204a6d17e2fd391525bf33634321a4aa0ee1046b9fe5a6bf2b9405bf36d9b1fd18125511007788235ced3c1206bd7864acc4a0ca815f94014136edaa3aa1c9e00bf206d97887e67a87cb1e498,
0x6c630e163d7d73fcb4c26092bcbf867b2de07d1eea928bc85fa72282a865fce36fc4f8cdc6e0d40d0c3fca717c0bf0ee21d4bf5a65f729690fed8117ec7617cca789258dc5ffaf854d410e4d0cd2c3acc243fcc81b80ec03671a0e23b959a08b08788991b25fb2f11c8a743c4c138945506ce071c3adae76928b0b2c5f63184bc17829d304e25158851adebeb9da62e25ed9ddb8e55ea19e518f332534fd8eb147d7bbe8ce97eb4d5dbaaa1a822a1081aa01cd0ab1bd2970b05b5c9b4c75b5cff2d21f93dada7012d9b3eb94b487f628e84ca2c29b079d0b8a757fd64d1d0789890f7bea1c4bf2e233c630a1e6cc1d684f5cff2d23cc09c485acef1045c429e32035061517e4190ecd2db1b433180fed2c2688d38109eb4e1529d5ff43d62a4eb2a057a1066b9fe5a7ef85e0495d4d0f1896cc02ad0cd406690ec71694dc10d07f208d73fcb4cbc78c9479bef8205349383d4,
0x84b6bb1d11e907d240bbc2a2e486adaed75a70a982fd4d2c4c11050eccb8d2ed4eab2b168444dae9de989c2b97abf0ab97d73fcb487e515d26106cae4f69c57a28ebfe8e85685dc272592389b01df067f05cb88cf174173017d73fcb4e24024af61507cb5c0a5782e49b8570a7aba15519f2ff6d4c361043444a1c284f5a574a393150bc15a01b92c91cae8e0cfead909a9d0760b97119e2e82e6037ad2bcf04e2ffcc38777d8b9acc544461971212fd0b5427ae9a5f62058560cb081bd73fcb4cef76b64bf825c73d728b0d3029d50a58c2851331f500e9fec1b27b9b3205ff2db51e2b42dd4604981c12b72b67afacb19fa605a61dc6029e037ae7f96975ca52f1825d373406c9ea8cd39eb986a90a7913c62c5309a4762a4d2077419f15225b620d6e9473d7d73b492b8651f36358b7ec59a3a13d69a52e5f0a9883d7a5d5e211c2aa128fa1601bda528c0,
0xbf22c5e56705f5cff2d21fc8f564bcf9bc025c10a24b215bbc7f08dd58e22cfa776747d8a4f3cf1401e6ef35ee5d30a9681d7687943343c60aa3f7e5a63683f18ba5022397d592f3eead23cef76618e4627428ff5e161d71d373405eceb28a78630b20db03312fd73b4b0a14a3eba780b43a6e680bd2949a5a040d4281b00cefaa493e850b7afb239258faaf26bc2d1ae7f969a14b542bb28765a87700ffafad367ce088f858f5d3c00ffbec594f2d7a832cf1554008fd73b492e7e1587fdad9c17a1875ce5d879a7239ac5da1e502b271ebeda69859fc4b4ba72fbf2e68e6d4a5660e7705f5a5ff244b77daeb9d0a5185c3764f093453c03ef78d791fae76947cbf6ad7c33d8f745e4eb84a2fd393a639d57884c002c00b97eb9da7d7b9405f001d71d3c3c5af2f78ca8cd38a91b5292570c9a4852f8ccc2920a42141020aac93fc,
0x179a5c950d75a5839821c2ad786c9bec3c35d6947c5c5ca0d51fad28191b3e47d8c0d4b149da711fad357a28702794a80bc2346a3291d73fcb4b0736efed21d214d89e304daf2ff0f93c9607c89bc49e602d7a5d9542c2610fe5f17d481d69ab25e7d02eacd88eb93b64de163124437fd335c0af5fae7f9690fce2bfc8e6e8092bb9131f5ca02e5157ab916806faf2fefb10d8fb84f122c282ba6269c9624a45dab46055cedf24bc34e427ad24f8bc6584be568be8c063ef5ced27351cdbc538c0cfbc7d837eeca522d2e4ad0ad89956e7e23ceb5c1bd73fcb4bdc0242bdb7e29763ced1e7ea9569aa42a3037ad3428ad8b417f51cdbc538fd8f917b30e202e9258a3d3ddf618423794e168d73b49dedfa1b1c47bd253ec61f7381d9340b46b4bfb4645935c97f73ae7f95488fc66f11fc51dde42bd7d696be19ec90addce31fc50423,
0x724c1929176d750f8ff4965c48ae7c1f08c2fcc24ced49d73fcb4dcdcf1e234963c13d7bd727a4460bf0ee21d5276e6e64b92ac1ef2c43952a0b20a2c7d7eb4c234ef4ac1d513341fae7f9698dab97f627b5ac75951bf1e178c1251cb7e7c4e872467348d651299083d2907521fd2b22c099e7f5f22ba8caed30b77d73fcdc87eeb809a8097b1fcfe1a3dee0eec8015a7c091e60592911fb1c45f8f8877d6927be347123f5cff2d373730fe1630e092bacf25256b3392d13e32ed6aa84ad35ac8125465805e454858254a295869a4adef88f728d4bf5a6e5ffa6c1732e7ad372ffd828b997e577116d1a871b9d73fcb4c6d1dfc6575083dceaf97faf72b1d1fcad5bb97ead06d8e44c7c519ec658a8e90cab5fd931e2ae75cff2d21ff2ee4de0a24a6e9bbc3f22d67ebc1747bae3a6358b8b94c00c3c60e64dce8d5938c4df34635c,
0x14bbcb24510e54a4ec6388afb23250da7f084648d40f1141a3823511f48ed3102e0bebae53343c52e4095eb27d73fcb4e3d433fb5bc52378c17b7e4fe6a0a0c788e687911005f8f343c4441fc8f913a47687a6caf5fbc17d69b9b9c5d5e8b8bba234a9491435498f2c9e549d73fcb4dcdcd0d8aeb3d165392f28b0d475935094f152503351530b30b352fd73fcc6d5cdce92bdca70af650becaad37cfacb35a9b50598af83b6590a1465a267443bb2c4dd5c7dfc3fedf11d30cd2e04393193b1931915f749d73fcb4dcd27afa127f0b262bacf5944f14be97bdd7d96895596a95696b9f5ae36bd7c5ce0cd4e52d80cb4bf5a6e6e72f40c3ec7aa333f44552122952a14a4d25fa5e11c8bb7c4b4d03ad24f7c68e4ebf5a6719f7a0fd696c4608aee87f5cff21f92a3c12fecf28ed5319e23c60ad253e13fb8349d73fcb4dc87fbb8249ecfd01c99,
0x392fd90054f03fc27ad3737306c46bedfbb28556b4ce337cde5c92dc7ec7eea3284f5e51daa633c478c97015ddff65d9cb9f7ad317577ec06f5cff2d3eb95e4fc33d8f743c05e44ade54e42f94d0b43fb5145235bc5bf41d1a735017552ed2c5b8098377b66844c43a1de168de1a4a3c0037aeb4eb94814b8177cc2d1ae793944961f3cdd72972a021d24faf28ed4f61312c03cf5a6af45debeb4f5f64d1c945ceb4f8942497c9801dc9f5a6e6e6d78c7d6b3ccc4e4d4d0d7eb4c6d5cdceac979f7f259e60628a18ac72d047ee4c5e523ad373735e278d9439354603cb5bc8b3f94bdaf867b1ee8780bca97a935ac2fc89770ff277f605fd797efcdcdcc3f7a89864fe4f28968c683aabca41e5a953d7d699f06dd5f1c09d09d97dd5fa9dc9d57dd5faeb94394f94b97ac9f7e5a6e6e6b7c3c9ede1fdab6a441776e34a4f2896938bd763,
0x8dab9b7ac72c92aa2ca2fb2cb3fb2cd16058541d5c75cff2d31b573710495d67963a9a1680a24acc57b899b17b23f977196f0ca2089088443def5ce4b31cd40c44cd1eceb4d395165430a26b9fe5a6e6e61fadcaf7127b5aa3147037424538a913cd4fcaca24b0ffa6ec1f79e3057b701c5b879d1bd67b23d83403dceb2105962883f0820824a89614b5bcd252e3b3d133001f675cff373739e66de54af4c1302053db3ccd216e7c5eb14797d802aaca3537de9eb9fe5a6e679ac9bc6a94facab53daab54b2fb18619e1f2bd69b9b98b4445d371e19ec7ba1e02f2a5e6f217e86a880b70bb3b609ec72556b93f07534509d5e548f2d87a542eeb8eb4dcdce2eae5dcf2d4a909eb4dc836538c7fbf09f5f64c818e42f028ea12ba46de5f67d85566a69be7d62407e0b8ea657abe0d50968989d125f89dc75ced25125a203edd7297294a05204a132f26f2,
0x1aa4fc33a73ff545e5143fa1dc1551685ab6e62096a9b4a81dbe7c4dcd0ce85ab5ced24a3f94e7c5500dfdb9a619708c478d546b83a84b0d18f9f6fae742b1c3504a70bf0b534af9f6fae7f969b9b987e79dbc53f0f70dbb702787a36253fcccc4541d1ed0cb12cfa60143f0fc55ed2cd3d4e43d43810ed0e1ccb4527311427413b2980ab76e8bd57edcdcc65a7d300a1f87e2af69688669ea7238c7a9369e421da1c06fb9ffaf32a288bca544904a42aa2d0cb6e1a55f57eb48fe32df1b7eabc9f04946f88e6780196d698262c003c7bd73fcdcf3e2609382f8eb9fe5a6e69c9229e425f012574daa7f9ee9c7192412922821a0e60cb6c6d5cdcd651b79d696421b19256dde27d087886a8a1f8b0a5a96115e0df4ab3a4325ae7251fd5ba1456f5a7854f064864b6f9a98a88a1bd73b4b2b0444c12c3a10f61451c585820bb192d69b9c4259a2ea61c10fae7,
0x73fcb4dcdcc3f9a95e2fd78ca18b931b617930b793c54d75cff2d3730fe3609ab25e7da90bf42b09793c54d55a1bcb3f7c056a8caa582a2704a7485e8fe3e22e2e0d737ea3f085c8550bcd75a6e6e720520920101565031f769e912f28fe9a8a314e0bf83ea8a75c7406f06ae77ca6c2ff5cf6f93594704a7459659ab1091a8a6f03d889687e2c21e81eab3e9b2476f6a1b2554dcd12475cff373730fcbc14e8332ba15c99651659b7dfc62b355d4d7dedd08abac79325251bdaf68c4bdeb5e55c99bbca49afdaf6a0a84d8858a35fae7f969b9b987e09b285fd532f916bef685726b3dd91be7af715b8c93fb55e4f6b86a69c82a606760768e14aa8c59ec26ba37acedcf61faa7d1a587e05aa37104b5498e790c39a4e94bf7e6e4a421d2ca2364d50ed0e1ccb3a34527311427413b1390c823a2370e63a07491bdb916a8744de364d471a6d43b4381bf99
]

private def stream10_1 : List Nat := [
0x58e2b57eb9e36ae6e75792a9d60e3ae2ca3ad39a0b52c976f3e922ef03f04045707ec37d57ee0e762d5ae7f969b9b15f6e12bacf2ab31ea78b4537dfb655aa2b85ae9b6edf5a6afb1e185053c608a3e48ea18abf5a646af61eedeaf034d8d57eb9fe7b7f1826d7d4bad3333fd8387b58abebdbeb497eeb983948c3dd4f76fa5fb9a17fb6254305fb9a55fbf2d2a1078b7322ac8ea4cc8eb497e5615781a6c625ec58bfd73fcd2e15678c133b2b8198d1d7e62c5fec66966a93bd73fcb4c6d5cdcc4f7551fa5ea0aeb3d650b1cb24b41355b29dada2dc17e859ec2f02f22ee7be6f28fd6e96f28416fa6bae7f969b9c0548148048215d633dc63bb2fd65165966a46af034f3c554b00b08b106bc6986ac0f97fad31b25e7d890a8a9d1c11600d79611622474ab14eb5bdfc660ac2192c7237ad373732f02f22ee6f28fd6eaa70bfd,
0xaad37cd91cf9f11edf776ceb9fe495a579804ba7339e11e30ffbbf6e8e8f3377d8229389a2730bbd23ad3ad46975cff2d3730a0c7f8ff63992f5e965424fe1877caa761cf5a6d37986f2732b0a1ce949cd276fdc57039ec1149c1a73f9690e7ae769b9b9ba7770a1dbb1e4bfbb4de61bc9ccac28a50762263faa04ede928e1b2d9d53aebe849f91f59d6bb7d73fcdc87f225e05e4572ee256f21fe9c21607336c84cab8a505f89f6e9fd34518c8961e48ee5d263520fd0a44b5216a75a6e6e74a91184e969cd1391634ea608a4860e16a358ab96d51d15657edb8994c427ae7f99889a2a1875c04c26894c24bc89684f5a7a3312f235873207e9c2132dc44e2b12c5b543c27ad3737374eecab8a505f89f6f431470d8c39eb4ba72e94814794a16bddbeb9fe5a636ae61fd9dc8aec81231ddbfe55e4f6b58e9a8a9486a594316c1c6f27ac7a2,
0x5b30e8975cddc5b35cf724ad89e9c88c83ae4d13cf59f22465bef48835a4f2c0c4d503d3d73fcdc9e34f5027b739a8f1a428d0fd0cb6d2939a5275c6f58b56e02d2d8fb6321ad37373b15f6c5684955ac2a79bd39be796a1ecf8872a53c241641458fd3d73b4dcd5f32d38e4962bec539424aad4f9e69be48a695b8094f198802bcceb9fe5a6e6e71174dd978cc374ac4e85e9b774acb171073a75c3c92bcf59f2532551af5ef44cd2399d73fcb4dcf9631f1824af7a86cda9d73b4dcb6567aac979fd4d8afb2d05483d35092ab31f37d11694947f8026cebf83eb3a6d2eb9217917737956247fa95382aabbda5e66809de922353ad372e9eee9714812e9cfac065cb5e65f99d73dc928ff18cc3d7e8954d8809c4cd19a5d73fcdcdce22e930c1389dddc41d7096cf92e2f212f067d4eb9a52939b6efad373a959eb15f6e15a02ac,
0x4432455330cb6b9fe5d7261a623c6fedc1c54f69f57d75ced3738e51d0fc5d0914e62a8fa1c0fb3e7b03c23c6888ff3f986690be4900f5cd744b84c8878cf04cddbeb9da636ae6e6b65170b3d650756ca14a2c33d951cebe58c56396829a16d1c40ee5e58957cac457edddb3ad372320b3cdbc32d4b54d0eb53aa149ccaba982c57dbb755655a75ebe7732eb3bbaf6e6e71174a9d5941872292e101c3a269f16a2da9cf5a6aeaf16c81ae66a4065b6172a31220643696a0105b05b35a69f034539cceb9fe5a6e5fc9508aa9d3b8dcd96c9420f2f6ce8f12852d230fb6f7f3cf19bb85b35a6e6e71174986e21897a6dde06aafd73b4c6d5ceafd4b649ed6a8cb1ca91cc8b634e34a4ad8832103491c32d3c4f38e9a446c6b56ced0c4d16ec65b6848a7279a9ed8c321ad37301562bed424aacd2cdf34bbf373730fe22e930dd2bd34b2,
0x171619fc64895e51e61ec3f3d69b3ce41be0c930eb4fe6324d7c35fce44ff3feb9da4947ff8aa03d23fb5bc62b0db6e41d4ffae769b9b9d2497f36187e7f28e8b917985f6b0a5569be93c45d2c7c280e7e9aa32a47e7b444f60eb927d73fcb4dc93eaf5dcf8d8a95e4e5393cd6151163fdf3ecb71b7a7f9d9de4ffae7f9b95083baf1c95550da97da272286cc3ad3736be11e0912f22ee17dbc87f2ae8e274d9c427f9eb4dcdcdee967bafa6828e8b2ac4ccb834ae9a4eb9fe5a636ae6e61fa14e4a2c33d94959ea8e75f2c62b1d4d070c77abfcda91d7ad373194b759e7f2a68a4eb9da6e6e6bc4f1b28726a8c0796b79147f22892d249f577d51fc23c05e42ff6fcf88d5e14a23f5a68da94a880bb3b7d699c67c629c28687d2011eec94653147eb4dcf6ed7c23c1492f27d6b5865a234ad4a549da5c,
0x76a9896015959e15e7ffdbfa35035f4044743643ec3b544d159f48f08e99e27fd73b4dcdbe4c9f351650c0d424b2987fce68a079fd1a81afa0223d6b21f1831354252075a6e66591e72dd9bf3d73dce4db279bda3ae5115f31603c6d18e28b6d9d69b993d51a6a399a12b645485945965427b054c9aa79c8227face26f3ad5f56482a12847f07f42ab676e63e43d9718ffd69b9dc6ce2af45d23d73b4c6d5cdcd0a519eca8e59e97f2d63a9a1682acbc8a2a3f47eb4dcdcca39fc8642b3995167aca22d5a29a1f78a7314279b555b25f7c4f1748b42a17332fd69b9bde48b4bf2baa64d6548608546f74c0b5097edcbe57320632081e7c44fabdee625fb73235bbfe3f26bae7f9698dab95083cbe6ad947bad67b52fe5f9c8d6eff58e5a0f5ee25e04acc5cff663ea8807f86c761d70cb9b47864b844223275eb9ee7f9d9dc8aec8df3d72ac,
0x8eac18886bbc6fa1e274977ae7f969b9b9fed77e304d4231f698629cf9e05dedcdcde32370a53e9ac8c7bc06d1af890d8b101bac6fdb1e57dcf74461d73b4dcdcc95b2d7c28188ba6eca882868b756d6f0edcc23d95940d01e6b5817924de6be6a078240eb4f4618af53589a2617f42341cc6aa66025254ceb1875cff37373f1d9440661b8312c7b4c3094daafc73c1ee1ec1f250b0e91a11911822a3c22876e6e69bd6515f977b6c7b87b0c01e5a63a948711a0a52101b043061d69b9b9fae8175c7b4b3c3a437434adf3edc903b737378d9448c404b722156c3fdcf59f5cff2d37373937f61eede0136504fbb75eb4baa1426160c19030178c1c1c41bd26316c7fb7c7381ee1f21ec23223423045478440eb4dce1a70d6e436ed859981790508e7a076e6e60dc3e538d988ba6ec98f2dfbe81b3bae55b5a337cb01b3ae7f969794,
0x1e23d50ed33ddf8e64b03556a777e9814a50db30eb4dcc5d5e069f6847ae7b9b9dbdd727b6111c46eca880b6ee168d59577d5a48d1dd2f34b2c4bbf6e623b4674cb6f191811edcdcc46b72dc8c3c487a8ab0abb65ad321a816173dfa047b737311adcbc0c0aca06daefc520fdb323c2fd2dd7c6011edcd7c1fd5688ac92ca06690c83fdb980a3e84c453a9f4694b5f062d59358ba87c87006d8fb1875cff2d373738babd1740d026237646245b7f8302ab4d1c9439b3af3deb4dc83759cbb7f676afbe89262988d92c03cdbf114d68506cedccd4732f189ad650b2d54c9bb7e6a9ff648b39284013f23f02126ceb9e36ae6e76fffaca3ae2c841ebb88ba6ec98f2dc2c5a818d55347930e68d325892e13d9bd95b3038bbdb9aee1ba6278d1148c16016ed1977b72ca1db0bad16258f2eca3a460b758dfb89863ee639ebbdb98fc2edd9,
0x14b87fad3736f1175776e79e40c633be6b497dc3e787fb4bbaa2076e6ef75c9b2762c18a5ab16e1f3db3a2fd7f69cbf6e6e7440adbaf9f6e577eb4dca3eca35323ddfc96547ba7c697f275ced24a23e4b5f08f01790bed975c40bda059f450f4305ebc9d69b9b9d5fd77c288d0d2075cff2d373737f66cdbc78e2eafeb99eedd4e91174d3838f4631ad5262a2224b71e49379cf9b3ae7f969b9b9f08f76f00bd6d78c9f76ebd4f6a0ea9754288ba4d6a68b029bd5f8e783dc3d83e4a16ce8370fb65e51daa633cc78c15e49e6a85ccf275a6e6e71174b1f0b07d97613cf251d344f5dc981e8ea8a6e4eb9fe6e6e6eb8f6950057b287623c08cd2ec087b87b07c94690a1008841d69d6222d9db9b9b3159c47e44c47ae769b9b9dbfff2340cfa365af863a2ef7f6b784c476e03c463dd2f6ac9ac3e4380c25bbb291887e,
0x101e8eb4dceff0c59fb2897838f44e3ae769b9b9c9bce1f76f148c5643dbb712f62c118b88f3ca43879bf9caf903efd7eee4958398f16aa4a62582da8b49d34612412fabbd2eedc7deb4dcdbc45d5dd6edcf3c8177caf8d6a23cf4b64aaf7d03ae7f969b997825b2fed6f01fbb736e2eae43bcf5800b44479fc3508c08ce798dbd6935ac0bc926135035f3c10b46b493f6f0b7bd4872ec7008bfbf21f5a6e7cf63651d1b5e18921223cf80c1a28410fb73efe68a2f78ba4d73a3b36459de75423cd6fad37373adab785b8f60bbb75947460eaf52eaefcb388784aa1445d279b6e0f1379fd06ca02dbdb9828796a94f3d2ccb4db643edcf6f11e7aa170d422138197c4d2a7fbfd73fcdcdccd63c78150c25379509d2a88e795f84644604683dc3d83e48a8f09dbedcdcd36a5f2bf1cf07b87b07c942a1d690fede1db87b,
0x2460b671d692341cc6aa39a25254ceb153d73dce3bfa39c35035f5944047f11cd290f90e092192a64213d69b97f688f3daf3f7a88fbf542e1a8441d424b32af0798ab9f40f45f36e4f8b643edcf06612b72ca203dfedcdcfbf35a814c0f6fc175eafd2522730d070e9edf6e623cfb2850819e61202e9d6e77fdfeb4dbc3b745d5ce34e9e9d804eb57d10e2a1e71ce1335a7926a06be78238eb9fe6e71e23cf04d9470d421061090672049841cf5cf73739354221ebf222e9bb235a5442de0457087d69b98f60f95ad7a7ad373099ad58b10f650f258184bfa26d4060e213d73fcdcdce22e9f19ad2a2466552b884f6e537950b031135a21f5cff3724fcc48775404d9423e0bf5ff47ce712ce2cc86275f831135c4f6809c76e6e6620f2ca854a9d1db9f3f44e31138eb9fe6e4e209b28e7a552a07bf8119ce34f6adc,
0x79aa108fa9ba9752d13708fae7f969b9c779476a04d944c473cade7275abe92b15019217e2791e3033555c5197a99cb44f8683129040839eceb57d35f3500ab0c50bf08e8cc2fdae7f969b91564ac5431ecf0ac8b0012b3cb45614df5a856d6bb9eb61c39e4404418946379022a05e94b40d60c96dcdcc7b87b07c8fc32bd73fcdcdce9e2f9ac8136505b78c04e229f6e6e6c7d944fefe8f180cd121b61d5bd69b9b9f6f40c564c0d4f54288ba4f363ec2a11b0eff6a06be9a29d6afa26017e11c5592b1504661cf5a6e6e6712c08d8a7b032a1445d2c7c5361ff39a281eedf5cff37373b0aa1fc76506851174b1f0953fbfa40f4055110db0e71d73b4e3b5f0b6ce2eb8f6977dbde71a51be9b9de7a74bb026deb9da6e76f3c0ab6762a5ac616e6c8ac962aec9601d3582b7eb4dcdfdade1db897388f64fc1d5ebdb90f0c46b4a9bfa3c613,
0x59c0e7ad3737379c4ddbf255a9b288d8a5d810e762d3bcaea239eb4dcf3f53205e9e56d778839eb9ee6dfcdc5eecbe2714f11cc557f6a1475caea008aba2abae0064f21d2c296af79a80aba9bbce4930075a44715550a4f3b739b5dbc56c0f6edde77bf1721d055d69b9bce4e6d7c304d5b1629e9846c5a75ac93f51f89429483f815455d69b9b983653959cf28b3d95ceb0fc0cd2d84d62d42d152315916653de32c2af68aa92534739edc9f81f95941090cd6fcb4c6d5c86eb1caa8b3cbecb48564b50b5823eb9fe6fa1b81d6ac4b00bc6d446846b8fed31542a1c1353ca7fcf4749484d7e5f8549711cc7c94a2d5873d73fcdcceb15eca2d5bf54242121cf5ced37373c72511b6d67a1f06ca707375c7b45a683d68ad904754ab46b5da52181521631628f0160151a32b050d9aa445b7b6c832dad37340c56505195d7d4eb4d453c86854165047,
0x89c7e76fae7f969b9b9aa53ae2d334a3da49702567ad740bb146568ac09520b287c87b07b951900ade858ca835095eb4dcaaa2cf2fb2d22075a6e5fda1f70a608a2060eb4659e75c6945a6e10bd752237aaf343a2d22f14042f255c2c23bf2d3721bbfdfd983a881821c2a1f75cb9cbd57539e17b5bdc4ce6d483010bb1572bc7feb48e6238464f1359032f0ff82606ca71daa9fdb9593ff6e467b64e4d663b736dfef7c0a73e22a10ffda3f9c7b2c029c76ab0a83a38a075cff2d372f39e304bfcf89361021103ec59978d8b10889a74431893de71bfd0475a6e6e7cb826822cadd72b3a75abf2be9368130aebfa7e1df98878ba67340eb4dcb7d378d87fb2f05469cd7c23dfa7173ad5f4fb56499bf9e509031e8358ffd698267f83759c51d4253ad5f4581648958a83c64a10bf0d642326d4fc1bdffbf3730ddd71ed0733c0762a5c66c0b2b97e,
0x56e54a56c54850aa33b149767e15826591d7d6175fb9fe8ed3cff5cf733bdbf9b38878ba5b79d350e95ef3925857eb4dcbfb5947ae6e2ff1abc50a5f35836f88538a794f4d6aa68c67cc33e350a1fd7ae7f969b9b99f64fcc6cfbc609b284d66b8497e53f2f102911874a7a809c42877e5a6e6e61bfaefba624f9f6edd7ad6626b50f6bcd7c309ac2b4cb306708c311ad3c84bc2a6f16822481da95c440644f5edcc479ea1011df969b9b986eca926897cb3c4f6b06df120a8a7284b2ba7d536c6159bcb316896a16b96c066bd63403ec909ebdb9402400b28212b2e533d7ad31b57373e5fad67963aa816815a2392ac979f6a47526647feb9fe5a6e752097f26d8abdbbfc22959f73127cf8135af5acca1ed7b8612a1b5e55814b02e7c4542207867b802cc6deeff2f0399660cea150eb4d8f5bf26d34135f1280e7b7373902b38,
0x41315d70467d8c22a935a54dfd1a81af9e2314efca89d1f3e0f6e6e615d942a4fb9893f0c56bdeb11a7a99d508d7315f3c04a5953ad363c2fec5398abb537ce215eb4fae9180fb64c562ca39ac972ba5fc6708aa75a6098aca818a3a2db231529ca226fd3cf3f5ebb740a3debfeb9fe5a636ae6e7cb18ea68c3c6092bacf2c72c95502d0544d990a515685c05c68e4bd6ab25e7de79c12a48d7afbad775d794c0a108fdffae7f969b9b9824aeb3d650bfaa792db42945ff23b2a2b45507ad69968baf0ae2f37f1c1a2e005e2e93b2edc3a3495853de6a1c9d69b9b6f5d748b3c707ad373730aeca12f89ed60dbe214e62850953ed92a98b33635a857ae7f969b9608f195c2b79cd8cef82fc1c0a5eaba9cf808abc0af5cff2d372ad1235ab59925de32bab61df05617bee5eaba9cf808abc0af5cff2d37373390dcaf3b2,
0x6dcde714365a64e32ac77de331073ae7f9698dab9c79354825b67dcc56689f76e596bd564287b5ec57862eafd18890e117a019fce99cdbd73fcb4dccd63c6f24fe8d40d7cf1782544e8f9fa3ad27363c38abb53ca14e58550e716db6f5a6e5e715ba3d944479e574701c36dd3a3e11d11e284cbe3ee2933a99561cb405b7adb56db7b8750d97ad372db88f3ec49e4b29c342380e1b6b538e311e1cd19686d0480f3ad5f4324dbdb98f61f71f82aa0fae7f969b927947244496026ca143f7d1cf3879382ac63c1e03114a2a3eb4dce68a5f1e2e64a1d69b939a46b28fbede0b38ac8a38f3478bc395631f0188cb51ceb4d233b760ddf0dd221ac9739d73fcb4dcd855143de6b5e304d9424026715d44602d381beb9fe707e304d853df8aa6726679f07ae7f969b9a9d5ebe3a1e36315b5eb18b6b,
0x38bce51d300ef5a877d73b4dc945ea223cfe14b66669af0ceffb3beb4dcb5f0dbc4bc3f76ec193f0758ac5d5fa2b7a7088846218672de5beb4d38560bb0e3e345d9f3ca7ae9f5a5aede1dba5f3641f82e07a849f5a8b404417db9814b28888461d06780cc22875a6e542d7c36f01fbb777f6147604fbde5642d1cf08f0f032654fad2db5542b25d871f1a2ecf9e53d6dbd69b96bb7825eca1dba9e05222438461d06780cc212fad2b5a88b0a089ad5ba3c90ff4f4fad37350b5f0dbc12eedddfd851d813ef7b6e4599f6005b554d69e49fd21378aabad3737388f3f971668d650f40701c380c1279edf29d87a5f07b08d8733332328bed6b8f140554959180fd081155d73fcb4dcc1d78f158bab99fd188bd077fe74dceff5a6de12bde8bb70abad372f8cf8851ceb8bc55da0a72c2a8756ce4d0a22a1,
0x2a053706fad2237b4a2827cd3b521f8a006ef7986ef96f16e53e1beb4b5f0dbc1c43f8babbcf1a70a0744d69df0ff5cff37311e7eefc6920715e772c140d73fcb4dc9560f78af8caf6515f8bf2f03e876f84cbcf4fb4eb57d6f22a1eba5f06419012121c538f16c7021203fd9d03fec1edce502620b6e92188484b61c0f5ed8513e69c574f79c75a6e5839b7dfdb76bd78007ceb57d0ab0a81c5858ee8e9029b7b727fd650419012023981c75cff2d372d7c2096d95657e2f9dcd630981fa3a0bc7f53889b272507bedbdb988f3f76a8053c96da9a3af7eb22061878133beb9fe5a6e77f8babf8cb59e78d381f35a88f3f774e4a88d61060dbd697f66dd3d1c2b05d6f175728ea3ebca3b57ae62b7d695b9de8f175728ea3eb4bca3b514e62a59d46961543c1d23e51e9e79c38560ba8fad3638abb514e5852b731,
0x73b4dce3f06ca2d79221be07d0f57a44afa9d6156150c19068483fb681ef36b46503383ae7f969b96be1f1f062eaef3c6bc69d6bd2dd7efcae223bb08d7e89a72ac82aa4acf7f83ad2fe86b0f25dfedca27ce5545451144edcdcc7b2acbc2b5e5f5f8bf11bb22da2ced3eb82a8134113e0eb9fe5a6e6e6db0dc121ffafef98c776317572ce2b279e2c6f3b4e1e4d7a2f18e237646f6b22a2bd223cccd9e129bd7ae7f969b9b9e3e2a0959ea1ebc2bea7585005216c106a6b07f96a168a8d0b38ac9a723bdb91569da9e4b2820c2a808281ae769b9b9e3a445af2cf59413eae07d0e5595e13ad5f42ac2a1eb5a25a85ae5b09e43fe20d0910107fb6879cf5eb9da6e71e818b3abf2ca133eb2d0a5db5b0641a1220238f0a45687af6e7311eb7490c5385847af5a6e6e76154504fd9462a6bd63161bfde6f0a96715954a4c42793df13384,
0x5bc3f650703ec69b42b9a32dd8c5d91576a7ad233fdf6f1317c6148168148d2b2a7a471e679eb4d8c5c260b46b4dcdcfd6d7c23395662a3dcbef0ad788dd93fa1ac16c8e87313e8eb38f25219f5cff2d3731757f1bcf1a71af77f6bd2dd788f3f765701179a38aafde72b22f4929bdf19f5a5f19223d7ae769b9c7f5f05b7dfeca18385f488b7ab5eabd7d4eb37c0f156150c19068483f9ef36858202760477d73fcb4dcb5f0f8c5f8babc033cf1a703f5fefe23cfddd393a67195b4180ce958571efd7e5542fedcb0415657e2f9dd14d63b74753411317f5cff2d373e0b642d7c76154504fd8c59af3ae43d077df6f01507d8c570b71ec715529c1db91ee0707d69389a735bde5a043eb4f07efb78988a458c5d5de78b18d79d7e0eb9fe5a6e6e78f8a825bf43d7857d4eb0a80a00a420c20d0fe3fc7bc6c06f148d,
0x67816235ceb860ba544c2ddbe0f70f60f803a291226076e623cf79a11f7468956f6e6e72f9344f38e9af21cf7ef1ccb3b46898ef5a4d353af5b5f08a462a55807d0f9f967266019eaa7daaf07ff8dbe16c5235a6e62eaef3c69ddfc479fbb79a9a2f38a46b9fe5a6e66295fdea74097c61481688ef1529c82293834fb6153dc61e6b288b4c4fe69e9bc2a9b439eb9fe5a6e6e6291e3b0aa2827d6ad906bd6316ebea669c39bdea784395c15868d12adc45d26b562c9596e8074a89c89d4b190fae7f9b92aa04ab69eca111356f5e7137bd276c4a6f7d5bd21da715b4dabd2d1a5725353c87db979c542af267e56f5a6e6e71174ba51865ac69cfe86b4f68f7e66384ef90f49ce6c540cf02c475c305d2a2616c5707b07c0fd8fd06b087d73fcb4dcc26d6571e388eec235fa24aa92b2b23df1cf5a5fd0d69e4a13d69b9857ef,
0x1db2d02e04ca675a6e782db3bc107df631703458d058dbd73fc857ef2c6f19ed3af83db96de2bc198a57f7c1050e0e5392713d55f55c479857b62ac2808205b8493bea447043f6deb073046fedb17ceed882feb9da6e71eae2fd942495e03ca37ebea75ab885585430641a120fe7bd6094b4083beb9fe5a6e68fe3b283a9ddbcb02c1cc11bffad82d7c273174e869ddfb584479e23eeec23df4aca3e95657f9fc767269c0fd7dac0d625f29f11ce76e6e607bcf1661cb983a6bb0e75a6e6af183cf89a9c3ee03ec1d69b98efd669cd60fd7cd6223cf11ef092abdf2be8ef5a6e5be07c768a599cfabc8ef6e6e7dbafb6827e0fe5b4fab7cb5c7b87b07c0fba3bd6921c522c2a8a09fc54d7ac62e3b1ccd39b73cf8111e13c0eb4dcdcc73f39af1a72b6239883271ad3fa1863fbbf81ccd238ac9d2384365134aa,
0x984e974a33f6e5b6d7861e852aa278c930d9bedcc479fbbafa9d69a21bef3a5b36f5a6e6e6911789384c1b1168a742c6cde3f7c435e8bf858ee378ff7a56f82feb4dcbd314e31f1fc479fbb60bce3a61c7310efb075420d80dec1d8209383600aa675a68e995bb790bec1cc10c1dfdfd9b11af84e62e069f9847a3eb48bf81b0aa7c5555b18b25d8705fd3bb6e9c5f17f4d319c520efad373650757f6a717d55b18b25d8716fa235542b25d6e2fedcdcd33650f1809d5fd85f3bbea15aa56e0ba675a6e6e7631757a2e28e88ba5ad2ba1a814ab2e89df5a6e532fec2fb6f15a1c0fbd64f6f11129c63dfd27f4ceb4dcdcec62eaf45c51cdc88f9116b4acd79d7a1a155b7ad36154518ac594735a567117f45fe0a64374ceb4f05b61f93eaef30f2943c9c267b7312ba4cef04ab24e03f,
0x7cb4dcd1d76fe3049ac0bf11ddb5e7d2c0e312ca463ce5b2ac2facfc5fd69b7a53c488f5d7d4eb12e3ca3d1950700b70902feb4dcdcf0ea78911ebb5ef79b25d5ea3a3ca3d00f9009f433c702142bc1870fae769b9b99dedfb5f0e7eb605f42cf632c45e6eaf8bf33775034e8a26640f79e0bdbe2d1872ac970d1ba597120bdfc3edc83f5f4c035888eedd398ccdf5a6e667e0e1ac7bcdd9003e17da14744c427d0cc5ae2fedcc4776719231ee67eb9fe5a6e6e6512511d1fc7651564bcfbf91d6cf9b105fb0ac6a35eafa9d6ae215033c5f88f0de15d8f377a630f9fbb089a81c53bf7a56ed47d73b4e6727c7e6e2b85b7fc38adde6fad2db790d8ceb1ff23f2da9c5bb12966fb7292469ca78f799e5a1340ebc4db65c0618df6852a8cfd73fcb4dcdcc5431ccfcdc13650b515c75cb77a4790f383f846521060c36bc204a0464e,
0xb9a9d5ce5f115eca24b227017443b8413cc5d1f4959491ac84fa51f86b627b4c62acc18afd159bda2279d698da594ace75c5905dd8cf747d69b992a608864bd57522333bad4504845af425761acaf8f3ae769b9b9d1eca2f8a720eb13c3a9d5592f3eec14fb0abda35e3507be80a2bafb9d777d0a8933cc37fc7a6c4e84b7376257094d1cc79a7eb9ee726a81dbe271a0c3b76afcdd96d2d113ae769b9b9a447df4f17d0b204c19c2b11686e42c68fd13c2dbb16e9fad2ebbee7ff6f63379af37258bd314e1871feece3a928c8bfae769a7a14cf30dff1e9a6ebe2c7074fd73b4dc9de32079d3717ed9e8224b1ac5e9aa40a70c3a7c7f1116c6b469ca7eb9fe6e72ad0f795e38f9bdd26a0a00efa275cff2d372dbeb7bf8270e2fa17376be1cfd6c17d5a72fabe2ac44c5cb853a6ecd38d601fc3eb4d4724466fae7,
0x55f32932ceb4914378981ccfbfad373775830df99ee359e2c65a28505a6889e33ad7bfb1b4b1cb24b857acb8da1d699ec6bcfad345d9610201568d556c60eb9fe5a6e77dca74575caedd592e6ba8e6bd6bd2cd41775c0b84b8d87d73fcdccca78c1257b2820494241c216b2450077d77ad373830df99d400b1ae388c2851f5ce51c725119e68e835735ea59de1e03ce55f5cff373774df2b9de48d4ec13889ae1e75a6e5c29822192334b5d488aec3ad1ae3ce37ed79ae760afaaf4e557d69ab25e7d222f11b131898333d896358eb9fe5a6e5fc8f257289288eef75c8ba3f0c7fe7c4dcd277304779db8bd00bdc48d76e8fae769b9c7a3af15944050da2de60a720fbbaa226f9de446ad8dec7af37bebc85d917ad372d7c34781488d9db32fa3eb9ee7cbe48cb29d1594d9144af97dbe8fae7f9698dab9,
0x9811fd8eb9dff4f6bb0ab12892bda35eb9da6e6e77c5650b811380e85b79b816a6a0f7eab234a746bd268f3956eaceba15772540e67d8b58eb4dcdce2eca0eadbd57be25c089e86c5af873f5b18753aa3b0747568f3867eed33765af5cff2d3ab235e304ab676d5a1d98f2314c186eeb1007f47ad37374ed62ec8b6c1d6965456856cd579c2bd3030fae76942b2c3dd306d3568abcd1f5ef84980f3947d73b4c6d7bea7587ab25a156528f62b206bc67baf6bd2cc32b8c4d8eb4fbe89ace17fd6a789116bcca8f185bb1ebba6fb485ac1627bfad31b4c101db28be67aca2c87ef555b15a23ca3d29ff3b1e2feb2e9baee57c588ecfeff7ad2ca8ad0ad9ab5c80117f5ced285cdd9515a15b356b900289d73b4c6d5592d2203b65608f7d0ab2867ac83fe39a187ef89b602b8f7f5a6e6e7ef9a803f24d17ae49ce,
0x69ae49702763ad37373ed93d51a6a1e3967952168952969ac689fae7f9698dab9b9f25ac125759e13dd547e968bd41b71b22c72c92d04207bac62e02b4686c786c2b5b27ef694e8d78d42ae809ef75cad9af5a6e7c2dd9db8bab25e7e9d1c123daf294001358835058477e97580b102aae1d73fcdcc7a47929d32c32a78cafe7aa4a7db75963e659a07cafa2f5cff3c2e9f8c12a74960629bff9ebd8ab0d7066297c3ad3564bcfb723821af3ae5ad41dc3ae769b98c75285658ab25e7dc41e79c10d7afb9d7b5d79a10
]

private def stream10 : List Nat :=
  (List.flatten [stream10_0, stream10_1]).map (decodeChunk 11 256)

private def exportData10 : List Nat := [
0xdc02122440920c63d,
0x25a2a0300a03d9,
0x102873c484211041e,
0x8930d0104211124504822370,
0x174220c0a03b0,
0x1c027873e0843407022d,
0xa51208040421a,
0x4cc08041214c4d44a8e12518c1cb,
0x136c120603342222b,
0x12341c120950278,
0x260c192182a690951c2520c230,
0x136c0991850a9a898951c2520c0b9,
0x89261890e38614241500a2,
0xc103011a1500d8,
0x902120185820cb,
0x4dc14c4211b01d9,
0x22546124328501200ad,
0x38b1850043,
0x1cdd05809b,
0x5a2458c10514514b1408083,
0xb448b0860450a150074,
0x1208681c980ef,
0x361c90a100dc,
0x2852835095058047,
0xb4511320882458208e,
0x2d123e095124a8508804c,
0xd0016,
0x9001b,
0x5a221b044501088045,
0x120c3414222808268048,
0x24110485050780ab,
0x1c1c2780b6,
0x7701a2850283294488a823334220a1,
0x11050c6a048820500c6,
0x1b0514524248059,
0x2c34242105041020c9,
0xa25033100cd,
0x20970641020ce,
0x1a2822e14420820418cb42202c,
0x3450473106e268046,
0x242056124b43852122080,
0x31c02049d003d,
0x2602264246a093,
0x252294d8528924aa12122042,
0x30c0e049d00b4,
0x24111302a208250a0403f,
0x1a8270057,
0x141144682888b46114280bf,
0xd14083240890a110096,
0x27019000e,
0x1102f0013,
0x3451360a28a6848033,
0x1701e0e10844a2c330c041,
0x17032c1c210ba1ac06f,
0x5060080a050027,
0x2681900c58202a,
0xb86709411100b8,
0xd810402070f01020bb,
0x2b03338e11088810980af,
0xf8342081c0700c5,
0x2240701e00ca,
0xe40050063,
0x5d04e81f005f,
0x26829039c2014,
0x18d061c2211111003c,
0x2a142408d070c0a0,
0xf05c0c480a8,
0xb21a9491e28a11009c,
0x18f0741c5096413009f,
0xf824242807008b,
0x14a8225121a1c049,
0x2412c223408c280b3,
0x12a1890c26443044e04683144232a0b7,
0x410671821c0bd,
0x90a0866823141210011,
0x89689128387078022,
0xb0a5411289088023,
0x12a838604020a1000a,
0xd92fc0d0200d,
0x286828182a5284460c53422015,
0x704901420a00831512445110222003,
0x10480a190001,
0x49068086114222489c30d06000,
0x174240830490a10002
]
private def exports10 : List (Nat × (Nat × Nat)) :=
  exportData10.map fun word =>
    (word &&& 2047,
      decodeExport 23 (word >>> 11) 0 (0, 0))

private def stream11_0 : List Nat := [
0x1e2d79831ea2077ea66c4a9496fe98c9383265474865099ed9edf0c41fad2533d7ce5fe3ecf68a892df2d5ef8afa2999227ea419c113d261f6ce4a0e7b8c35e533d4294de8e08144f6b4c887f5f397f8fb3da31997ad62bf4c4ca67904588d46f78a393832892df2bb707a24187a8d408e08144f6b3ae3aede3cb59028703df44d3f476289cd9f913902b5f3e3f6a813066c22ee20ce09d735f0b8216b4aa8e5b67b991d7456e14e1075daf9cbfc7a755c68740aac32495898b826c1812bd1c8d70859e40c1b4bb94500f2eede3d3a9a2db75035a60e60a33624cd7ce5fe3ecf68c642b33e0d95d80f614396b15ba835d48e27cb4740363824c6624ac6503b266e2b024083d39998123a2d03902db060cad85c01f9206be72fa573ded7ce8c81cf30d4c49979bc81266f1e4f6b57a6c0360798520798de3d4494611d1e692bad738bcc5e6420ce8e992ebb1c04ae,
0xdb350189267718b3d04501623aa3ca1f8608e02bd1b030c12a3374fe49d71d7ce5fe3ecf689cb4bd6b15c4fd28d4535066ce37bc49f294589af848318a91190e99b06c19b89fd7ce5fe3f873ec38a38f7a111ce1cc1cd1066f1ed64e008a5fb9cc58b78fb3d1f9881a60d9a2b1b6b893e99b592293163991d51e50fc1a9304e60d50700d595e9339910d819bbbf162ccd648da8db09fde3daf85c1133d955a686db78fb3c9f8be7b69a3664e648e25a62c36ccccda89fd7ce5fe3d3a9af1b6817dfdef61c5102483124a26de2d89893b84d8002c586b8bb1c0b8ef1e9d567b311d743f15ed5024184adcf7184cc898d817935c2eeb8d0e60c36ceccf13365a062033a87f5f397f8f4eab3da2d9cc9a4feb71a1cc5886898895aaf3e07e04af36055645035c74e37d092b6be72ff1f67b4633c14cf96d04d9c66d4933afd4cf2e24ac419af9cbfc7d9ed18ca668d4b5,
0x2223741c70d06be72ff1f67b262892d5ef33a3ac33642c68a3d64f8afd8489123f1a8d4ba68919846437c8c8c06636cf2326a078de6331bc7d9e8d571a48cc0d013dad5e90b1141e00d80cd8ce8cf1112cce39ba2e3af9cbfc7c64681ef37913705828cd9888ff8ce8cf1001170307a1d1a80eb1291a71a32071a50d06be72ff1e36c340f7a7c19b31123819d19e20022e050e8d40758d38d18d2af37467901a0de3ecf68a66db87d441319471e2db81e624e2117fb1a01a0d97f8fb3da31905f03496dc3ecd03e43f0c45873e830de281c99ebe72fdee0f7bc9206db5f397f8fb3d4499316af79d619d19b2163451eb1ea27c57f1f9131222f2c247151c4121b61982bec38cc6dae7174ce3a7c09d06bf6ea94600091b6d7ce5fe3ecf68c64a6a0cb537bc5afb894a2c4d7c2b3ca8453fe1d12b583bc5788c88d07e48b07c06ba745c778fb3d1f9419039d18d9a2b,
0x97f8f146144f77bca305135f397f8fb3da2dc4630590c8452f79b360da8b9255c496641cc782660609b50de0e07e64b9085aeccc6dc6e46e8c91199ea50117198db3c0dc80661d1903ae24c0630f2171d7cf8f27b598b15632160da897a9e086635f397f8fe1778c3d937992f2a5a9ae3bc793dad9c1b610e09fde3ecf6892043e4fdc796d9d49198ab25e7d331a01b640e4555e9850c88d80cd8c91480ce8cf21fd7ce5fe3ecf68bbf193bb262d62b33a6ec3366ca6141e83ee69260ac57897e2bb255230267bc7b4468103a73746d0a1f68e376be83d199afaffe236daf9f1f679c73c6467dccc99b1ff28719d70511068378fb3da270862c33034099b5f0db5ee0f78b5e6f2104c050e6a66b6198d7ce5fe3ecf4cd6af19196633259d5fa8734a70533d40e4c020c3fe4cdbb933d4f84f6710afc6a083368ec34f2499ef1e4f6b57a42c2ac45036033633a,
0xc2c2c5af9d9fc13d4b38ac9f7327023b8b8ebe72ff1ed7c2d54c60c08b52d649e21677442020cf39da0ba09a0f805f9a5546f5cd723827f5f3e3ecf68b2857067b1cb6ba50e6a48ae2606c70dc08e9eb6625da5fcac22c9f6aa48e2163faebda9bd7bc7b6c3210f7125824fef1f67b46e3eb27b5b0413edb0d1c558590d81398e6525e09980ac1bffcdd78f321c5a8c216695c0950c89b3d7aa68a70dfb7fbc7d9feba4f6f3b6a26aac3ec5903d7b79a982975ae43169b6fdbef1fdbfaf85aa98f94b8862d36dfd7bc78cc14b4722976fbc7fad9aa7686430564a606308b4db9307e656117576dee5c5187b0f6b12a90a843dfae2ac2fc469ebd53e54417e146d7ce5fe3ecf6889f9797ad5ef56ef714630e5723daedd50b97d3cc5a8a40a3955e5f5f397f8f68c64661de1cf92396a4c979d5c6aa9f59570e00a22b70b510e31a7e4edcbfaf5f3,
0x1be76b5e5bb5006e47e07c8e33b8fdbae17426b30b23435fc16964a0b9de3ecf7889f159fcb71499a19ce81742c672e5ecbfc7d9ed18cf2db3a92db3bfa4ded242c462cde85fd45009e01e32aebd03d001b96def1f564b9cd008f1b47a15642f8b1f8a074f68795f9702084fecdc5b42c5af9cbfc798c326a33bddcc5aac968e83cd39f04fd0ff8f1b46a44f04c49e9de3ecf6be1cfb552cc5662c5fc06f3d4bebfab64eedc8a547ac828c4477d7ce5f689bcb29a498796a59c4c1879fcb68efaf9cbfc7d9ed178c8d995aa87705b6d048a463066cd1d5133a6902fc2fa6846debe7c7d9ed1e09df376db5e7daa8b3154959a2b316aff87e9808d435f16961db7af9cbfc7d9ed197ad62bf4c4d4290f4a046a46e37bc458ae2d548408b56b9c64d0a5943bba1065d0ed07c02fcd2aa05c75f397f8f1627006b273219a3ca5a9740050787e0e3442,
0x154a91b7b67d3db6e91da8af770bddf725559beeef1173af9cbf67b469e9c0b58ad6fbb7f90336fad98d12e4d5b27d83a99bed9ed118a06c5b1856deb469e5fd46029c4ea0b7202b9d7ce5fe3d3aacf68bab2d592f79b3456eb0f2cef92653cd68d79838da1c58cd9841828891d81a20d60ded143e89dca015f9b0526e79e75738a7ebca18b17f73af9f1f67b473787fd7716da352372c853daf85aa965082e4898a7c12d67646b87204bc78d3f5f397f8fb3cdf72b57889f1567e9ff12b585b83c4c4c32406d9afe3f73a2b838b3c5cebe72fd9f19b9e5ad6928b56b9c64c44d143bba2091065d07c0ed173af9cbfc791422b2d59f8b7078916312d967cafcae3afe5ebe7c7d9ed1e0ad659cfe4fe2ad7dcebe72ff1f67b990cd2d50790d27772ed458044c53e0b031ea16b19b53cce8e36842e8fd9f4005e34fd7ce5fe3da319,
0xe339faf9f1ed1a7857068f6bd3c23fbb4b47fdc8ef55d878732e85f971dab41812152621af73ad16883ea40835f97b67b469fbbc56b7ddbc466faf9cbfc7d9ed1a7c6c1f47b5ed90c9ddbfd3f8e3a46720e6173cbab25e7c640f790f07c0eee84b1c438b789999b92e18d0362d8b689203f451154fb11f9931030cb7dced9ed1a7ae14ef778ad6fbbde5e226277de3ecfa7ba7971f750ddb551dcbf8090125f3a072f5f397ecf68d3dcf9ef8ad6fbb66a3642b236271e3bed9f4f6dba63eea09e9bb73ae5eeef11cbd97f8fb3da3aaba4cd94b96f1330b88b90ce0970c6ad76ccd52408106f0fb3533ec5d01b16c2a261447e5eb469f512e27505ba3b36f78fb3e9e09ba476a3eea09d9bb4caf90f05cd592f3e804320dbddde22e75f397f8fb3da34f7499b19c47d389d416bbb2063c06df5b6cccdcc689706281b16c490d4cfb,
0xc6d0b92e72dc79b2dd4379db68ee5ebe72ff1f67b469f7333b443a83262b7f90f39a39b03edd43bddbfdce7fbd7ce5fe3ecfa7cce6ed2364c566f0ff1de21e07e13af9cbfc7d9ed1a7dca3ddbbdf64bde6cd159c36ed6404f494ba3768890f1bc1be3061a81bf1c12e122d2691a61a336d531a413362f49b27bfbc7b469f724bcf88e736debe72ff1e9d567b469f7584ba462b564bde6cd159c31ad1af3b71b43fd2e8e2088aa56f857cfb9f7d375ac21e5aa348346b9d7ce5fe3ecfa7a13325ef8af77efbfeac979f1de4025fc2f26d9bb1be1bf1c12e10e70e850fefef1f67b469e8f6bd04641328ef15eef96e84b1cff1548714995a8fb6950908f8d76debe72fd9ed1a7a3daf1d864bdf15eec133627f98b1611b217f5180fa5cc0809d01d09b7fbf7c64bdfde3ecf68d3d1e6ed1191c57bb3787443161acabbc346ecece99e9d4b4,
0xde3ecf68d3ff667c70de734238a3445e45185b0efd5340e26aa4ebe72ff1f67d3ff7571761ad62bddf9c6a0cc10330e664ce8668d6af03ecb0175baeb469eca0a20ea0b779a3bef1f67b469ffb33e7503865b9a11c51a22f228c2d877ee404d575db9d56da75866ee5ebe72ff1f67b469f73fb99ec4e9385d61926cd15adcca0da9feb106d90937077d29195270dc8dd8b112a96128e3dc7046f470109de3ecf68d3ee7f6748834decea0eb115adf76651efac444dd511a90da13b67b469f73efba83ac456b7ddb933ffdfde3ecf68d3ee51eeb115eede39a79bc0ec3dfd7ce5fe3d3aacf68d3ee4d68d78c99dbaf55ab25ef8ace1846b7dd9d219f3fdc592e888aa56f857cffd8553759021e91fef5f3e3ecf68d3ee51ed7a78457efbff070946a46e73075a73a1dacdff627e5bb13b93af2bfdebe72ff1ed1a7dcb4447dd416bbb,
0xa7d7f175711adc640efbc7d9ed1a7dcfedadaa923a2b11adf77e75fdb41ac1278730ac2bf3e8baef1f67b469f73fb7508ad6fbbf3b682477cfb3167f0560ba9cbde3ecf68d3ee5db1b2ea0eb115adf76560cdc42c434ff8babd5e40c638785d7a847b35fddeab42a05d57b23ac4b660f67882acd286709d7cf8fb3da34fb9fdccf097507588ad6fbbbabfd069bdbdf39689a352ea1db22435a24d15812126155c679ec7216cb97efef1f67b469ffbf7dd41d60ef15adf76d79f72078e18e06933dba332e10d1c72a7df8ae45ee9549357de8f836157b98d47bfaf9f1f67d3ff6f1e1458ace51fedd8724ae815baafb37b55f3f5b81d649a74ea8f28b15e31d7ce5fb3da34fb97587be2b11adf76ff6ec3b60a9231dcd34966b421aa4ecbfc7d9ed1a7dcbbecb15adf769b0ff49c89f2ceecd549ba8f626a35e7f12ce90bddf75,
0x167b469ffb54b5ba8457bb31ac49de6b6d98e9b540ae2a72726e65414074ef1f67b469f73fb4dc5988ad6fbb65e7f8d40cb3b13050e17931a4866a8484f5fa5efc573dd5368cf4c8d89a92b56d52538505238c76cfa7bc44ea3b4dd422b3be7fb6e8749d7ce5fe3ecf68d3ee7f69b9564bcfba83262b5beed0f1009a39fe434de5cb6565969ce6f47a14b007dc894e94c9ab9b31792f02f63144e4c08d54238c3b87cd75d7ce5fe3ecfa7dcbc547234e67506565965ac56ff89a1fcb295e28820520f99b71bee5ed9e07cf6f113b8a5a6d98bce04e8b97bc7d9ed1a7dcba83ac456b7dda352373fceda1227baf2c730ee3505607966249e84ecbfc7d9f4fb9fdeeed978a8dd422bf395810d3fe2eae77730496190f642bbbd56a7b03ed32ea30c7fb0343adb2dc5d778f68d3ee5d41d616e8d909baf2c730ee0141e4ca5e084ef1ed1,
0xb7dd8c5d2f04398bf9f361e31db3da34fb9dddd41d622b5beec8599b9ffd79e12183a75f397ecf68d3f3f17d9315adcb19fe2fef1f67b469f728047655180ba83ac456b7ddf0afd23d5e6ff43c66e7d4f090c063af9cbf67d3ee5e227a4c8d3716ac98adff318c4a505e7a24c68b4153d1afdd2c9d01aff6cf68d3ff715adf77e785c6a2bfe7ef1f67b469f73fbc3a24f315adccb31a2d05c27fb9dc398b99596590ab48e9de3da34ffd82f8183d469b83121a2b0e5cf607c9c5715326e58c9c81c63af9cbfc7d9ed1a7dcfececaa30178a6e3a82d5a79ac63e98babadc0ae7baa6358bf47e0508e965e2821e4b3a4c13773e7b18eb2b2cb3542f32f3e9d7ce5fe3ecf68d3ee7f6d94dc65c2121b27505ab262b5beefbf15cf754da3293233bc7f9361424c6ec4c1b3c9a4a2f263451c90c90823ab7e998873f78f,
0x1e9b4f3467b94a1421f10fe5411fef1f67d3ff715eefce56127abc9c8ae16d1943c2650c531170494f11e1df1fed9ed1a7dcfec176626cba8456b7ddd24f01fee8c4c00fa8438677e2b8a993519fb67b469f73894dc7508ad6fbb6626cfe6317f8d447f5145a7d752eb33dd73c275eb469eab45d423a7d0c0cfd7ce5fb3da34f4cbac7099315adccf7f9633af78fb3da34fb9fda6e0e63a8456b7dde1d131f9e5ffc28ee0d62e139d169959918ea784e92ea8ff5f397ecf68d3ed766a1c264c56b75e792ff4a65362c6554ebb67b469f15adf76ff21c2066ddd3b67b469f7299b9bac456b700bfe3fffc7fbc7b3145d5cff063bc7d9ed1a7dcfec629b8ea115adf7656086c350ff3b2f4ea3016e66bb9bb1626f307df55082ea1be5e4f0b536ae66eefc5715368c278294c739296c4ef1f67b469f175717dd41d622b,
0x115adf7763c26d4ff4348fc968d4d1c8388bcb18cacb2c6790d047964b8052a97658c492ea4caef598bf333ddf33737436e57c33f6cf68d3ee7f6ea0eb115adf7686c350ff662fce3f13d25d705d220db95f31276c83ce593b77e6563745966ae5a425db18c6b638ff78fb3da34fb9fdc8d371d422b5766527fb2c32b1ba2cb0298d2d236f89d7ce5fe3ecf68d3ee7f6ea0eb0b564c56b7dd8052a9febb2c649231c4cbae0bbbb1760f71e41f77273c5e5ab99491b9061dfa3fde3ecf68d3ee7f7097507588ad6fbbbad7e8d8ff75b9020719f1fe27e70f48e77e2b021a3e69ce2c5f9edc529fc0a2d1a6f08d8c9f4ebdb3da34f8ad6eff31c434d06cca7f78fb3da34fb93b2a8ba83ac456b7ddb4f5e6ff6bcfb2d604f086c103313af9cbfc7d9ed1a7dcfef773ed3708599b9d419315adf7633b531df3fc1f43bedb31c53bf15c54e3f26e3b2,
0x107ed446ef467ebe72ff1f67b469f7362ea0eb0c97be2b5ba3f25e10b3fcee902b3ccb531c08ff46f698e7438a23ad9596583f9b28a75ef1f67b47f7df8ae49da713f2860b8b8b414d14f48baf65fe3ecf68d3ee576ea0eb115adf76efb2e2ae24ff91b6e19eeb6626cfe71fb5524725f1303a577bc7d9ed1a7dcfed1ed7c45908c622bdd95942f3b05db59991dfa3f1cc8ff5f3e3ecf68d3ee6676be236295515eed9006a19913f1bf64816a3cc94a314f0b71fed9f4f75c462bdd90d3af78fab25e7ccf33f5f397f8fb3da34fb947b5f1175ad62bddbfcac22eae2f99ed6d54abc42dadb6ed4c4cc7f52bdb98e13036f72e28c3d8850a84a90305ebb091d3af78fb3da34fb94f21ea7508ad6fbb42e3ca85c7b98267ef1f67d3ee7f763c2ea115eefce012b0d192d2c1d7af9cbfc7d9ed1a7dcfedd6ea0eb0c9366,
0x15bfcc5953172176718714eb37691a84066c4e912aa8e6d4bac6506e0e98bfcb10af941ac151f65fe3ecf68d3ee7f7171588d6fbbf3b7c2b7305d81a832a5f43283a475ebe72ff1f67b469f73fb8baf97f5147b5ef7c57bbf3b7c2b2ac20da7aae899c93766ac91b646a2f300a675239d873b472024e5a225f19452ef5f397f8fb3da34fb9fdad592f7c56235beedfedd815c1fbebb89cbd1b91ab153b698e2d989b3f9aea1064113b77e6566ae5966461fdb326c9f0a290b17bc7d9ed1a7dcba83ac456b7dd9583fec62eae2f9dfd9190764659adaa9d62733d5f9969d8b6ab0cbce67316ae49a5b88bde3ecf68d3ff667bc62eaeea11f8c8205dc0c6b02b6c2882b92769c2884fc1ccfde3ecf68d3ee7f6f151c5d5c5f75075819077a30f02b15e95b8f7efc5724eb74d389c8712880b0dd79b2d67137a9cfb2928ff5a34fb9,
0x2df77e76f8568f1a1d1bfd03892820e9c0be04d801321a45a35c1f625dc4177af9cbfc7d9ed1a7dcfee2f835f0aa6eb58ace1847bbf3b7c2b44a7f9164be8eeb31654c3b05c85da241c62eec9471439c4f9aa060ee51f5f397f8fb3da34fb9fdc5a3dafab25a0b3262bddf9dbe15c8dff39e8746b8ceb2f233d1212db0e559d175ed9f4ffdeb74bc57bbf390d19faf9cbfc7d9ed1a7dcfee2c2f0ee8e8f6bdef8af77e76f857564b4167faca48efb9ce97a1d1ae33ad730be12e169897089252072e02e822a51f65fe3ecf68d3ee7f716bf88f6be2bddf9dbe15b473fd2e09409610719b9731208ae93748a5ca5aec3ecbf16804df0af0eb90eb4e45a61ce75ecbf67b469f73fb8b11f9dbe8b8bad17caab9ca35a9c3ecbfc7b469f16235bb7c2b5a848265e8375ecbfc7d9ed1a7dcfee2d1e6cd159c36efcedf,
0x2125c720c3ecbf67b469ffb8ba3c56235beefcedf0ae26e60560cc4ba8ea8834d975ebe72ff1f67b469f7317564bcfad5931588d6fbb6f856ff46a89aeda39d73191602783c3ad36ee40c4a067aef65fe3ecf68d3ee7f717478ac46b7ddf9dbe15bfd072c52086280c4921a3ca25c3ae3c3ebe72ff1f67b469f73174747b5f2388b6d9315eec2b4b2d1e85fe499a97919eeb31841c2ac04ec7a38775ebe72fd9ed1a7fee2e8eebddd6ac98ac47bbf3b7c2b04d4a1fe458ab83ec81cc10e21d174675ebe72ff1f67b469f73fb8ba3e0e2b11adf77e76f856960ff07dc881374e75b922e920e1f358a452aa4d765fb3da34fb9fdc5eef15adf77e76f856f10e9cebd7ce5fb3da34fb9fdc5d1e2b11adf77e76fa0d3fdc81772372650ac1aef5f397f8f4eab3da34fb9fdc5d1f3edb5ac5623,
0x3f717478ac46b7ddf9dbe15bfdc99bc175017919592d40052cb0faf9cbf67b469f73167964c56b7ddb7c2b04dff87d196218c6eef119f844d321c3cecbf67d3ff7179fc57bbf3b7c6a0ac132c105cba9d39fecbfc7c5e7f62df0acb7b3fd7ce5fe3ecf68d3ee7f717c2d54c98ac46b7ddf9dbee90ff5fa43c2f43dc21a33f9e896dcbab47af9cbfc7d9ed1a7dcfee2e8e4fabaed2d5931588d6fbbf3b7c2b1a87f9584c6d975491e1c02bc4964bd587d97f8f68d3e2e8fc2ef17373e11addbe1596f2fed7cb7987d97f8fb3da34fb9fdc5d1f0f1588d6fbbf3b7c2b9abfda3b46b89629044986d101dc8f279d97ecf68d3e2f778ad6fbb6f856ff2505a633c81b47b2ff1ed1a7c5b5f088d6edf0ac7697ea6baf9cbfc7d9ed1a7fee2c9f575ac56235beefcedf0acac1fe350d977263ccf,
0x3cf877fba445f31aaf2ed53c3af9cbf67d3e2e8e798af76df0adfe8098342654ce7a2532e20381f7e1f65fe3ecf68d3e2cf2d7e7c6b22bddb7c2bfbcb7ae777c2ebbd97f8fb3da34fb9fdc5d1cf301a897f1588d6fbbf3b7c2b20dff13abb5f0badd217687b5f48d421301b71d281f8dcea15319e918aafb2fc582615cd432ebdb3da34fb9fdd1cf2a60acd1588fcfa991bfd16977af9cbfc7d9ed1a7dcfee2e8e630b564c56235beefcedf0ac137fb5615634f2cb13eaed91a85daff35f10c1284f7ad96a3b960c8b0f321db109b2afb2fc5d1cf2df0ad4a1491775debe72ff1f67b469f73fb8ba3aee2b11adf77e76f856eb7f98b60cf2834e39876be6be19ae7ee9009ba521f233cecbfc7d9f4ffdc5cd62bddf9dbf577621a89aecbed1a7c588d6edf0adcc1ceb3fd97f8fb3da34fb9,
0x6be72ff1f67b469f73fb8ba39e49eb564c56235beefcedf0aeac979f46a7fa011fb44d06b06e40459236da073a6259685d3a3736057a27ebe72ff1f67b469f73fb8ba39e6aeb564c56235beefcedf0adfe8344f97c4d0f22c73004f06764e58e34d6ec44fd7ce5fe3ecf68d3ee7f717473cbac46b7f3b7c2b720e1b127abd1f31fb1b060dd489faf9cbfc7d9ed1a7dcfee2e8e7960a65ef36611f9dbe15cd413404c3e0ec4e90da93b8f31cb8ad8ca0dc177c9376dfd620dc9774da582b1de3ecf68d3ee7f6819ec46b7f3b4f10c02f35d7ce5fb3e9f1679a8cab17b262bddb7d47976ffc19613076cfa7dc9e4c622b8be557faeca533b2ff1f67b469ffb8be7c56b7ddf9dbe15c2e350900ebd60a6470177af9cbfc7d9f4fb9fdc59e5af85d6b564c57bb
]

private def stream11 : List Nat :=
  (List.flatten [stream11_0]).map (decodeChunk 10 256)

private def exportData11 : List Nat := [
0x0
]
private def exports11 : List (Nat × (Nat × Nat)) :=
  exportData11.map fun word =>
    (word &&& 1023,
      decodeExport 0 (word >>> 10) 0 (0, 0))

end OMA.RamseyCubeBlocks

open OMA.RamseyCubeBlocks in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro a hF hU
  have h0 : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl := by simp
  have hb0 := block_sound (depth := 10) (bits := 10) (mask := 1023) (perChunkM1 := 255) (steps := 900) (fuel := 46) (baseMask := 0x2eb000b000000000000000000000001000103f302a2006202a200030000fa7e141000000000000000000000000000000000000000000410080000004000e0088f7e1f28d13e2008f7e1928501000000000000000f30086000000000f308cf7e1f3dd00bcf33301e3fb300004000040000080000000000000040000000004000008c11a816efff000000000000001000000000000000000000004000008e8508968eb72ff3fefffffad8008f9f2d86fa3feff7fef74bd00000000000000000808f91a09020005480b1d8e00000fffffffffff040000000000000000fe7887afffdbdc500000000000000000a021000000000da401faff9c79bf00000400000100000000000000000d49effefefff3f820000004040006f64fc50b46ac5ffffffffffff7ffffc13000021d4c45f7bc70e957f) (importMask := 0x0)
    (exports := exports0) (chunks := stream0) hF hU h0 (by decide +kernel)
  have h1 := append_valid h0 hb0
  have hb1 := block_sound (depth := 10) (bits := 10) (mask := 1023) (perChunkM1 := 255) (steps := 900) (fuel := 62) (baseMask := 0x6a00720000033a02f8000000000000000002a203e2197a02f202a002e2fafe000000000000000000000000000000000000000000000000000080000001f30a0776132df5ff308ce77532d71304d130000000000f308c01d80010007302c76f532df00edf53285e1a7b00004001004009580000000000000000001000000000808f97a0878fff000000000000020100000008000000000000000000008f8f80926fffff7679ffff7958808f198d977e3fdffd597dff701024002000000000808f9fa886a000be0362f8608000ff76f9fffb7000008604100088200feecb9fefffffff100019000000048080000040000040e26cfcfef9e79ff00000000204200600004000000000dfbfffffffbf7f000000000000006f60dc70b46ae5ffbfffffffffffdfdc1faf8091fee4ff7bc70e95ff) (importMask := 0xffd5db7f7f90d8efb134fdacb6e55bafdb988beb7ee732f7f7e77dabf80)
    (exports := exports1) (chunks := stream1) hF hU h1 (by decide +kernel)
  have h2 := append_valid h1 hb1
  have hb2 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 51) (baseMask := 0x2fa02fa0000033a02fa032a00000000000a03ba03620072000a005002e2fafe000000000000000000000000000000000000000000000000000000000000e302c776032ddfbe30a8662034d5d21252100400000005308c43e4600000f208c77e1b3d300adfbbb8063edb000008b0520101480000000000000000000000000000808f9fa897ffbf000000000000004000409000000000000000000000808f87a8948ffffff301fcfe6b20808798a896effff3f799b4fd6a000788403402d000808f9fad87c000fd8eebf28a9000dfff2ffcffc000101310100318300cbe0ab6f60371f7c0389800d016008000000000000000ebe0efef60679ff0000000000000008000400040a20079bffbac6ffd77000000000000006f60dc70b46ae5ffffffffffffffbd9c1fafff207ee4ff73870e95ff) (importMask := 0x6fffffebeb53dbfbefffadfa1ef335b6a5dd6d6dba3f2f46ae8fa2a01734e4a8023c6024082054270100086a4c16800e388805c4201ae91fd78c17a0)
    (exports := exports2) (chunks := stream2) hF hU h2 (by decide +kernel)
  have h3 := append_valid h2 hb2
  have hb3 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 56) (baseMask := 0x2fa037a0000002a03fa02fa0000000003fa03ba03e2007a02ea005000eafafa000000000000000000000000000000000000000000000020000000001000610ac77d180def7e302cf29000165213f310040400000e30288260701000f302c779582de00adf510016003a000c0c40a00000380000000000000000000000000000808f17ad96ffff000000000000000400400000008000000000000000808f95ac96ffef7770ea00eb8890808f1a00978e3f7f75fa00ef821002040094080000808f9fad96f000ff06f4f2bf6000fff0fe00fb8000109715100010000dfd8daaf70834ffa02899005050018002000000000000cf401adf78870ff00000000000100000008000001040df9dfee927fff7000000000000006f60dc70b46ac5ffffffffffffff5fac096fff015ce4df7bc70e95ff) (importMask := 0x3ffdff75bfcbdffe73dfefefafbbbf0d080a91062d8aeaf8b7f740966e00037259944924e9800225793c8827b1c381af49b4165446eed3ceb96c34340d80206a241911402e190c9854801c880b043206408c0a288648ab57a0)
    (exports := exports3) (chunks := stream3) hF hU h3 (by decide +kernel)
  have h4 := append_valid h3 hb3
  have hb4 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 65) (baseMask := 0x2fa02fa03fa032a1bfa1bfa00000000037a03fa0052197a03fa005002a2fa9a87000000000000080000210054000000d0000000000008100020c0b500e1f20a0030420c421f302083f8205e40cf7110002180a00f30086630d20000f30ac83dc00d600bff51001600720000e01001c000180000000000080000800020000000008c150d010d38000601a9013b5fd02eb4c84020004085c4a200e100808f9fad806fffff0ae2407d8800000f878097ae87ff0fe610ff8000d29920ea482000808f9fad87f000edf67dfb2fb000fd0fe600ff9000113744000718e006b28af4fe0074ff9848e0b851e6012c04400b06066056fb688c07e0078fffa60b008604087760000004001c0005bf7ac180f5d35082428650f5006f60dc70b46ae5ffffffffeffdff57b3e2e77f07dce4ff7bc70e95ff) (importMask := 0xdde9f7efeca7ef9772cd73eae7dd7bf4f6bd69df84f678c8000ca74a12f1fc24693604240232b780ab706ad908a08244085a2ad800113508dc420c4100005502c0812b0f7820c400010000282840a0a042410008060400409004086000118d00a110902c7810c40044a28008086070f)
    (exports := exports4) (chunks := stream4) hF hU h4 (by decide +kernel)
  have h5 := append_valid h4 hb4
  have hb5 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 49) (baseMask := 0x2fa007a037a033a02fa000000001912035a03f21b52595a0052036003e2fa5e00000000000000000000000000000a000001000000000000000004000002020080100658500f3008037870dd60ac7000000000000f10a47795001000f3020031cf09500adf530002183a0000000000000808000000000000000000000040000000040709800ebf000000800080000020080000010000008200200000808f9f8c930fdfef02e0f2b4f100800e87a092ff87ff03e6f2fffa0000000000010000808f9f8d800000fff5fa61790000fd06e7d2fff000010640000500000e6e8a967f8e701f9d0000800000008c00000002000074e268a84e79a78bf0000000041001078000000000000246b813bf2bb450000000000000006f609c30b46ae5dfffbfff7fb5ffd6fbf3f74001b0e4bf7bc70e95ff) (importMask := 0x3fffe4c83f3f9ebe332e12ea5a1bbb1eebb6736efbddf7d95f2001773bc1d20804594c229aa6804f66902c20070cd248c10014234900916c240837800084280f59fe1ffdfe59f0f6d4cb729ac98000340834e00c8184040d0d90dd9fbdea2d6be11d301ca87ce1bc10c2efda4a0a14845890040cd300198920f54090292821c41885b680020d20f00)
    (exports := exports5) (chunks := stream5) hF hU h5 (by decide +kernel)
  have h6 := append_valid h5 hb5
  have hb6 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 52) (baseMask := 0xbf2035a1bda035a1bfa1b381b7a0000000002f218d2095a1bfa19501bf2fa1a00000000200000010000100000046b000000000040208520200241f787ff720004144910251f300043f8c154d2049420000000200f300053c4e51c00f300443fcd15e00bdf08000618320000000800000020000000000000480400e00200010080069ea585dbff008b07ad86ffff80000000042000ff72f8336979d8808f97ad17ffff2f006072095200808f8788979fffec06e1d2ed7000150008002c0000808f9fad97f00076b7feb36f30008e0660523d7000111610000508700ec080487790394f921000a943841870000081861871c7e6680127f8638dfe2e8a926980303e00000000000820149e3b8c7a9418deff3bade3f1506f60dc70a46ae1fefffbfffffdff56fbf7e787113fe4bf7bc70e95ff) (importMask := 0x3ffffe5543de90fffd7bf3bdb7f3bf4c9feefc11122f540e221cfd084662c80c23d24580e38c9089288baab208070214082088b20456004a504266410200006847058480010010000b1cc0401150000022d9c48289aa4a51020a6c448523a080000040894200c8084010d4cc04113ce68028824041e17a810a414d1caf7c20a0a000020800084112008cc201400800102240400802280400c00700)
    (exports := exports6) (chunks := stream6) hF hU h6 (by decide +kernel)
  have h7 := append_valid h6 hb6
  have hb7 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 50) (baseMask := 0x115202fa1b7a031202fa0bfa13f8000003e203aa109298da001a00100052faf8000000000000000000200000008068080800000000000020a4121887d912a308c6000000001e30887570000012010000010002000830a03210539d00f30087731800000bff4b3802082000000000000000000000000000004002020802081000800400a000f998800b0309827fb7120000000800007f72ea736f9809808f97ad97fdbe7da1ec0000000080869a0080068efff2e4500000000010000008b000800f9bad97f000f3f7ff37fdf000fffffe00000000000204000780000f63969dce80105f0000000841d4d044000080870a7197d748cce0608007deee8887ab00707d000000000008008c301400000088e6bfb3ed71f1d06f60dc70b46ae5ffffffffffffff00892327ffbe3fe4ff7bc70e95ff) (importMask := 0x7d3ffdff74a7f6feb7b6ff3e59c655aff07fc64efff1070c1abe7ff7fe6ff43efbffee800c7600cb000018034208046000020459509a004165c7048c0c00870c06060061018db2114c206c3440e0ec001948c7e43121650130892c2a720bf6808b826aa0801226032e6327c43002a0300c004ec80000801800a80c180080000990081002e14890620002004089401048800023100a8800b0c2808c0040000042644702218421150100000004190000000000084021000802949100000092280641001610)
    (exports := exports7) (chunks := stream7) hF hU h7 (by decide +kernel)
  have h8 := append_valid h7 hb7
  have hb8 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 45) (baseMask := 0x12005a035a031a035adbd213f80000035a03120052b8da015a00101152fae8000000000100000000000080000043040000000000100b3020101d7193cae10080001410000f30a8e71420000000040000000090003020e011171200f308cc7158000007ff03100038000000000000010000000000000000005020688040100080080000008d38800c1ea581bfff00000000001000fff12abff9f0d0808e9e2d95bffe7d0020fb000000808f9d81000d22ffecfbf380000010000000080000808e9fad9580005f77fbfbfff0007da1ebfe004000000200000218000b000fc44f00207f000000000104100434008ad71271b7b0000042704207ffb68aaa7186187f004000000000009eab4041200019649f7becfaddde0f609c70a42ac5fdffffffffffff201ce3c787df3fe4ff7bc70e95ff) (importMask := 0x1ffdf5fc6df41bbee4e4b6dd51982202722918165b1714f3a059356dffc7ee8aa623a8bbe553ed3a7e2502f7af65f4ea7e40623fa20211f56fffdbff7fefb49bdb208b5a3c70e4cf0018069a7e9629520885755058000174a5008c001242080606006105a937071e60403441d86c0011c882a430002781100c24121009868880806a30800602000843238c8003a400000112c800008010000008980090400b800800002044002000000048894010a8808002800a020010c38048201000014d00ed020484e0350001040004190000008000202900000342149248000007688411008f40)
    (exports := exports8) (chunks := stream8) hF hU h8 (by decide +kernel)
  have h9 := append_valid h8 hb8
  have hb9 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 49) (baseMask := 0x5202fa005a037a02fa000013f8000003b203ba031a98da03ea10e00052fa2e000000000000000200000000000400000000000000000030000200009530600080104810040f30081795310018048000000000000f300023e0009400b30083194370000bff0038061a00000000000000000000000000000000000000024010000000080105a0130000010005a4870000000000000054002a11619008008e9e08979eb7d600c2f20001c0808f8f25018684ff7beaff00010840000000000000808f9e0197a000f6f6fd11fdb000ff6bf3ff044000001000000600000c088209ae18207f02000000010000040200204300103590082882f86207fc6e80806002207f00000000000000079a2905820051049c18e00200c46760dc70b44ae5fdfffbefffff7f504db3ef80bd33a4ff6bc70e95ff) (importMask := 0xf7fdef9ffffefffffffffff7fbf363ebff4f6fffe7be7dffdfbd6740124a0fbf2038676809c000211bafd62c3d951443c7fc7a4e5e0baf1d3cf6803a00a8002d410262082d91059680a001fe215e73a7f86802520fffffefff7a9fe9e0fda9f9aafdcf80181532baf766d20e057dd2cf00c1f7a7a59c080343300202306100a5200504000084015000001080850630000781150828165203d6881a806a24980202000c2321c4000020000001574840008010002008da9080408b000a02008443106080020052894080a80400029408881030c284c820500209cea0ad020d54e0348201040000894000041000087201000b4098d20920000f680241008f40)
    (exports := exports9) (chunks := stream9) hF hU h9 (by decide +kernel)
  have h10 := append_valid h9 hb9
  have hb10 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 55) (baseMask := 0x35202fa005a033a02fa1bfa13f8000003f2000a033a005a02a210f813d2fa3400000000000000000000000000000100400000000000462000010000d710800002001c00006b3000572050000089a000010005000e30282308b0d7009308077205200009fd50204618000008023400090000000000000040000100284063b0000001000183d39d800000041641df00000000003000bd20007239f140808e85a897ffc75533ea9a000000808f9cad00013ff7fefebe00010000002000e86000808e9fa497f000d86ef6f2fdf000f7fefebf000000010004000604400c61889def1030ff2260080008c180260602e4a1863137e408804e710207de04888e640431e60004300080000086f9ad656201d8468a100023a0506f60dc70b46ae5ddfffbffffff7fa98f59bb7fbe7fe4ff7bc70e95ff) (importMask := 0x7fffffffff93e67ffffffddeffffdf0a0f20615249d9181c68408aac68ad6e10ee97409220c730df58f861004008a4801d17773efae2ad7f62efebffe3ffe2bc75fe105ef1b10c01e3004a0008402b48cab22d6009579e92a812be39c25fd92bba00172b66fffddba1ffffd580003d25053b401004122c460800000430009b0ec175a7b40c1800531002022041c3b4b0058420483400e02d005b89c1041020670134c9a91e3a43dec89b83eaa01c022ee62d73b9d4230524110c09568c2200000004aa08cef090400b040a5200e483d0708002224c89608088840a21201081243042848d28004101cdbc6f022d84603001800400047f12000c1220806000008800901809200087680654008750)
    (exports := exports10) (chunks := stream10) hF hU h10 (by decide +kernel)
  have h11 := append_valid h10 hb10
  have hb11 := block_sound (depth := 10) (bits := 10) (mask := 1023) (perChunkM1 := 255) (steps := 242) (fuel := 50) (baseMask := 0x312005a005a000203ba19da02f800000252033a005a005a015a00580052ea180000000001000000000000000000800080000000000008000000080000200008000090000008302001e10000000000000000000006300410083196008302011c58000008fd2000420000000000000000300000000000000000000000f22030000000000000000000009000000801000000000000001020239ae99000808a832085ddb4d0890000000000808d180000000ff776e2000000000000000000300080879f858060000820a8ebfdf000f7b6e20000000000100000060000080000008604201f0000000000104004000400010010179000048040000745800068660060700000000000000040000102000015240d08404201d46f60dc70b04ac0fdfffb6d2fbd7f080121ab6fbe1fe4fe7b470615ff) (importMask := 0x7ffffffffffffffffffff80981000007c3b80000c96250e22240008100000005918000400828804901e80d052001a714730f31a098000404420abcc17342dc152a3133020606440164d98474219f60123c20502401a048000334008a22c4048c2a6c8010637810389c20a781002b74fa77ddc080fe9c0804020000132001800120080400000001000100040440120040802470402022041412194070484000444482410100180020220678021a82c02200396c018806a28088201803063008c01000400000006880000000004200000008000080008000080008020000000000840000880000100000010904280800000000042040300000420008000000004190000040000000000008300915008100002280045000640)
    (exports := exports11) (chunks := stream11) hF hU h11 (by decide +kernel)
  obtain ⟨_, ⟨v, hv⟩⟩ := hb11 (0, 0) (by decide +kernel)
  simpa using hv
