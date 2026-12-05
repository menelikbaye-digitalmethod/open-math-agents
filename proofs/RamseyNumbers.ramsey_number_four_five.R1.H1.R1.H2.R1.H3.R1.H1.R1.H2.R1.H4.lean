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

private def stream0_0 : List Nat := [
  0x6a9535371956000e6d5853b1953800e69b46a87d23400728e0315591bce83a63e2689b8fe944706f0039b1be328d0aa906753c49fafebb8d53e15efb1bc00e6f9ee768ea5b9c8de3c2709de7c390d6a58e8b42786f2371d1bc00e6c9f3c6358e275afebb4eb9c0012d50de09d6fb16e750039b5679ce76328d0b856400e6cb28e235e78b52e23a8f039e74003a0e9a4a3e2c89a9324f2c0359039c0039be739de7a96a3959e7e358dc9f56400e6b9b2bea52a8b48f0390d46f235b46a87de7c00e6d5853a0b8248d23400e6cb12c235e7800e6d5927ca28d63a2c122a3aa0309590039b8dc9c274b0a963ca38b40e43530a3a1bea027b1d5655853a0b56400e69b4a107dc7400e6b9bccf1d1b46f6a86f000e83a6968f8ab2c24ce7400e6e928ca342a8b995122a42a030b9c000e83a63e26a3f47292a44c8a4800725c8465c8,
  0x9079ea5a8e2ff9f0039b563558d39e9d5580039be85b12889f8e2358e8b448aa7a42a0307550039b324dd37b55e85b1e7ce0486428d8a227e3d8e1222d2a737800e6cdde7fa23c4a227dc78e23536cb4a9f9f0039bd54048de345c4b0a723c0e570034f58e959aeeb9ad052d5400e85b19091a702fbc77a20039b2b0aa8e3a100241e7ba0c76d9b600d70dc75571d00152b7c711f88fa03a00039a35dc36f80de72fb5c1abb64371c09422212e7c0054d52b7f9c0039a6aed9c7c70c7400e69aa6d152bec007206f465cb380c5bece83a63e2689b8fe944706f0039b562fb6c79d8d2fb00295a58b32ba41bec00e6cbc2e2386c400e6b9b5639de7a75a38f127ca28e14e8e8aa6a88d6c5af4883920ea08354d56000e6d718de3c274398e9705640daeeb9ad0529d4004ed3aaf1590039ae6e328d0b82e49f2aa3348a90a814e,
  0x2148885cbe0039b54d4dc64bf000be2fce32f8000d4375dd78034d1001b1e879f909212f8001bcbe388df38d20338e83a63e9009a2aea7930b71bc00e6ccae85b12ff552889f486a78d63b2d8ce0039b90a418f921e78a38e4a6a42a02fcc2a54bf0039b8d23ce78ca0039b6f8d1348cf72dc4734cebecdb355c30357073039310be328d48f234e78be001b1e871d350009d4f1328003a0e93b2948f89b2f8001bcbe3a0e98f89a26e3f0d6402ae4c2dcb0352436f8aa338cda6ea2328c8a9dc5e72d8b65551bc00470d431cc5a9cd400292a50d4000de560be6fa75338f12809f289c770cdb352a6e72d8b65552f800701be6fcd46f800e6f5100a34e7a759d400e6fa28d39de7a96a3a3c2f83970170becce3080de81c570ed9b61552f800e85b19079ea5a8e2f9c0beccec77a20039b5639f8d39de7a96a38bf56000e85b1,
  0x6f4c40029e714dc3580046697a7ccb35400354c446297a7e9e330cc000c46f0c53100047919a7cd50029e465c56f0c43100037ce3a9cd00023e3a89a5c9718fc3633c003a0028f8ea269725c63f0d8ce0039ae6c380cd7e00407020ebc8e4b2fcea26b31579710da3f30766d61d073d2caaddb144c1000be48eab304001ec781e5b62fc0048c3eaa4be0017657c015f8331bc05344be3a0e93aa3e1bc00e6cca6c7a12f8c13c4a02889f5e2358e23a0c8b43523b33b9ea9ea135ea0a40d02fdc7c9956556dd2f800461caa7ccd3380090642e7832919782e40d5dcd4338c1358cf705c2a80dd30400721ce374cda80ce000ce5fa42306a0468dd728c1000c13368e704d730400479c572cdb35000708d7a3aa0a58c2715cbe731f5414fb74ce0039ae6cbe3c4a02889f5e23a0d91c48a3b33b9e38290a814e2fdb4ca685c9878,
  0x8cc388d3a19049f28235338b4350c232153b7edda288832000350c830d1e35000a36a7a98c330c0035d1e33cd45f4cb3c4d40029da80d735c0036cd4718e035000488d433c00e6a852fe1583c703380072dbb314cb001c4724db36aa7320003091ea2e90a34d730800e68e9338cf30497258d232d725c43634ce392a4b358b62d0ec310dc1fc7e54cc8a25c9548c10024f9449f38c0026a4f944ac34c002889d934d2000053aa4a92c9d310d63707f54cc8711c9734da32c0034cd25511938ccb5487c27d18ccda0c94321c477d3b363211a47123a92aa4f84c18de832000e6f66745cf18d1a00298a98cb32c0032336320002d8b4a951800333a6c35320cb94aa12c0c8001b6b447138c00e69c854ad16d07137800e6d7ab76df21c881f5b82046e82e0d0dcdc0039ac8684a147b35800354c4711c9734da31000310d6314e0,
  0x380d9001c97115735c00616e53680d3740d0039ac971ea047285e1a224d4000bfc971e1d0c90039a38b312fcc20039b6c7a18fa4a27ca08e23a33a4e2d0370e24f0c9728ec052c0dc350c23355330000e68a18fba135cf190037300c9368333897e2fc018c2233747e1fed19f8771b9a128400e6e378d0b58e15936d41af1357944e1419632400e6d1d3651f386348dcb52be38a6aa52c8c03268e30000e6cb72ae353c400900f1474d90039ae6ca23489d28635928380ccab3897e2fc0101cd98c2233687e1fcdd9f86e1b5a028400e6a198587e1fe8238800725cd710da3680032d506f1bd374dd0039b47cf1474d98e6502a4fca8ea2388d90028fa70c03c400e6dd07bc3f4d43e674db0039b014075c9715f8360d23f8d0ca934a90de3835d59ad5ef7784435c004d93580ebc504d7001cd724cd33400e6b9b3ca32294a6,
  0x39b9063e3e8f28d56b0155a320e002cbfd3c6417c4d7a0640039bb013b519d1781f70e83b0f99038000e6d7657c0102d7e0ccc232ba16c4d88fa4190b9e0ca3937e353652f50de87b05e36400372b9b013a4b9e87945437c004bd3e50de837000ae6c04ecd90039b27cef8d4d8002c0ae4593500072dca704d834400e69a6b55a31f8c80003734570014c20039b008040255f5695b058175f95c0cc320dc35284c18d2373e8a1001b1e8642300a230400e6e3a8ce3d2c8c0000ea3ba53954fa28400e6d6801003d597fd5c6f03b63d94c1320a1300d9934ca8d0d427037e7a3a308b25663d0ca51372bc4ade1781de1446f0012a4fde137000e6c380ce335fb9e3f0c236400e6cc9934ca8d0af0df9e30b1c8e8b28f432944d42d06c1adb06d8871de3189484a00d947519a969a544d4000d73655055dcba4cdf36400719c5,
  0x2ce890e412a4ea96c3248252325ab6dc7f1fa1d8374d1b86c4e1407c5e54684f0f2f646000e68e929649320bf6adb71fb4d4e140ab9f14911a4800047c37485203a8d3038325d55e02d1f002549049d48400e6d200c835970978fa43324ea2d72b3207683b391b34c4a549db5d3480005ae513b120000e92665c0d56b96cec47c00e6b9b5fa4d3a499970e102ce890643268ea2965b320320d4bf925ab6dc7ed3538ab92f4936673d1e0039ae6cfa934f22909997ce1d480bd4cfc0d56b014ec320bf6adb71fc7eccdb51f1180039ae6cfc958325ac053b0c82fdab6dc7f1fa0dccc6d3f000e68ea320bf6adb71fc7ece34d4e13cab9de493543f0005895a0d4055ace10039b364170597e0cc648d2373e8640039b6c7a119037588d890a418f8323eb9e3ca358e56b014e04bd437b5e87b06119000e6cc10c86427ca28e864,
  0x79333f1292c2463f000e6b9b268ea47d332fd246adb7db47f1f9d27520d19c6d74f330c93900120ac2ae7b4544cc00e6d2f490d4759290039b479183a4a437c1e5ac32926423e1294b924ad1d14e4df00120ab9ed4e5290039a68da41fc7e8751f002404b0b04600047cb037e4637c00e6f6305817d957e0cd184a4373851e27ca225e542a89a96a640d4e10039ae6cfae1d2ce18e9264a44f129954e10d40b5ac053b0c82fdab6df4f1fc7e6d47ccc94c4cf117a2aedb43e38400e689a3a8ac3215a2fc0b6adb7d3c7e4d9b5990770cb394f000531337a2aedb5254d8009324a2b12c0039b58b5202ce8d4d1e3e91f932402c5290039ae6ca43a51f958325ac05320bf6adb71fb4d481244b9cf74754149de47c00ac2ae14d200039a2a8ea322462fdab6dc7ed35384f2ae77924d511f00243904aa47800e6b9b4611e47d62,
  0x37c002a5303be44386484f120ac2aeac98c4d035b0845789e016ce10039b3f139b0035b0e404e059195de73d9a0e93c0039bb084f0f76d74d390039b2b8e1901330d6c0b083d19b6d74ce10013e4d04c7c5330039b8da354a6b0b00fc4c0005153577df110c4464529001421353477df1644433f000e6cfa8da352c8e00039b380df8c8a529a36300ef920ae3863b4c12f0e5e27fa01114df00120ab98c4dd3478b540e8e10039b290fa8d8e00039b906323bca58d8df0039b284c9e84d8479b18fa4228cfae78328d4e037d2f366469143728400ac2ae518517b0df0039b4b84d741ef7d83e36400e6e378d0fa32400da9705bcd90e533328d8e851e8f8a34ba45ae52f28400e6b9b5fca1190e157d76d480102ce8d4d7e0ccc237cfc9024d8f8c934d003a9ab6dc321fb4d4e140351e57c44c190003a539904a4908325ac05,
  0x12ca10039bdb5d274dd419c6f002a8aceb011864000e80056a9063e0c8a49085b0039b1bf6bdb064018030216a56b520080bd4ca13a0ed37c9a384330d248916472941b4d0fcab81b0017fb01299314e0d6c25d8451941b789e066c5b06c00e6c605303238530492c0db5cf74c5a384004cd20922454f0fc05d39385700e4e10024347a4d4cec04e54e0d5330039b90100b0d3816465779cf6683a53800ac2ae151257a36d53000e6c4c491d3db530001204b24d480003e8b05d8c2901200039b34d6b9101e181244bb54745cf7785218000e6e3e904a4908320d16b078604912ed51d173dde148df00120ac2ae630547a1ec18060000a10cc3437d765c039508e14c1493be3e90642290a10039b8da4a29549001414c1300039b8ca39e7942001344f933795410039b351e3b01d61143a668e10039b05ce037e323863e928ef,
  0x37cecdddcfdb44b74d330003c48eac3b00053aa8d7d2337c00004023a05b37c9a26ce13a5670d033922452945b0023f530e159d660ce48914fe930ab2ee4097835384000400f5c9750e248914fe930ab2ee409783538400014ea8f8e916d6b16c00e6ce13b352004023a0dfd4c9a4ce3f3a568180600039b4cd4c03d72daf6c1bd25542b70f44c12d907803a4cc0076c3b0e990540000c8365cd4c0039b59d680cb6bdb14c1bc3d495900e9de77c5c4cc00e6f90d48018fb8fd4ce95a16a37cdf0015a574043a40e5794f34e3e38d333b0ec000320d9715cc1653c00e6c1204c063ab5d3875ed58e903f578fa4a3a13c53b5f48c3f0f98938400795db4a94e003580f1236284c12de04f000e6ce358127d8f7773f66d95330012748eab49c00e6d6b5a05bdac64db0a10c8365a8eb92e57264e10006f0f1248f9236243e779df,
  0x525a30039ae6c320d96a058080295d04d313da388c95466f188ae2d1c46cb39310039a66e198587f1f1a766c00e6b208b62b1c5a10039ae6d911e038b734f88c751404e1347cbcdf57fd3b101d566c00e6d55561cf7553b644000f03d8055800377de03cdeb4b1ad550005b182414c4a33f8af916610e0a8961310039b95635551314b9ee7d452145944c400ac2a84ec461158d7d5ee145540039b1809c95635278600039b95c9e8e2353f8600024b8fa4a2705b0006016c125695d010030400f5794f0d1330e17a6101c048006158301d330023e92c9625800e6c12d74ea01b5e4cc98264e95a16bdaf6c55241292420c8365aa573ac1200096550320da57550004c154ac2a837c334ae5d55000e6d30491cfdb44b74d300039b551304936d73dd312d54002b0aa0df4ae56980a555000e6e3e9289692c340cd7a5936b03f6c,
  0x8c9422c4b20d636550af55000e6c1cdaf6c5dcf33f9a392a365d55e0e0014a6c5645e7db5500fd770003cd61910039b8c942380b12ca362bd910e4355dd7700154590ef90a484dd91d603c0f6c964400795db4eb6d0edee644004dd35b15370039ae6c380ce3d3072c984a8388771e2e955000e6e388d4b53fa3a5e8384c400e6d680741c5ad3166c333f15a0181368e388c9422c8b10d636550af645a46aca391662278fc0039b647181b06b8bd910039ab3ad5a04712121e6ac009089d278d6988a335800e69a4a24811fa2c690006447d1f1a769000e6c01008fc8e1428c8352c8b13816f8d80604cef2be42915a428dab647181b06bb98fc0039ab571ea04711c8846bdab002b04ed3576dee115a40039b68cfe526358d929ac0fc7f9d50f0fc0039ae6d6a058080295d04da38e1428c8352c9548d99b2bf2c66c003d8fe,
  0x15dc30036dd7df070800e6e344789f704000d954565685ac1c70000e6db75dc04d58108c942d5c396140501c1c5c0f24b1596edbf5403e6f43f785f66584456400e6f7773dbf0003e0ede16f400d61910f5966ec3e785f6111bb002b8778446ec003cd2c2d23f38db70039b4b2374b000e6e388d4f32d24f5dc0000d685ac1c55000e6cfc0400400f5603d31d5d540d1773cc5b3d9ab0d9330e17a6101c3f0005cd6f5c4166ac00e6e32508b22c5830e0395e81c4dd9bd61910f6c95dc00e6d375ddabd7973d75370039a006e3b848f23871a009e180ef979374dc00e6d834cc0101c366ad71d775e5dd9bd61910f5967c9ee15d830035f0fd770f8f26745b4d5770019b6c000e6c165775dd797766f580f6ba7c9f015dab001e6795db10d9b0035f0fc3e6259d0ed3bae977001775e9720e005614c0550f32d4f6929540039b,
  0xccaf95d03001665c4043f0003a806049610cc5b26653956572bc1b00001009826003304800e6c1bdd376048fc021465643532942e85b1524fe40e428ed6860c0fafebeaf067020005013e4a9e360c00551595ad68071590039b1236b071c5db1c12c86f38236460020115a018131903d0f1370f99d4ec5465146001f07b93a4dc005e56f04d18001680117d5c41312000700085a0045f57104c080039bdac1c075c5db1c1518b22c518ac16b4ec326fd6a66c3f0f8160200a15193625f8120080039b01003d5b57461b76158450837460000c99b6ad834dc130dd79328f227d1846000e6dc401003d5b57d61910f6c9518326dd85508375180060dab70c3704c3e32acb6754651800e6d6b0c96a058080295ad7413d79c471000e6e388d4fe71400e6dc17103ddb5bf7493b71000709c30f03e6259d4ec46651c4001f27c1ee,
  0x32479116e0dcfb3ea6497d36ae12575f7d37c0000804568970039b06cec40f5d3a815dd35e613763b5c025ce848e554e404088dfab43d1304b7d41b001185f4fa4e4003b0ea055843b4973a25557cfa5f56901103002428f8a43b400e6d463f001008e8dad6fdb0191bc4f495848fa42290ec00150adab713c4f0039b40f6bdb0ec06d46008123a1ab00ced0ce48915592963e50539616ae4941b0039bdf5d56140097a5d2ed590015d5781951800e6f7451b76565c001b5d3ab5e611800ccec3a23e908a43b0006164a8f8ec37cec0039bdf777755c00013029256908df6140094e4125d84000962665395e552bd800015a004023a1670cd598fa41908a4564002689b920e1914a55640000c0f3a5463a8968f8333a164518000115e004e88f89a26ce1518003f0063a9035ec3316c9994e5595caf40c00008223b96494e55,
  0x3b000e6cf7e84998d5795f6343e899000d6008040895c59037301033b0f7410ed9549d35800e6e3a8e2352d5030039b302322d635524f73b00040f9e359795f4e035800e6c993b4ec8e0fb2c8f05da36dd09d2bf76965c00e0d65900f692a85392a4ac3f7e4d6000ec524382d4c03b000e6cf72663826400e6e323b103706345f5798d51e304193bc3759503000990e149485030017b609a33b000e6cf63dd828d4382d63a26400e6cfc25d6fdadab05c1905b6c13c34324993ecfa8d44f0011ee84a227cd8951c55895a0dc03584990039b578e002e3213e41524ef13c00e6caa8d033266358d92937c4f0fd347f84f0039bdb5d237c00504feb09850ec4f0fde22640006c99014ea05584600320d16d5e0043c8fb5f64c3e81b0039b25cfc6ad6fdac320d017db0df610fa92a55264990039b2689bdecd3df0993a55a02ce8,
  0x98ca327800e6b9b3ecf75805bd4801d4f492537dd7f54749de15c99000400e9e17712e25000e6c1b13c060175d0541435b5e250020115c56c3227969265c140dc50dd6113c003b15f715043dc9926400e6cfa014a816e32906532989e8ea350e161dd1c5dd9c04d83e0fd89af52a27800e6cf78e1033d838584fa0039ae6c4f0500416c99054a84123a8d4382bd61c9f2edd07f1fb766a1c04d83fd834bd886b2a000956572bc9900099251795f4c93b11e704d840dc5609620dc940039b3ecfa8d4ec0003416cec28ca4250af95ca8960385ed823f860914940039ae6f9e8d6553eca827976dd376701394d83e0fd29624f30400150a45686e30dee4220781cc9485e8023c940003b0eaba4ed2e7a53900129005890e83b7feba1492e63529001c36c03d4d800e6ad6b8c7b1b07a9fd290039b8ca4194ca627a330e17b609c5,
  0x5e0f23ed2c93e382d0990039b0d4368ec570039b15c110cc992c9468d63840d290e63b296403bd725980f00cd65383faf6c14f8110015e5755a039390039b2c8fb51a3b8d8f00e4353b57002d66d5b572a0afad6b44e8b2001350f83f808af0039b050060175d2675e8d63840caf2d5290e49e8eca5900ef5f102358fa538ce0fd41b04990039b6177d4f9d24a4003594ed803fd8b4b1b8fa0003c0f59c6593e35800595625700f27800e6cb23de3b908353c16326400e6b9b278b2266368ed462bc390d4013017430567d24b5044103d4e2d5b2c2ff571de0e2a06c1ac3a10440bd9dc0f4110039b8d5032bc3993a3b2909e0039b2c8998ec3526400e6b9b0d036278fb2655d004f059f4900f56d5ca80e8941044078640770570e43d6597402c570039bd637d615ea7485e2a000e6c05d7499d78990039b8d63840cb40e24f,
  0x2e4aa270b44a43903006014150516e0443615c9e60cefafd2d50de378059175e76583d030005dce3338dcd207d1f2e5044000443615d3960c0c3beb5afd695c85400c0f79cd60300028c115756206011000b43bce30056637178480031057004400e6f9e0479d15c9902e358e10328cb44a43993e3c250dc5e0070055b574f202c004819a0f578001c55dd6628c00e6cfb574013c00c5e15f00f56d5ca85d8a34800b0f57065942308390419c1784d80df64ec0b001b75bcd64b170001500f9dc7a9ec119200039be781c02cc2482395bd500f9ea7b05402c000f52f6716f00170af56f914a34b23e4e8afad0a30039b6dec14f92c8dd6f5bc00e6c1c0780bb05700e6398f2404bd43b32bb7a0585c0006443f54176002bdb045e4bd437b16f001660780b5b9700e55f0039ae6d67d2756d5ca80e841101e42c800e6c050556d,
  0x3390215d83af6af0f00b000fa338ce001413dac11043f0f19a76c3b370003bc9c5f00f3e8d63394e5043fb04b20039b044ef2aa4f0d0a58ed83af43f0f14e2a8006056c5dcaa0016327836298003de4128cf058c350d89e28c000e03316e54298a30039b264350d939004a38d5034a4382a8ef3fa41504b22e5fe788450e99a264000fc3cab8b90039b00f56b07575d8b20039b5997200f5603f575dabdb053e2a8003c2412ac57900a528c00e6c112663540ca32d1290e0392a64f004ef294b25983400f568ef5760d76af4990015a584032a400e6cf027d465683400f56d5ca826499000993cc5b2aca93883c0f759d6c6c1aef6264006c03e4d5ea2a400e6b9b705610e2332985b3c4e22fe3088c7f1fa7e1b86c1b49901f4a1083ebd99b644990039a5db491003ac41887704d26400906442a4110039b7063447a3540cb8,
  0x2c02010090855b5703503000e6b9b02c0c01805d74ea0541406f5e004e88fa413a4ed0d96d0d16cd24392537dd7dd575d9b1340b0001b0d4362781b0039bded6356f7cd58e9d5c9916ca849c3338c1b0039b0301b004e8268350d89b3a566daf6c4c06f54125904ed03000900a38fa4c2c2434a5255403d6403a77dde12c9b0039b2649a3a77d598dfdaf6c268004912026800e6c1b5755a5181900f563a436d5c992a13c2f9237701b0000c004e8268350d89890e462c4b02ce4c974e90cd67030002624028e3e2b64c26ce14a541495500f03d6683a499e29383326000294983a64859c33260009023e2aca300099260e959c330d245920a5268008fe3e268990039b13d395695d0d83400f563a419d5c5b2a09a4963f6c13c03000e6c0b8c80c264060175d050a3d7a3540d292d4b40e039298012a836372412c8ef2717c,
  0x805216f503d03890a569649d2a800e6d344e1258e4200039b2681013f86e1f880815b5680504000e6c03d5b5708005d7563d782b0a4b3d635f6c0200039b5c4aa0ac29080b3deca8df0200018258c1c2a800e6c08dec4fdf04f0039b26caae1b7ce1f88dec105ad5a014100039b00f560435708005d7563d78292cf58d7db0040002d42a0a56458563080200039b2b4b3d63896c35a2d35bddc511b3766a7741b57ed28072d400e6dd6754532d0000402b0156304000e6cb40180556d63d582b0a7572ccaa2a800e6d5a00f56043572a8b30a8295916158c202d0002b4b26c03e7a9dc14c3a7acb30003c0f759298b20039a86e198587e2b400d6c6c1aef6298000e42b299610a81003d75040002a0aa000390ad6158c1001d7429800e6c08dec0bdf09b000040255b26800e038206c00e6f81e0f84e1b8de3f960237bdf04f,
  0xaa2b00ec3a119956345a0f9f1110f3b8ad31c871be0fa0039ae6c6b1e4759b1ad2047c828f3000e12b4e10039bd7cdfdb5d3794661304b19d92654133c000e6b9b2f83d0f0403843e6259d11853c3e003a04d388ef04c89246f8886f62408b1ae0938400bd2f31e4ef0007e204806e0e8000bfbd089200918847622dac38800e6b9b33b0704ce1d2c6e204751e60a6b47c384001003a624400039a373077c5df38444119f4654370e059d430f1fc82201b8384007f59d178e10004c12dfd6546737000e699c2fc4d131df7c45e10d93676f49b0592030f33800ac2a86c0530e9eb2f800e6c03d5b5709005d775e2a8295856403c24000ad2d75fd619b2a8005780f2a4292b4aa094242d758e275ad6c6c6a5ac6bc7d090002c9b00f83f6243a7ade914cb50039ab6b49b817e1f4232ab58e275a6bf5b1b0aa000b20e950776aa,
  0x933fcf4e719400e69134433c09000e6b9b0904f07364e18060175dd8f88d780f0ac292b4aad5f56570145a36b07f6c49b89d7cdf70b8b6c065141d6ddf76dd0bf6b6ece306d1b22203c00e68be0f43cd30407fdf21444d674ef14c91c3d260039b6097bdd013dac1dddb6c03f89d7cdfdb777709e51404578b4312aec1d0736bc0f0039b384f00fc3c0a9e576d64db83b03f4cd106c1eb7081c0f0039b3f15adac03d5b6cd5c1c0ac292b57301cb5d60dfd69b0d6c531b1ddd304507000e6b9be15715877403c1cdd95e0a8f0d61c037f5a6c37c3e8531537b866163a07f9a41c0035b1b06bb98fa000e11043f0f1e63c000ab2c90ece10039b0d43626c9ed9386d8f880915a01805d7414d7968dac1fdb0f038429584133e83d0f2acd2ec5119953f85a1adfbdbb7081e061e890be024002ceb54721c6f83f8003ccf300344,
  0x794441845e3cf0cb4ee21e07d1c74f4982414000e6c3513f64e182bd8f885877404f7619789d7f77701d5df37b5eb6b0776c70b6d115e578b431404abb0701cf06bfe291b81d0039a1949a0f43c562ac101fad2c4d1305e39f601490e650583921585a0f1c032590225ead5074721c74fbd35022424be526194001bb6243800e6b9b554791d46b827624402ac3a23d247a238713911368afa098e40011243a7c9e8e439000e6b3ecece644c00e6d640897adaf6cdbb70882211e9100039ae6c107c832b29f4089686776b07446db193db85944ed5b38721c5a7d4308201a849910cef3a39ce70033fcf4e749800e6b9b1ac79556f4dc26c8248081c7f1ea08be424cff3d39d1300344aa03b0e8650f83f63601148650039b56df07c8321116408864ac16811b6b0758ddb06117b6e638651b07a81f7019400c2f081e07d3a34f,
  0x888367c46612e6a0d800e6b9b1416a2f8ad0f03d2584002b070f9896744614f0f8004d3bc912270e0da212c4761dedf679291ca399bd3e52534028003e39e42a834a400e6c578f2392e1270039b68dc5886158e4b12e87a1d877a18b10039bc63174f8f300161d2ce51ace7001243a89625800e6f1868ce50039a3a00a8bb0f1e0771f47c6e5ad1d5a0d2ef31c43e1870e0d9f1131fd39337cc08b42038ba40a0039b3e1444005b8d52439000e6b30ce3372f48b0039a0a8295fc13140650f43c1034bb16ac1188b856ceb54701c871d41a79ac87224539c52613424d3c500039ae6c791d46b22dad111fb12d940fa6b1e8918308b0039bd3eec12dfbdbb70dc621818901eb500933d397729ec8b0039ad12a8ac03b0e8466343e9ade51ec449b0650039b3a0500f34b2086e8320a1dc8b69c5000344aa064ac03b0e8466343e,
  0x581f1019c3385114010000370e4f04f000e6b9b2d757d595c56c140b19d5a0be14c1607c4dc3ce214000e6b9b0115b0b010aa1b00ec3a0f9e9ac453151eb634350970e5907b1e86c0de0e04000e683c0f49610307d243e62410088145915c0dc3588f0e1ec100039ae6d9d5a0531536b05b6c04035c387b1e86c83a21dc037db9fa04000e695cc3c260d8108847a9b81d1ac100008920c8a6b4360039b9be078189007400e6b9b1138e675933bc0116891226211d8774a59e9c63b0280f1aecab35b30e0728f3502f4f9c9c100039a4210ba12884d00f0039bc5d3e4ea7d02800e6c1003c0425c0901b5dd781d57014098085a386dac17e236c02b5fd8789db76f37de50d8320a5f15846612c6704eed651301a26ac1850dc2ce1a8080007f20ae24c000e6a6bc186cdc0500039a2b4363a3628b86d1e1ad0d800e6b06dc06c,
  0x39b1e86c81e0c0d929000500f989674462a86b1b34bbcc550cc29328ff21c8967db3c50722a800e6f5c00a6e886201d8774a746b41b315c722f3508d4f94eb263fc00e6caa1ea07830362a800e6b9b154eb0da21818761dc909b6712a8aa0039bc6a0c4a4763ac0007621028762a800e68ee3aceaa10550039a2a81015619c10ad0f0ff4f19c135f30fb6043b62bcc6d04000e680426ace0d471c38ff000ff15455000420f43b66d890fcaa0039b154bed5b572c8aa798350fb60d2b621b4550039be3b5d56f5e0b055154000109a3382c154ff0039a04216040001044039000e68bed2435154550003d0eea833800e6b0e7c86cd83622f800e6b9b570145a0e82fb0f2583c15450185f113199393308ecff5163515400e6d9d3931a1ac6dbcc550005514d9d14000e6b9b040bf88d3c2d757d595c56c140b16a2f9680f03d,
  0x598aa59c390d62458c760a61f19400588e159c00e6c2d0b15bd5b572c9100f9ea7b054598000fc3c441610039b2ab56d5cb24403e0fd890ed9c3ac7a892110b8713fcaa0039a795db9b04444000e6851149e87b589110539ccff0039a9aef00fd9cbd8521ac75e57936b01a591650cc147b4503ac00e68ce570145a01f05d299ac3f672f61ac75e55ace4caa00004268ce0c8652a835589610fc3c797084406c19400e6b9b5701409968dac17db1299ac3e0fc5067589150aa0d8ebd2ef30cc87c51b267c722a8001ac753acee3a923a0ced3ac00e6a211d877679b21ca6f112f21e74b0a4332a9ed3a8a12a800328ff2a8002a83558964584220943c194650039b0dd431ec7a1b20e5880050e2050c007eb4b4406b584000ac3787876892111c1430039b5a19ddac54db36e7e9fc0cd410039a570140996805d299acaa0fcaa,
  0xdaeebdb05a7ef6edc06a2eef0598250bacc218000501f5e9710039b3874c0a4331c46ab2ccac64f927cbc908bc0039a5b0290ccca4bd6503836d361d14c7299a731356c00014141ed136f421c89c50724d3214bd6e3b6414bc00e689f282875b800e69342b0f8a1c572f53400164038365b34d14053055f9654585b0005b0145e96c000e93ab215b400e6d6b3e100c86363d16c00057c90f45ac00573440504d5a2d505c1f1cb4f0da1d0b96a0039a0109ad10ce0c8aa0d50cab1fa1126c0f96a2a800e6b9b0a4330de1f89083216d582c15088141a969b5da69ac8c156713004d132cdc35664050c4d655430007e964110225a2d5674721c454c482e8934f2166d2ed663b8eaca16a0012b4ed3590a832ecbb0039b8ea35405660039ae389757344050265a2d505c721c4368766b0b8508934f2144d6b67221caa000652fd61
]

private def stream0_1 : List Nat := [
  0xe3b7556d5c5ab740b0145a0e805c1f831291d9ac5b000e6c042695c0b0145a0e88331a1dc76e79003e27d5256a0039b8187f8202e0cc2d5934b81c7523c7781364d8dac08ac51181d9b444169f43fc001ac6dbccaa0039bc6b17400a00003e0ff60d890e1b6f321800e686583e151c1612a886c0a6c0f44d670650039b0f9890ed9c1488656f4ab1d6d21c890a433581ecb21f713415142c428037d3cbc4d4f98d5668d1964e8860032ac84f52f00032b4d874f905c72c85705b8f2904a00039b0b0860d4e1d30371c46a82c860039a5a96d2f16c218290ccca280f9d40723fc4c1367314d72b30860039ac84f5a14a02f642280003e7501c9345c88cd397200326c852e5d0003e135c88573d172001715900e2181565173d36cc0ba245c88600058165f95cc00e6c8920ef52408c82dac1a9720039ae6c50d357ad2ec521889,
  0xff1096a56c2c1899c5c9882856c0d4a27c06e1b044d2eee0a4330dc7d7bb127d34f12c46ac0b805569598ea48cee94ced10800410f77c1ee956534e8b80039b81f7028800e6d5c050e85a1998336b1186e1b46cdb34b6e2ee0a4331ff14d4312187097a1f1288ea284a10017732945521323e4bd2e23e288c55355254e8c28800356fc4555155dbca6678314c50039b15e36401770039a1e8779c57200062179f118800e6c04d599cd5c5e2c9e55a800e6caa62575d6c3b3ff705a96c013565cb57b1f590cdea7b0463fc00e6c2c0d6c9d30371ea0e5c800e6d5b0b0357c36edb36b5a0155a433592c90896c0039b5a8ea48e3e3a524571e50536e5a36cdad6a0039b5a99ce57935b356d5cb27976edb36b0642d0b1ea7b0465a800e6d72830141d87a595ac0641900081202f35d400e6d7a3a0298331a1db9ec59720039b,
  0x598ea48d843b4c50039bacc155a36bdb36e2886d1b86c6e3121fd450007a1dd723b98b11b12240826cd01000150898d590630ddf43b800e6b9b0b8337d1640897a62ce8168677bd8dd9025d8d93098596d4ee4a0781de0e1b86ccd0c50039b599458f636404590039a16404354192fcff3dc6e1b46cbd2f0d31b627c7dd4104ba1710a4ca3152dd393252cf815c190039b095640a4ca3e53227d4e8d49f000ed905320039a1f8e89cc1511b5041000e6f1b8307e3a31905106594ff0039a1e8771d2f06d8162046e064190039ae6c2e0cdf4d3d645c40e1d20e1b86c8a9b6bc07d095afbe08318f4d6485d3dc003a8e948e3e354003292d2879e3e2413140015e403d0a10039b8360c230821e9b61d8001d87a1ddac1d00057014ac1681181707d931645a7b5f40b8590039b108bf1e47826b4b67eee0b0331c07418a082a842,
  0x1185a1ba6d8308510800e68420f1db794440ec191845e5c89f56c9a58cd52fd9a0a43358016068c50dcf71f87f9c87cb96d20540d4651d9da79544190039b8c60b1b4f70039bb520e1b46e1b2316d87fb941503519476769e5513b800e69ed328464b67379dea1f87f17a721f2e53e63e904f2314000b0c5010d52fd9a27c351e89f000ff1b86cd31b6bd87d3dc9f411edba313050ed5e8293292d52d32924f827c00e6d7752e3c8dd003b400e6b9b314351e8ee51446ac015089695936b0a437db0b8db8a21b2711e34f598ea48d843b4c50039a0b833590223a2b09c8461e34f0998ebc4253b800e6ab2051683a2b007e72118781f714d3c2e31400065637a833119ec064000b0190d47a3140406400e6f4c2fc7a1b0a283b6e0df6c5ef6b1e800e6b9b315015144662c15088ee5a564dac370af6c2e36e2886d1b2711e2f4,
  0x50701186a82d940b85db31010039a3144611c63999f41f82e874f90039ae6e681f06d2020c24af86d02531400e699c1897599cab16035385ee0a4ab0039b2af8edd433dd21d2087dbcdb61b492830ab0039b590e15ad408d6362acf4928ab0039b0f43c0849a56d63670330a44c13560d8c0ed944208a1c0dc6d7be05d9f69084001fc821f5b686af7248420021c87480088000b02162588188210039b08844134497c1f16703512c04572ce086d53a07f1c61d9b4332174b8306e084001083527cc5010225b0a21bb4b0ac377bdf412c220019cb244c0ddf427c005b2ce27c33088e1088002087dd2eee0dc4c7d0c500218b5f700546e1aad5d2c850a62727c000b8337d164d2c4c12c2220999b54461c4859b4220039b1099c130627d1750ba1d20af3bd86d24a0c10800e6c04b395c09821b54e81fc718742e0cec67d34b,
  0xac00e68216c03e2d4b3771ea0e846d25ec01c2d58d390ac210039a0fc190b15e2b40e2d4bf1d007b6b490e9887745379c5f194ab9d30d1b4800b8762d400e687f1f88bcc3370b947c54ab001385005b958f419400e68b20f5912b53c86616670191fc4c1342101f490eaac6282b0395d08400e6ce458df30ac3e581397db4ad8c2d1b76581767da421000350b1393c02b06400e6b9b01805d74e4d78101948606421d11e576c04110d50ecab58c330a5010ddef162672007e868100039ae6c221fe668686d2031ac6667511010039a0c8ab40435d31570a4377b9f41745a99e661f8ab0039b5ef6bdb36e54e17dc06e1aad355c0023c7128a131b9530006d248a2248005154d03901649010016459433050e88747f2087d6cd4d00101039010039a176671fa661185a7b5f40b9450039ae6c5e3e47f2087d6ce179999f6d815,
  0xe6cb21d0bf832147946e1a85f110586db4b6bef0c4f4d0046307cc33a52848f3528e4052d3d930b62dcc6bf51c34279451baa84c70040054515a6e91a64c631800e6ced669db5e8f5276354a93a284ae2d8b742105bf522470c3a855630c0054916456a19dd144140090a482b8ae0002e64b4f07d7a274e94a123cd4a39014b4f65d2d8b7416fd470d09e51b452a207c0045d514569b41400e6cf58ea352dc9d2849d00105418573d4000ff4bab0e10ed9c1482b208b383e1517c703d044135e7659fb7a02e166db3d000e68f49cdfb1e44c0b9e83d000e6c821b8818405f876170b87082c820039ae6cb30d6cf8545f1c2732d7228d4f44aa3b90a482b8f40012b4d6428f8f42d4003a525c84b30034f2f135c8b2f3d4790039a1c472be2f00945f0039b1d4791acb20f83f0ec748319c83a07204890b9a97a1ed2385f14e74,
  0x1c71907c000d4190b1390a4e10fea9ad83b06400e6c0107c2a0d15dd8c0ed9449aa43f0f988629dc130010039b0e8b60ec49d14ca229e5208464b5ea2b2354fe4f910f21240048ce9264b6000a32b0f2904ac0003c2c99c0884c1088a001ed7b061208000fc3e670527ddecd9cb212c4d12422108490039a2cc3db3e15328701047286a7321c8914c25d36f005c075c2c842687a22892e8490021c8748910400e6b9b1503e4e4b385acf0d0321a8717b369c65744d4250039ae6d5e4e40e0a56301d76ab34b0e83b66af06405114a0207c2b2d6cf2cc5f1ab1907c000b15e4e40e0a4011043aab001000f4aa7450ed8fad9900940117449111e57c44b00400e68499cc46124002fe171c08a8405d0039a07ed38a34b1c03c176737b45a0b9f412400e6c811b8828307407c001f87f006108745f0b8497d04b18d45670010039a,
  0x37c45708070039b0409756803d5b57084010641e0a8345776303b6501ea90f83f785dc6284b00400e683a0ecb607eb6643450e40705963ad444ae1efd9c5808c4680c5e6703c1cf0399c7e01c00e6b9b2fcf71f87f9c8491f2d2b974a034538d63a4fd3a4365b1cc00e68230f1ec1787399c7e2021a08c00e6b9b2fcf71f87f9cb501247cb4b4a034538d63a4fd3a4365b1cc00e6cfb41e3414c00475199e676544490039b6705e7b34a2c84b1b442da60508c00e6c3e0fd9c149f77b3672c84d12c1f10a1c1b605da41f0039ae6c1f03a157b2cf0dc7012e03b6c251e4bcbc0724d416be2358e9974e90d8d01f0039ab1e0201c256a81f0039ae6c084e55e087860a40ee216301d76ab34b3843a0ecb60e59066af00f852808530781f07800e6b9b1b881e56f1e4c1e5eb7b08f7c6577ee337fe2a0b6787307800e6cb5b3c6a,
  0xb66cf22472898180039be1b87e2389e2dac6786ae3395994190039b4e55ee180ee2389e2dac6786ae33959940e0039ae6c05d775ed7f6166de576c43db444db36b055630cc2958363d97667bdd10dc46079ea178619c8841fb05054000b0150d57b0dc29058150039ae6c1503b87d8d64e1b650cf66da1d1067691181e21085852de1a8706da6c438150039bbfb055346e1b1b606400e6c150582e065d1d184607884216148306a1c9b68747505400e685d9cc1e0039ae6c58765d818c679ca70238846b0190039b769ef75c5a05800e6f860a57ae237be277c6b19edf4711ab0105400e6d5a01805d755bd782cd7f610400701c00e6ddb77c4b131de61b86e1c100039b0436bdb36d37c071bde57c77d0d42e12c4cdf15cdec17bab89e23867bc4ebb90e1d70683ed51c085890070039b5a37b0577c5a77d0b9d77484404000,
  0xcc150039ae6f8609c28573870980200e0a84a2e1a8299ae711b862d2c3c76d8b6344600800e68e80da6b8552900c00e68860f83f6259d140466518d12c1800b0c9c48e00c020039ae6c4d054030096968e394010a8de36a20bd0080000802001233a9248f8180039b4a60f6946a2460a00c00e6b9b1400300836c3e120a470591fbbc80f1563b8d8ae4a8020039ae6e0a0d8030a74b7ec933cef21540300003258f3d1c030039801f99057501c890844150039a00836c4f0f848901c126d3c2405400e6b9b00a20854010bc6bd2c330e34925acd03e3b8da3d2dc02001291c60f01c00e689668e22d2616cb17739d080e2cd00c00e6b9b02375e3f74e4401e4b9401c0400f5606757d60150395d0b02dd8f65d99d1061e576f4510c467a85e186709c87e00400e6b9b148561515d62199671ea37c4706069db270bbf6b2107e,
  0xdb818dc0f3008000541a76ddf7784b05400e681a3a02e0d1e5184629c81a0018d62c460d000e6b9b0603c0b9ee0be128286a1b86d9c6f31882e0039ae6c4b12b73018057c4589c85e0ab181b46ebcc2e000f64f9490a800e6a6bc1c2d06910d107b06800e6c180f318394f65a532524334aabd06800e68860f83f00589674501198d0602a650170bdf87d44d130150b62d8821e0cc83d2eca1ac1ab3af11c026bc8150009e0b0173d8285a5325244c4aa00af43305c00e6e398c8fd0b000e6b9b12c28dcc2a056320042f0b42c4ef2dc49fc4ea378d8bd42e87d38900a8001a86cb382d0039ae6f0ecb433b29fb42d3a8d82c000235702a0039a3d9a34c9495a49c4ab277ec330a000e6e328e52e2c0f8928230039bb29fb03e368ed2a2b8210039ae6c330e349b340f8ee3d8d8b707c00e6b9bc60e53d9694c9492712ac9dfb,
  0x1f1a71e0778306ed2c335a5a38ca392c0f88da4a2903f0039a0e033b930f7c8050cc00e68159ac87221b91c48f8443d000860f83d568156775c21c8815008bcef52322484472695b91ac26de89ede02f0de0101c00e6b9be18275738709807d10344a4781dc3e9ac036c1e51f47c83029110611bb4bb9f4fc4c390ed233a9288fa42914a500c00e6c35428f80b94852c3a091698dd000ec00e6b41d089543f3b0e80049b50090390039b8ee39408350039b795db90a364a82e0014b52342d051105000e683c0602e00c071f47c69dae1dc784a475d2ef30a70fc3b49184057c4385a7503b4070039a053730180588ee9d3ce80c73015d08014003e14a96339420310039a9ac154a40721da501c002183e1419d0545421c36652f512c8cc4c2e002158847705400e6b9b008150c0310c969c29f2c3b6b1443f1482ddb189635fc,
  0x25c9a02406d7413d7802ddf97de75fd84260c0320a77a09c2d888040039ae6e2dc002d0a40001c26de82705487695b81ac260010e1f1b809c00e6c03c002d09800e6c07ddddf1706873d87e1b8701c00e6c4710f7774c5c1a1cf65386e1c070039a9c2711984577c030039a338e4008030c032c39ff0b778de8020039a00ea80f007626ac77c6212de009c29279f225b07098e81f61b1e0770cd69d40ed00c00e6c030fc3b0d3440f8621e07766d10794e81f07d18444130381342f7d44a1193d592320dcf65252100c00c574e0e44d0039abc98c0984c0039b8d82e4e94e3da4312800e6d024f63211800e691344b3cd00e60e400e6c9ed1313830261b34f0e4380e00048cea4c83b0039b0ed640e16968ced8ca394dd0a3e2550e000e683c0600101c3f0bdf07b84412df40df4b80778de82d1ba6b0fc00e6c9e0983d3a07d,
  0xe68a74228802400e6f183942a660060039ae6c04
]

private def stream0 : List Nat :=
  List.flatten [stream0_0, stream0_1]

private def exports0 : List (Nat × (Nat × Nat)) := [
  (455, 0xc00000000000000000000005c0, 0x5000000),
  (925, 0x100000000000000a00000, 0x101000000000000000000000),
  (924, 0x100000000000080e00000, 0x201000000000000008000000),
  (140, 0x800000000000948, 0x8000000000000000),
  (432, 0x100000000000000c00000, 0xa00000000000000000000000),
  (762, 0x800000000000948, 0x48000000000000000000000000),
  (928, 0x100000000000000c00000, 0x800800000000000000000000),
  (445, 0x808000000000000000000000938, 0x0),
  (201, 0x800100000000000090b00000, 0x0),
  (190, 0xc40, 0x4004000000000000),
  (203, 0x8490c00000000000000000e22, 0x80000000000000000047000000),
  (195, 0x8490c00000000000000002ee2, 0x5000000),
  (221, 0x80000000000000000000420dc2, 0x8000000000088000005000000),
  (281, 0x180500000, 0x100000000000000000000200000000000),
  (209, 0x400000000000080240000, 0x400200000000000000000000),
  (210, 0x400000000000082840000, 0x900000000000000000000),
  (226, 0x20400000000000082840000, 0x200000000000000000000),
  (202, 0x440000000000000000000000c42, 0x80000000000000000000000000),
  (206, 0xc60, 0x400000000000000000004c000000),
  (204, 0x4800000000000000000000006c0, 0x8000000000000000000000000),
  (218, 0x401040180680, 0x8800000000000000000000),
  (220, 0x400000000000000000000002e42, 0x80000000000082000000000000),
  (217, 0x4800000000000000000000006e0, 0x0),
  (240, 0x100000000000000a00000, 0x500800000000000000000000),
  (12, 0x4000000000082000000c2802ee0, 0x82000000000000),
  (214, 0x4800000000000000000000004e0, 0x60000000000000),
  (191, 0x400100000000000060900000, 0x0),
  (192, 0x100000000000060da0000, 0x800000000000000000000000),
  (193, 0x80184010, 0x1c000003),
  (199, 0x400000084118c, 0x0),
  (208, 0x840000000000000000000000d50, 0x0),
  (211, 0x4000d000d0, 0x100000000000),
  (215, 0x100000000000000a00000, 0x800200000000000000000022),
  (288, 0x18000000000000401a0000, 0x2000000000000000000000),
  (285, 0x12000000000000005a0000, 0x800000000000000000000000),
  (286, 0x400009004018c, 0x0),
  (200, 0x800100000000000080300000, 0x30),
  (216, 0x42180000, 0x1400000000004400000000),
  (223, 0x100000000000020a00000, 0x1000000000000000000030),
  (321, 0x4100000000000010f00000, 0x0),
  (328, 0x29000000000000202c0000, 0x4000000000000000000000),
  (99, 0x480868086, 0x0),
  (110, 0x1a0a00000, 0x2000000000000000000000000000000000),
  (333, 0xc002e0000, 0x2200000000000000000000),
  (334, 0x280808, 0x22000010),
  (331, 0x80908, 0x22000000),
  (335, 0xc000e0908, 0x100000000),
  (306, 0x43804080, 0x1),
  (90, 0xc000000000000012e0000, 0x0),
  (95, 0x900000000000009e80000, 0x200000000000000000060),
  (340, 0x4000400, 0x40000000000000000000044004400000000),
  (343, 0x400c400000, 0x500000000),
  (304, 0x8100000000000000e00480, 0x80000040),
  (400, 0x0, 0x400000000000000000040400000000),
  (410, 0xc012e0000, 0x0),
  (431, 0xc012e0000, 0x0),
  (426, 0x9380808, 0x0),
  (339, 0x2a40080, 0x441),
  (299, 0x2500000000000080ac0000, 0x0),
  (442, 0x10421a4c28, 0x400000000000000000000400000000),
  (444, 0x1002120000, 0x80900000000),
  (446, 0x1100500000, 0x40000000000000000000000000000000000),
  (448, 0x11000000000000805a0000, 0x8000000000000000000000),
  (449, 0x80108280000, 0x2008000000000000000000000000000000),
  (450, 0x80809380000, 0x0),
  (452, 0x8100000000000000e00000, 0x60),
  (71, 0x88ac00a0, 0x41),
  (279, 0x88180810, 0x40),
  (310, 0x80808380000, 0x3000000000000000000000),
  (386, 0x10420000, 0x106200000000002000000000),
  (17, 0x8400440, 0x80000003),
  (251, 0x82c0028, 0x1),
  (387, 0x18000000000000081a0000, 0x100000000000000000000),
  (447, 0x100c00000, 0x840000000000000000000000000000000000),
  (325, 0x201a000a, 0x80),
  (344, 0x4200000000000000ca00000, 0x200000000000000000000000),
  (388, 0x4100c00000, 0x800000000000000000000000000000000000),
  (150, 0xe0008, 0x801),
  (222, 0x8100a00000, 0x2000000000000000000000000000000000),
  (258, 0x8100000000000040e00000, 0x0),
  (309, 0x8093e0000, 0x100000000),
  (235, 0x100000000000000a00000, 0x10000000000000000000b0),
  (147, 0x2160000, 0x1400000000010100000000),
  (167, 0x102e40000, 0x800000400000000000000000000000000000),
  (157, 0x30461002, 0x0),
  (213, 0xc60, 0x6000000000000500000000),
  (174, 0x6800000, 0x8800000000000900000000),
  (312, 0x201e000a, 0x0),
  (86, 0x300100000000000000000000, 0xa000000),
  (350, 0x803c801c, 0x8000202),
  (373, 0xe0908, 0x400000000000000000040100000000),
  (366, 0x40000000c40, 0x4400000000000500000000),
  (287, 0x4828e0908, 0x100000000),
  (375, 0x140828e0948, 0x100000000),
  (16, 0x12000000000000021a0000, 0x4000000000000000000000),
  (168, 0x44e004a, 0x1),
  (184, 0xc000c, 0x40100000000),
  (152, 0x6000000000000020e0000, 0x100000000000000000000),
  (162, 0x6000000000000100e0000, 0x8000000000000000000000),
  (151, 0x200000000000030ee0908, 0x800000000000004100000000000080000001),
  (10, 0xfe0800, 0x800000000000000000000000000008000081),
  (11, 0x4210842100000000000000000000000000000000000000, 0x1),
  (26, 0x100000000000000000000000000000000000001, 0x0),
  (153, 0x2060002, 0x801),
  (154, 0xfe0800, 0x8000001),
  (165, 0xc0000000c00, 0x800000000000000004000000000000),
  (172, 0x40000118c0000, 0x0),
  (177, 0xc00, 0x400000000000000004000500000000),
  (179, 0x4110c00000, 0x800000000),
  (78, 0x8fe0000, 0x1),
  (31, 0x10400000, 0x800000000104900000000),
  (219, 0x90001c08810, 0x200400000000),
  (63, 0x40000000602, 0x10100000000),
  (225, 0x420020284e50, 0x1004000000000000),
  (231, 0x680, 0x1008000000000000),
  (238, 0x200460000004600, 0x4000000000000),
  (253, 0x4880000868886, 0x0),
  (224, 0x4000c020c02, 0x100000000),
  (239, 0xd0e0c02, 0x100000000),
  (249, 0xc000c00, 0x800000000000000004000000000000),
  (27, 0x8ee080a, 0x100001),
  (35, 0x4000410000000000, 0x800000000000c1000000),
  (293, 0x80009800980000000000, 0x1800),
  (274, 0x10003000310000000000, 0x2100),
  (269, 0x0, 0x10000000000000000408000000000000),
  (138, 0x10000000b0000000b1000000, 0x0),
  (228, 0x1000000410000206c0000, 0x68),
  (149, 0x10e0000, 0x100000000000500000009),
  (242, 0x100000061000000600000, 0x6000000000),
  (176, 0x100000028000030ec0000, 0x68),
  (294, 0x100100000000000090400000, 0xa000000),
  (303, 0x4800480, 0x8008000000000000),
  (7, 0xee0002, 0x1),
  (9, 0x100000071000000200000, 0x7000000000),
  (14, 0x848000000000000, 0x200000000000004800002900),
  (28, 0x821882020a00000, 0x0),
  (53, 0x4210, 0x1020000000000000),
  (315, 0x10e0c02, 0x150000000),
  (79, 0x40000000680, 0x100800000000),
  (189, 0x90009080000, 0x800000000000000000c000100000000),
  (205, 0x60006, 0x80100000000),
  (227, 0x602, 0x10100000000),
  (84, 0x808000000000000, 0x100000000000000000909),
  (296, 0x30204210, 0x804000000000000),
  (320, 0x40000000000000000000000e0008a40684, 0x901000001),
  (322, 0x8080000282a0000, 0x4000014000000),
  (353, 0x80000282a0000, 0x4000014000000),
  (234, 0x808090430060e42, 0x400000000000000000000000000000004000101000008),
  (271, 0x4008010c002e0000, 0x0),
  (352, 0x40080100002e0000, 0x40100000000),
  (358, 0x80400282a0c02, 0x4000110000000),
  (357, 0x8100000000000040a00000, 0x4020),
  (186, 0x8180000200a0000, 0x8000000000009a00000000),
  (267, 0x400c090028ac0004, 0x22000415000809),
  (362, 0x100100001004000010040000, 0xa002004),
  (364, 0xc0000000c0000, 0x10000000000000000000d),
  (307, 0x1000000c0000000000000, 0x80080000000000480a001008),
  (365, 0x40000000c0000000000000, 0x800200000000000000000000),
  (302, 0x10000400c8600b01e4600, 0x80000000002200480a001008),
  (368, 0x4a00400, 0x5008),
  (370, 0x40004a00000, 0x101000000000),
  (371, 0x80000001c0000001c0000, 0x1400000000),
  (187, 0x80000400c0000400c0000, 0x4004),
  (133, 0x600, 0x8000000000000000008000900000000),
  (159, 0x100001021000010200000, 0x1020),
  (169, 0x60000000600, 0xd000000000000),
  (372, 0x60000000600, 0x1008000000000000),
  (361, 0xc08002c0440, 0x4020100000005),
  (97, 0x820280000, 0x24000000000),
  (369, 0x94000000000, 0x2004000000000000),
  (374, 0x200100000000000020200000, 0xa001020),
  (161, 0x2001000020200000, 0x4000000000000000000000000000000000),
  (183, 0x80808380000, 0x8000000000000000000888),
  (115, 0x850, 0x2004000000000000),
  (117, 0x10010000b0000c40, 0xc000000000000),
  (160, 0x100300000000000010060000, 0xa002004),
  (212, 0xe0000, 0x10000000000030000000d),
  (254, 0x100002001000030820602, 0x8000000000008),
  (259, 0xc000410080000600, 0x1008000200000008),
  (305, 0xa000000000000201e0000, 0x0),
  (88, 0x100000000000060a00000, 0x208000004020),
  (121, 0x80028200c40, 0x4002110000001),
  (236, 0x1000000000000b0200000, 0xa0000a001020),
  (237, 0x60001144e2822e62, 0xc000015000008),
  (246, 0x4080000042800000, 0x8000000000000),
  (158, 0x4c0828080c40, 0x410000000),
  (33, 0x8004000092040000, 0x8000000000000),
  (65, 0x4240002842c40, 0x8008000000000000),
  (196, 0x80048a0430000840, 0x8000000002000),
  (248, 0x80044a0c300c0840, 0x8004200402000),
  (324, 0x4410c300c0000, 0x8041200400000),
  (332, 0x4000030062642, 0x8000001000008),
  (145, 0x20200000, 0x4000000000000000000a08000000000000),
  (338, 0x24220000, 0x4000000000000000000888000000000000),
  (256, 0x100000004010492840000, 0x8000000000000),
  (100, 0x212e0000, 0x100000000000102800002004),
  (170, 0x100000006000400031000000, 0x88010000400000),
  (42, 0x800030240c58, 0x400000000000000404000b00400000),
  (94, 0x890000000800, 0x82000000002000),
  (120, 0x408c4000408c0000, 0x8800000004),
  (178, 0xc0000000c0000, 0x100000000000900000005),
  (180, 0x200e0000, 0x8000000000008a00002004),
  (244, 0x100000000000000000000, 0x800000000000000a003080),
  (156, 0x100000000000050a60000, 0xa003084),
  (173, 0x2002000000000000240a0000, 0x100000000000000000000000),
  (36, 0xc0000009e000a, 0x200000000000000000800009900000005),
  (64, 0x8004000092040000, 0x20000000000000),
  (129, 0x800492040000, 0x2000000000),
  (137, 0x80092842c40, 0x400000000000000008000500000000),
  (171, 0x2000000000000101e0000, 0x808000000000000000000014),
  (181, 0x20e0000, 0x100000000000300000005),
  (72, 0x114400000000, 0x400000000000044000015000000),
  (82, 0x100000000000080100000, 0x8000000000000000008090),
  (15, 0xa200e0042, 0x1),
  (21, 0x400960980000, 0x0),
  (29, 0x80418010a60c40, 0x0),
  (13, 0x400001200e084a, 0x800000000000000000000000000000000000000000005),
  (24, 0x40000100000842, 0x800000000000000000000000000000000000000100001),
  (0, 0xae0002, 0x1),
  (23, 0xe0000, 0x100000000000700000009),
  (30, 0x100000848610030204000, 0x4884000800),
  (32, 0x1000008482400342a0400, 0x4a00000900),
  (34, 0x41000000000000107c0000, 0x1400001008),
  (39, 0x1000000082400203e8004, 0x4000000000000200000048),
  (44, 0x60006, 0x801000000000000),
  (43, 0x4100000000000010500000, 0x1010),
  (22, 0x1000000081500307e8406, 0x600000058),
  (41, 0x1000000000000202c0000, 0x4000000000006000000048),
  (51, 0x20400008284, 0x200000000),
  (25, 0x400908207e8686, 0x300800049),
  (20, 0x280000202c0000, 0x40000000000000),
  (48, 0x6000000061080000, 0x100000000000500000003108),
  (4, 0x100006000000071084000, 0x10000a001148),
  (19, 0x80080008a00000000000000, 0x200000000000a2000a000000),
  (45, 0x200900000000000c202e0000, 0x0),
  (52, 0x100100000000000030400000, 0x2040),
  (57, 0x8a0080009a00110000000000, 0x3000000),
  (60, 0x80908202e4280, 0x40000000000000),
  (50, 0x100007000090830084000, 0x86001048),
  (58, 0x201e0000, 0x100000000000300000009),
  (56, 0x7000710000000000, 0x50002100),
  (69, 0x100000000000000500000, 0x200000000000201000002040),
  (75, 0x4000510400000104, 0x800),
  (76, 0x7000710020000000, 0x10000100),
  (1, 0x6e8686, 0x8000000000040008000000000000000000000102800849),
  (2, 0x8c00148200a0000, 0x0),
  (6, 0x9206a8202, 0x40000000000000000000000010000000001),
  (38, 0x80000000000680, 0x10000000000000000048000000000000),
  (37, 0x800049206e8686, 0xc0010000000000000000000000000000001),
  (40, 0x40004109460006, 0x0),
  (3, 0x6e0082, 0x8000000000040000000000000000000000000000800841),
  (5, 0x1000000418800206c8800, 0x4000000048),
  (8, 0x4000000840000000000000, 0x200400000000000000002100)
]

private def stream1_0 : List Nat := [
  0x8b70c4ed45b0001ec3f07935683c3ec74000eee2db283cc3dde89468e4001dd45c4e30aa2e00008c110ed45e000ee9dda656bf00c1c20a0fa1f17c9c808a238ed1e65f6134279a78b8001dd42609011e0a1a631413c274318b09c93889f13828ce4c580011ca2c0790f683e2c000774eed7db5f5f22881c07a7d483d0e21b05a0f16240f8448c91a8c08b0001dd96300c015b98126e915dc7bb7722dd5bb46f8ae001dd3bb82b05a2bc588b31718cc74564d622f0891140ad0641b80715c000458e87795a85405a7763a000774eee2dc548bcc6606b2805a6787bbd12da4d081a3f8e80021545b5651762e000776154f91de8a91719445b000ee9dd9644cad7d38c0307d0a90507d5f21155945d8b0001ddc2609011e0a1a631413e2ec548af1659440d1eef44cf1344788fc5b457000ee9d98055f2d7cb22f34e20fa390557d41ea3a21c0780b62c45b8aeaf62b800776b18fe4648b83e1984734688fc9a474,
  0x3bc7682a0450aa7755a98a73e0ac16ba02ca788f9c0e6b8c54ce06b1162321a99e3786cc2081c10a21e3099c0011622cb92812e4022bd88b80e0158403e27bc268543eaf60003bb2cb1704588c8066cd060868b8001dd9e76b07984308709b0b507386812e10b9382812001dd8457b05b1af03e7d51704588c1206cd060867b0001dd45f8cc25c0f26633c1362e0001162317c45b000ee9ddb5f4ca0fa0188c116fa97d9b30a413c438864181f57c8453ce79a2e86b854c8c54c3525c3aa3413247e8f016a4116d160003ba23a465a127c1522a4004352e50d4003bb84c12023c5f34c6284b09709f1762a2f65f026d13a13102724d881c0f4210b932b0825b6029030848ddf50f8220a65490c18ae001ddc5701e038019672da015b98126e9035c7bb76eb1b58346c8e9034003ba82d1622f45c8e916cc1b193bc768168543bf034003ba77610e18c5b01d035943193063dde882d8664d1e919e08a60c00472,
  0x812000238485886982ea08001034ce1632ce038ce000776048030056e6dd0ce36c01e039b696d410eddbac6d6ecdba37475338001ddbd88bd05a3347211900cf39da3cc0b41e04d8630263a20d4101004bb624100018841b10f1d4003ba776768f335f4cb0241c08b11900c432e55c2bedb0c0f1f118e199572688d6048007fd0263a46672423201b908d80e0158403e67d81e05458eb28ef0528e4001dd3bb41a8781e46c00083d0d882100258e4c57000ee9afa6507023201a2043c0f20480084c12023c5f34c2584b85d392be04089b426f6000164338e3ddbb75722dda3799c000ee9ddc5782d054ce3d881279e2eb583cd0aa1588709a1ad3308b11900e2e45941d0b50604070c0e1c21827046700035f5f60f88d3232cb1619e8f847f18c9745c000548abb538b0001dd11a23cd008d00008b0262cc5c0700ad629f13de100268543eb024003ba776d7d32af907022c464030fa6cd06086812001dd3bb,
  0x116232019b363a21843c614181ea1435e0d6104ceb630e213cef0b3000eea1321c10c21dc8390000ee916b19806c550e05b0b4120c905681c1560209813e89619417594d842088581e4347c29a536a605fc17000eea08c6421a3e14d29b47e2be190007745b608c641f112086a9a5362be0b800774eee29832066e0dae3fd7d4e08130b310e219c81e762b0382288c8070c83eb1d850d7835c6733ad8c3884f3bc2cc003ba84c12023a27427050c51a663a8022e84f7aee402b041725011b187a130204df390000ee9ddb194568b44989c80705d12a650b61202398a3246982b41e8088d84c0f72722cd9a23c81e2bc86a9a1660009a93d83ccb93508183c001dd3bb46c3dc9cb344782bd4d10d1671911c16d0822cc0000600658e3a80077411c2441434c6282e84e58ed7c093e47a60540b35d5e827de98007bedf2390007770242384834c6282e84e3f2d7dbec746fc81206800777178f7b5f6fb1d1bf204,
  0x21a3e07ea9b47cf4457a9b000ee80335c438c544308709089c208407d4800f631d04d0382b055808d844fa2581e4347c29b66a421ad80059ad6d4d3908a20c81e02d8210aa2ac682d100e308380807bcf88693ea15432190534001ddbeb7d48280b45a0fa1f0b92f608a798a32357a23e6308007749944126683615a2a800774c54f9c0307c8b5c8000774eec2d4260b61220a18a7200c819b836b88b4f621c7d4e0a070560aa09a0209813ec716504181e4347c29a180a604209337ca68003bb595045f623b21a3e063a9a594001dd4537200b41e4682d105c1c0408327f4fca1b0d30c83fa27444d884a1b002a5c87c909224a71c80007768c91a940864001dd3ea02d1689e3d1866310a30af6b4a703fc17000ee90e390071065c8000774fa8c531d3d809a2a0560ab0104c09f4488962a88581e4347c29a536a605fb90000ee9ddb8c024e3859bb476d1c419033706d71f538204d05dc81f33cec5607045,
  0x1329cd360690aab285a8007745b408023032648cdc180a89c62b010000eec5996a534a6e288e10640f016c682d0324f79f18642e9181404683f8a28b56c29104d89a10c3e4d98b30002ea19bd12682e8003bb07cde00340f2ca3f47c45a04c059193ce7a2f8e332b76b4324633cd8062304584512e8343ec74234d489092268c324003ba776d70f3b153e703822c0311822c1f31d43c5944308704c831ad87d8e90a02086b8185447c14e706e08ce84f6c608d7d13a2129e870a796805588f1226a4384003486a64793d00048aa9c9d13b47e9e45a3486a64789d0001ba3853d2792449e4002a76904789135254e001ddbd68a314e151f23424e82794e47e8d1b18af18ea9da40da2444615214e00037470aa74f248953800774eedb12e68c08e59b9086b6001ddc2608e120d318a82813dad8320780b60845f8d05a1da09712ced94d838081065112273622514d800774fa81345a392bdddc04d7727f62cc0f,
  0x770040000bf274c902ab231922144f43342470c9a8830f4a49480b07a2514000bf314220518994e69b1120c9866ccc9a0bf0002fd120985ec7243d3b87722fc003ba10b0ac64856866cc97b8986662c05fa9c17e001dd037078d78b691e436d616587f6c41342b2be4e4bc00ac1223c001dd0880f4d8913bb9856ee02b1c28ba08c8f000774eedae11e8a2f6d8a9f308b00c1f21e28a21870a0c6bc1f4708007764ea150550ac69a141f57720dddc20d386244a2800774eee15a714188683c93a000ee9ddc2608e120c521c34d0502791e10c21e2fa2712c0dd7b07a7730b5dc1c904c5941c0403fa5b5c30237085c9c111e000ee9dd91e44a2262c88a85a84d0708006e70cfe88409ae19c23822e408cb6b618321918ea6813e478003ba07c628f631d2cb038130b50201048f09f114270e491e000ee938856808261120c910af599a33315e2fd1fa98172478003bb1f08e87cc206c627864800774898440a3,
  0x56e001dd3bb29c11c244143146982e91e3dc7f62a04d516c9139055646278e19c2144bdc5045605a7e6190ba8430cc7c239540331538001cabd97b8a15160004f898446394003ba7760f8b282602053a28a9a806a2e1f2206b0b2c1e0456bc1f5060e58549c45008010472408000774699dc84f770708d8819046280cd8e50c7028728007764ea1529834ea6c2788811470cd491a7701fddc87c850d157c0451caa28f70674d26684a3a002ce7ce046886718de911146aa2c000f81f2cf94500077445c8ea8b51439472800776d897b8370f88354d80011c244e1a9a0001a42b1e6530001dd3bb4cb1d0a721b5961fc401c91402610614e000eec4488a44884d06080130724a7000774eec23c26090628d341409e478f745402086d6587f5305393902d8448d51d232180040003ba1307257b89c0ac9c54c000774515390550acc8d7baf5141158a70001310497b81609aaf8a280077451416b5e0201e8e13b9,
  0xee9dda234421fc52b223f2206190ba8430cc9e8f953c5c866100468294003ba7761381f03707889cb6b2110a252088190468d11d9b43365009a14621e31de6a4253e4f45c0cf18ad6855115550a98528a714cd08541602c2498ac8d0554294002ac55a4989300055cabcac961000584b015e552580002ad55c4995700069ad39a60aa1540008b919698d68003bb1cabd84a8a14428884e47406ec98fc9fd2830c9480ba57c001dd2be23c9c8809f93fa6a8e2c3209a2e9ad474100a421093d866404002236441fc40b628421021996d17d0452135a000eea28a653e21353308a104b2d99800774120c51a68291a02791e4e47f4fc84d8642e880c74522ee47c3b886708480800202c88418a2352404003ba776bd5b10402db04411a342e4404802a02020002418a34d0514584f23c134feabe000ee8b282654ea6a01c268a27c426abe0d61a1392a7000adcd38630c813cfab2406eaf8003bb3de669cfba0,
  0x768014d0bb609e2b8b2b2404c0dc1e3626bc21c3e9b1772ee0608007760ae341ef0c87d4200372dad8e191111f28d21993415c001dd08c7662a2288ae08aba043af704c594159ef0c429d7a0a7000ee9ddaf60faee5d93b83630ae02088108830132680c41917a46a15c001dd048829098239a68be13c4b0975ec294268b807c594133d8392ee1dcc590f44696588168a8806e91d510a25a08ae14a000fd9fd0782e0003ba776e35d63737f4bddc63ae6e8098081655e8ec01583e14a2e23a3b97706c6158848d49a0320a5000884422cb36225040a276440dc5c0007651643d2216b06c42a8948d4294003ba7760415382b14aa6a01c268a27c4f7c6809a18939068150190279f50800dcb6b638644447ca348664d008000320698228a8000190279f55fa1001196d14e001dd33309011cc51a682813e342be2029c8131aa38a294fe9fb0782940004d14b1d0400a6278519e88a5000a454813d194305248a6,
  0x6a4548a8a3914a000909162449f462800776b999fa31222cf91a8c0180001ddbb9418ee0431b1182001dd3bb1828810688710c1f62caf75ead888d42a18a1acf345408a685af04f05ad8d3ca8a6910cc911181b44d5520b01688d45a000774c91918713421146292e1d44c4990ee47ed46310ad156d086280086a9e5454588c631400037078d88438976b0b462a04584ed783e8c1000ee9ddb333e222c4604d14e1ac340c108a978438868d23153a0d0204830b2b230fb1641336206e4381691567ccf0868a700055caa33b22a001dda3a678434878007771a0f785486455d1cc631f0438003bb0571aa341ef21d0c89b9542af0cd212341f2100b936247640881000776e35d58dd06e0f10738c8a2d88b6c592024dcaa157484438003bb2028d0a910e8ca404003bb28ef8a32a3121e404001172324753e0dd00033c11afd5740981bb621a00016796d1000f1910cf00013c571656480981bb6218a001dd88b,
  0x5961562a0b3646c90648816604e45a42c172a7c800cc46a2d0003bb33c5c81196d05b0cc9a42146a2d0000370784785381e596b44b69080fe2b8880f866c2cc003ba08c691502972722b8003bb07c8d11ca3b18e29c0035f8b2296018a366707023c053482a01685b8d0af852800776294f8b3309aa68538456b10d044a0c14a001ddc053480f21520d15013c570a700012023c053482a01683c0b6ee6341fd3f2ee2190a6174294003bb008fe9f3c156e6dd059b8d7580c1c63ae8a6ed1db0e1020ec052ab28a21142398a020001dd8a580717c4909612f0705383e2ca098a73d88247260a047740ee0542f628ae7ddc84f0791a10907a3dc2058bc241f23e11d0a5000eed99c1408e2a0278b809aa2c13165056889108370811d0b6b88764e18d1b84046e08b90a7000eec528a707c5941314e11822c5a05209aa60f91e60a9150229a11821f63a1c85ecd788d26e4d42501683c12ec91b1a8a8664d8600c5,
  0x7710c8530ba1740020a8a5565144228473142c0003ba14a0f8b28b021b00c6d26514699a0e298348294003ba77611c240da349050d305b3dc1562a0562000b4810bf784078b90236c30b8428c96643f47da3a5384486d000774708e209c21a00070acb436d843f89213032612268204001dd16d6bc3843d3b97707080c8238045c80f100000b2d0dc441306c4708007760dc1e35e12a2851122773ee80dd42e13a280d88da000eec580cc08a799ac04d2742ce1529a151174278d02da0f10687d8e87185800077408ce11c48882750d0d0000eecd242a5306985984f5342d11020d850330003bb7560dc1e1f52dad78320550fa7c21da0c73f0b9d00b4000eea2aa6641ef0859800774eec2441408f098d21a60b62d1063b9770708e18b33dc8362a0a21922e4b682d8664d5482927a22c05800008c08c0c9a42e50ba163303624e6398a01720002783c2da08c0c99285d150598b3000ee9ddc745f2bcc3d25e,
  0x9011e0a1a434c16c623fe785068f707b1120dd070c4000ee90da0f130264490c44be7b84083707872453c252da4207a93d52c310000550ac83d341923742703c8b727a5059828c7de310002925203105b93c4882dc003bb0c6e800cb9f2dad8564424078324c900077499451c1c4cc6914c161000eec8c8cc08a7982691e2b2a690620d2a20f21716d01a4640007d8e8718ac8007750fa1ea5e01a1acccc3c2a2001dd25a4ccf088f0001662cc003bb08e1220a426348699b005b232ffa0d4741128308c800774eec21a5e4221559191905a0f064b246610cc40bef26aa7a108af46a464003bb2da7f20f8f86603d51a4482684640035f8e82ea0189c14670e0e095348b1416a128aa11c2d9a657c438003ba7762e8f88da08a4090608913a96989a5c5350f83584f8762e8003ba0570d0f7a5e0c4408003bb09a131629a41660b41e068806a68f79a641a190201f51b40002384858a6981683c0baee4fc9fd,
  0x164001dd8480880a4193eb2d2590b635d8d0035b603c13e5b9b6ac43f07b57cbfe12b0907c0f9474330003ba77700e133746e6fac1502963a2d0003bb3242cc663a4348e94cf04d0d0368d34292b2a688704f41a828188b43e82cc0002a0660d0fb9f50c8438003ba4cc995e108241e368003ba776114f38290645922716c2d20f1bcb7b19900d8811e4caf08290771131d0f720e080330003bb1985654d32d40c835bf0406fa7bcf80380a4f24c3b63224330003ba776c4132bc21131d20da0c41c0d06600077714dda3b62a26914c42a1670a4aca9a1987ccfa1a30705b106841166001dd8cc4140e0f88da1980006602b070fae3410e198001dd9f37207d01f03741a68c003bb08a798f384d23c5654d40334640906a0a4180f0b680d85d0f4a89932a200081038204001dd9642c6d61b9b7416082a1a03e346000ed1de08a154d2192000118221193b45840004808e6288c8007770c48703e23243601961,
  0x6c0158d436214e4205711066ca845d8b9000eecda1ee0aa158fe0af7fc1ea1736d418db08016515e001dd3bb35083e220e1384c8db00b983f11c578bd278a78842344844d057800774eed983ef1eaa791a23f15e2bc000b92c63245c80025e4c1981a800025470c473506ea230b70f2384003c2144285101b4000ee9dd8430560e1f5b5f58adce34474080dd1dcc26771064e1a1c21c2e85d000774eedc1ba4168e09d319e09a33015033068facb22c36bab08fb9698d0db03200d6dad845035f5f20e0da03c438c79e10cc000b10f6bfe3466d0511b4000f24890f66626d0003bb6fc818d50004451144a1a300025450a2221c001dd90e0520c8663eb2c85b1b04686d80f1b6ac4896c90fc3fe2a283d98433102fbc9c421464330003bb1f03e51d151000eedbf2054140c49c800774eec2735c3d887003bc27fc899b68316d8b34b1c0e1651d03d2f921c001ddb287544e4a313c7509151e135164a3547881,
  0x640a5f59a62d80482e83c5882e8003ba776e0dd1b154cae0814c744088284909312a6f85c800774eec15033068590b496c01ede4c3b7b070d7e0683c438898450b3000eee083b4338ed858000774eec5991908e1220a1a634817466453768ed85d0a5806a68aca0c63ac901e16d1a0bed7c0a014a001dd3bb14ad718ea1c3d8f09fe0550acdbd1336d15edb0b19642cb0385cba002ce7ccf0b0201168528008050b80f3612e408c5c800774af85f81e2e408ca8b616690b8428fb6642c0000370825a8578007762bdf5c686e6dd0580a56d8ff1b6b6f3dc0f16116a18829400164160385668b0000eed0da0f14a7b85c8e16d8db4624172d0294003bb188eb1d70c40004f0a33d1200000584172d0384000466ba7e16244a2d226040b6002c544cf3308670c9f7c211720002383c5845b4b52c56bc0dc528b901a294003bb73e0b5d02c22da5a962b5e15e0dc5cbc285c89c5780077486d0787f888384e1313,
  0x35046979c44200d100c8233623717dac988ea1c4d8e6230c8d13b4012a4586b9b55464407c2a2542a74658c4000ee9dd83c15e5b4b522775826dd72f876008dd92f38e82fc000da5302e4003bb0700ae0eb5f58afad07c748ae2001e0408aa6c513c460b70944dac71f2cb459800776e0c190292d8e08b21690780345983414a11c2435d3482682db613da154528007d6368c937209a294cf04562021c4322714a00059847090d74d209a0b6d84f6855166000c90da0a4134cf0450ee7b859800774eec52bad718eb1c70b0706e91c13a613d00c59a2d0540cc1a3eb2d2591b9b7901edd1bd98784d0241c09e000eec190291745a4b216c7d6de40783c024dec594094140d01c1871660003e87c390b84470b2000ee9dd8b317246423848175050cf1a63d8c650e05d0aaff9b6b6c2c7038090bf5f2bec3d3287542c87b94675084d9709e26aa344f0007771d044b28656d84818bf00028c50af914200023848,
  0x6ba13c3ebb2760eb9d616a0780b50320d1080f92fc3817e001dd3bb136e0c190292c8b39aeb822d25b1f5b6c8620341e36d45287d70bfe108f08429c8380d844006d5f2d7d798bf0700d21b0770ce7c04d8007762ccb728a8664dd1933e1fa2fc003ba3dd12cf38770ce798f8279788d20913421bc44da515a2be5793fbc669635459800774eec4db5c62a8708c847091051e108634c6911305d15f04c529ee4481542b3fe12c331b0b6d80807811b6c2e4078003ba77611c188343d8fa82abfe6c2db411b6c58eb10b1c5481e3e19a335210294003ba7762962fc5312c25e0e1a41722cc2d847828465aeaf617e7b82a8565ee31016beb8d032dd63ae760ec83d4746be46979b441983400f0e65f6680b909b200c8db0a27124034911165d4d02120d71f0a8c4d80004639db0b45136340002c859208c66000090118b596803d168cf100196001dd3bb2325b4b545380a7f1d639475ce4dd81a67641ea3a20f,
  0x10001dd3bb32426c5fc5308a798269021888351007d0f6f08431ab390d7d798086c712d9211a0d6d15a22f71ce020003ba85e13c0406e03208ccc8b25ca1888d3231900b48ab3e14858c544358b84c49935115a2ada1008000eec5224646a3a45200018c31c9a3536a5120568a41eaa951e0bd148001f5c6886455c9bbec8663e06400011ab90b682d0dcc08ae15b5004a8e6bc6252058b486e000f14ae928254a0c37000774eee1506e002020d32f76ba2a1b0b2364a03c8d00d046189a22e53264887343168032c6ba351905509b94d22c904b402d010000a413486032c003bb46a8d0640f55469107c0c8000eec1e0af2d85b4b51f5758311d73b0196688118195f66f0ccc7487a830428c4000ee84608b7650a97c474046bcc65800774eec370711ba688118193786643143d6c0f08428844e8d890d115100b888d353188548a393146831000190688370732786aa46066b54188001dd9a4854a60d32f6,
  0x8a67c9da06676c985db8843862b4003bb706e91c13a6168001dd3bb8e822844a2661084c578660e4200e99d03860c019b9f1088b5d009f5d22b4003bb75ae30083ac71cdcc0938f6e8e45ba8a46ec29636c74706e91c13a674e98e05a6c37c1cc4726e156001dd86a098184ee98873ee8052800776c19c90a40011d03d1bf13c000b196701c040003ba7765860b01013c021d6b8c758e38583837042908c8471741220a0b434cd710e05d10e219138343d880052bd7082020003ba7762918a9f33cf00c4584533c2ac1f31d43c1ac43428418290001646ba03c3406b3fe8001c04230e2ac003ba7760a41916c2c8fac1e00f02407932c741362684fa1341820820227148001670801047244d8001162317081e000ee9dd81e1162320180813611c24414169099aeb1d8a6dd01f02b6e6f700400077679c229a40ac7d057c134408343e87b5f226c003bb01011c24426348bd9ba07d6e6ec9f5bb005aeb9f9bac,
  0xde1e0131a715a001dd8ab15b00c5ebe76e6dd1bab7614b145bbc0b0a11d03e1c811cedd373b674eed05a453156001dd3bb17b14c62394768dd5c9bb66e8eddb99637d659c5f82b01a87a1720c0fa1f0e40bd000ee9ddb83168e09d38bd6eadd1b99637d659c5f82a01a8784f42e4182f4003bb14a651773738e8dd1bbb7617a001dd3bb15a2f4623756e8dccb1beb2ce2fdb639f01a871b6ba16dce89b81b56e31d056800776294f91e60e81982a9d3348664578577407c1cf8c4000eecb1beb05afcdd63ae75f149d88bf000eedc18b4704e9dd48ba0520c9f59692d8dcdbc83c6e8dedbab7c8a2740280bd000ee9dda1c13cf09d522633c2bc1a0650e6760e807773e93dd03a17442e8003ba776011fd3e76e6dd1ba8a58a2140568328a67c8e9bb40cc1c81e3b62da5a9dbbac75cebce102303266c56800774eed0e0ad10e2191321315e74c5a03374e595318268e8200e4a0c13e2b4003bb15a98dd38b4,
  0x76914cea3831680c819b8274e5cd8e96538018c1301939c6edcfba27422b4003ba7762b601b770fa1f0e43b776ced229b831680c818033704e9d169732d68784382610c7000c9bb2d0e89cfba115a001dd315064cce2983829c594130ad000eec558ad18ceb5c6010024eb1c737371ee4458374148e0c5a3758e8e09d39bf13c7043ea0f102310d736d6d82ac003bb18cdd5ba3732c659df58bf6d8035cfb6d742db9d137019700c66c537680addb0c876e318003ba776e0c5a02a43ce09d3b7113c334003ba36a8723a371196001dd40343cdc43d07c390320003bb14b1445e84e0a0e0c5a38274e3197608e4a31d03e9bf18c001dd3bb189145b685109cdb0ce96431a19419058438c584f3c210a93c630006dcdc18837113c310001e63e41605e800776011fd3e76e6dd1ba8a515b1442705117a748f305815a001ddb830660c0b5b8204c634d38580ea75c5e800776eb5c6012758e39c7c6d066754b2875,
  0x744dc065808000ee9ddb15172db1b6b6e6e0968ed3710f69942705123ceb5c600f01ceb1c71a72dae3c3a8763aa7d4200b9000ee9dd96406514dda3b61a0ede288b909c1453a3c241e86c3f8b90002e46d1a409a15cf30b9000eedd6b8c758e38ce0d0000eec6bc038a6e0c5a38274e370683756e8dccb1beb6d80a466b6d6e0db866800816ddcdfc741b8001dd3bb76900ddb3b7160341bab746e6fac0802b17ec742fc141ae001ddb766e8dccb18106d82fdb69e76dc340003778161f0e40b0000ee9dd8047cefe9b9b746eadd8568b08a2144270c806714dda3b676e9d0633770fa1f0e40ad0003184508241e318003bb2ca098d38750ec75c640000700ad11a210fe83d0988518c001dd3bb75ae30023e7758e380938f722290583150760ca37c5376eed1db0b0000eec3e87c390edddb3b43a914c3783206680058000774eec56bad718049d638e71ee44524594ca9c60187d0f8232371b376e21e15bb6,
  0xf6dc456800774eec0400501201c081672c6fac06b6c73edb5d08ad7442fdb72d66b8dc07c2da1d20aded0cd7062d1c13a737c020003bb76eed9da4537062d01538274e335fe9bf6e21ec7c000774eed6d1c2056ebc4608b19aeb9d60e92d6bc80e85c1ce770cf04c1d2001dd8650e617ceaa690b43a4003bb0b81c0eb8e7000ee9f70ad09210e2898956ad5c2d82f05ab586697c172770ed85c5e423447080196b750f07803b0b9e10e633a34095c420606149428650235056800796f01df0e60004a0aebc01c200180304248378003ba5bc44126a4e29e35c003ba818cdd9e8af29ec9468000774eec3e89041887a170cd000eec4088d1010ed7c87a85c83065800774168230550acff8f2a1e0b823c5088d4ec2e4003ba776fb9ae02905b14df9ab56bc0add604475c690cb2f30b62ae21acc422240568007742003cbb2384ec055800776020558ad19a2e5bab746e658cb3beb020db006b9f17edb5d0b6e,
  0x7062d1c1010008085fd165066020003ba776088083ad02404409bac17f058b0bea0660d0151642d25b007b7919adec748da6c47d5619f43e01b41e0640a8df47c25a4ca228080007740798c27111d1d0d50f8000778ee9da0a83a40004d0a46806d00009011c8cac333c134668007760885fc162c23346d3e52c60a9b63fd6daff8f61ea3ce17011000774eec09b731a0dd06bc2644c871e10da0007d0f38450ac6906b8000620d0b58d0000eec190297ca04c0a1692d8591b9b7901a0f1ba37b2dc100668d008e121621a40b6334001921b4148269a01a00000f4263245646589111c6a61b88319a000d53636fa148f80cb000ee9ddba772ce601847413c6fc3e9b6438dcc193742c8dd5b60c46da2fc003bb732c1c18000774eec028072ce58df580d044db01482a6dab59ae3fd19b0b9e10ad094125ff0437aa625ab9dc3b616c2e0308025ad6c88c116d8d3a8af11a32c3c0d064a35c1100074edb8dfb70,
  0x6a90f87e248000ed9ed08816cd21180004608b3fe22c000ed9ed08613c291a5230001dd0466be678108f811c2fce3ba8104ea90807c22c0010fc390f80d0d53dd6fa3e00008e1226f85f8007746e566082042001ddb6e6e0041c18b4704e9dd482204244c7c0bf75ae31d638e71effc151668e4de5bd810000ee9b5c5341e870db0291005990e80d1406dc898007764205f88e15ac45c9b9672a2fc003ba7760a81a1666f2dedbe1cf204148819d011c2301b03d4564200004d0a496c8180077676c2d18939c1801b1d0204001ac9da0a23e02719432c1307c0007767598883411c2fc7c00009a144ca051000ff61c83d17e0004629a15a001b88ad0f4088003ba776e51da03a058599c9bb66f2035dbb7b37cdf0089d0718709d7bae758f0ce705b32ad65d507d042001ddb8d71d1c8088007771d629b940740b01cb932ccf91bcb82036dedc237c70a740f30600b6174d0810000eec043b5726ed1cac53,
  0x9e7acd33b476a4c4003ba0820f466b1e01ef08988000760fcf9c0608e1208b03305ef7095800776085ff1ec828171da9ea768458003ba43887a14821000ee9dd80500e58dea36c6da0408b3ee08e085d2b8203a06dd238425114c233fe7280e816039348e4cb33dc6be16dbc8b83f0dedc30610c4df57a12413e2b50821b0f2e20080008bcacccb04322c001ddbee08e45898c5308cff89a12b2cceb407b79758085bd93207aff4be8340420001482a7fa4d0003ba0426e0108007763e04708c1228250eaf90fc4c8003ba3b67ac2185d6b87b41e9310004a0233fe3486782d8550ac4ac98829054ff495800774eecb31f86f203430b7b5e6df49243a599124410814e84c4003ba07a0d9f98af6b8ff4179f70c24ac003ba3b64602183d6b84a0003ba776e501d02c072599c997a6f20345a37b22c03c8c0467fc691af99e0b61542b1f8316185bec4e2482b5660820f22053a37e755091933a827a50146916,
  0xeed8d36003c2322d10567c8c87e905000ee84788b4e4548003ba7764d0b4b7901adeca90680d64c822a5e11a23d0e932000eed5d9a475a03dd62bc08410620932264001ddb5d27244c2294675a03dd61322a4002261a4068154f81526fa518001eb3da13c89800774eec24047232d74a344e0c853a29b83268e08b499e6f203426b7b27255dd680f758b0c9904041e44e250960fe26040a0a4e81f82e2716c11689e0f4660190001a40b6154fc2c40c4df4a920f2262583f8982a805d7e0d040668cab800776464d304f2a820040b2244010961c2527a8e0890f6662550004455b00c4aa0008741f0d5152000ee9dd84107a0d8fba1c6fa1f045b7e4084e4003bb7280e8160392d2b09c9b5f6f2034d34148e82804fb7b0ba7e43237d5f8be89237e02c2445122236e5e820096272190003ba776c481e9ed09e7acd33b476a538003bb7fc4c5d2ba48a6e501d02c072e4c8c1667a6518003bb33c134989ed,
  0x6205629be4072054001dd204408003bb0da1a02d1953cce09c1908000ee9dd8972c6d755a16c256599bc80d6f6045be38c210dc63a07a0f8718dc09a12c054e0097000ee9dd9328a644dc18b40820f5c13a739e871fe851210420003ba776e51da03a3dae4ddb04f0a0edd2e132000eec1602e05eff629b83168e081112b000eec1a83b07ef504b8f62ccf71bc8151680cdbd822042df1fe8733a00e84b8007760b2043831684d1c10221ec001dd3123cedc603c745af0a02f9ec0660bdee097000eecb0c162565b032359576acc1cc4e8a6e0dc11940a24c9ff1e70520f4b311301a1a03595212eb39e11a41ec0c4200d089605c27abf0c8001dd3bb86e2355e1f045020040a721086fd708f66c112c929372251351c0f6000eed1d2321fa494003bb89ef21e2c5002e8e07b1124908c8a394356058892b031ec001dd3bb2a4eb40180f01caf0cb9986baeb0200150ec7b882c2b0e2240469c04e89bc4b897,
  0x7267bdaf8ad6fa4908b000774eedd68122d8eb00f0da8120e620902080978f806b0ce6788400011e2350e902000ee9ddb154b49941d88a1131d0b626609a148cf0773dc101028846fc6b1be8803f282c1c8dc000eee1304808e6285d383188e08b22c229c4c4620000660c88b0c4000ee9ddc537280e81cb9380ad7cd341409e7b8f68400768990e08a174001dd3bb6eadd84bb6d6d85901f83b1883d9c18b4704e9c6e3a962a8950e0a58e8225280580e82e8d001212e001dd3bb8a6e51da02c726ed9f0bb70b0164582254391d0450894a63d8002b27b679c320b40662942838274e594c70dc75204c0918d17413862000776db8321da70425dd38b43cd14c5284d728ed01d039726611db01276e478580970003106e097000eedc1b843cce143200077658db636d0c8db9b809702a0fc1a8f62ccde406b7b210df0e7015000ee9dd96c256599bc80d6f642008b7c39ce31d6036204eb8e83af0a4140e7af0,
  0x1e6c9d223881f2e18c2384704278003bb706e086e10813c0e4f7b5f6fb1d0451aa6fc23102a04062278003ba2263dde10b313c0502685215b00ccf0773dc1021b9871a31d03e1595e6b38433c82544b227a820da56d7e0d31f24248924a6703f4a52b113c001dda326723f47d94a56234c003bb658cb4890d1000078ac8b31970dc470b3000eec188401a082809c03166001dd81415b00c4f2066fc835be8403e0278003ba7771d03d07c13c5656daf35f2d7cd5a2910c4ade42e03e04a8338b325913d4106d1a234d7e2842ba35542931464aac7e89e000eec890f94948e0a0931000eec59b6024a4dc8944d4702cc00031080340599258b413ca6abf256001ddbad024591d60da03d0c495b284123d07b88e478d8d969371ee001dd4740f8279672e14e21fc408684e86802792b000eedbf20422c001dd1086ba44ca708f072978f7867210001dd1082d845a209020809783599e0ee19cf8108000eedca039
]

private def stream1_1 : List Nat := [
  0x1043100004107a7d051000774eec23c2643883dae83d050e501cb936bf051041a68e82084f8a0024174d21f80aadf57e37e848888a8840050001dd3bb0511d0410806529d09a93d47c8f079828000ee979af90500496204f0b69c44b1c11022893a028000ee9dd9a40aa16cfc2c40c4050d302806861c871314643cc7da48660a5c5e0280006d06202813461c871315f8494140007760c4683a373c5a8a8c5a73a0a1983ef050000aa09521d09068151188001ddc537280e8160397265a5afb798e82e9bd9ef3e2df61937e64c50079b27488e207cb86308e11c10ba00011e133d341e699aea1b3482004105d12c27c5b9f814c4d4a0bf21740008c98a16714c161693ba0342a18b166001ddb8356ae08cf06b0d0625d680e75862cf105405e77c5980077627824047233098620ba6dadb0b203b066594f6013828278003bb3b479c1d82e07a5a4b216c6f203618b7b13d14cf30393ded7dbec328e8df993140,
  0x46c5601b7763a1f03aaf7046000529be5da1cc328234ce9884a023000eea018bf45abbc430235fc08c003ba0f502d29a25112278003ba43887a01871000ee80a8970e2278328545da67c4207a816065282253762800c8007767bdcfba0742badd109e000ee9dd97338eed1dbbb612e001dd3bb0ac15d00c703aabb4ce8860c62103d40b39c98528226058de8388720825cdbc8285d266c4f951654cd0ab14f53a1c4000ee1d43ad26028000ee84388a458054003ba7760400ab736e825e0b16113c1141403f0760d602b5f81c7fcf9ac10b61582ac26438ff84488a6da899b604108059563951046cd17d2fe2122111d110532a7461810000eecb61646d82cdb6c4e7fc2e9c18b4704678268280584d014000774eecb4b7901adec140a21883553320f4ca2081400077640869b5d28c1f045bad01eeb161a0a080354003ba0d61a1391a403c04869800774eedca039726d7cf7c746faea8d537e7502fd33212,
  0x32cad94907046001dd88013a270472104341f81a3aa7506bc061792fcde40fb7b3481a42a9f761edf40cb7e656c987f0230003b09712f47a064003ba036074052f33446c82b0a35ea040003ba776d9db480976ae4c05bb472a409cb1b27300741816f0f82d10821d74e204d7809000ee9dd9b076e23846bb6364ed00e9711684d1d39af0180241a211100da8df87d012001dd9792fcde40fb7b6f873c2b8560b269004800774eee3a808020024023e77f4dcc1183507e0edba01982c5858e1ff3e6168244268288701308a06689a298407685a9db38c0251adc7004000098f605604c001dd08a2cac741309f5ee098003bb76a04dda1658a60cc11800774eedbab76032191593587b479dc104c0a00545a03331ce9cb2814024098c689709c0a011a6344d1d0448af4c85459a14f212a394a23a18e064000bf6ee9ba3a023000eec7b3831680cdc13a72ca0980987102a25c119f314a0640c8007741602c89e,
  0x3ecace190776aca5da071000124219e30780b4f00540c2794cf0630370bc4788d1209d438800774eec272f96bebcc4208808412421a053c60bc2780077622844a0e06a10027000774eecb1bd56c811ced844086bcc4488a0f68381a83c7e07b5ca04f72663c26000776b15af0421208301a8007746e1ac8891141ec23a1337289db500a6d05bced829068118f019e0a8188f2823000ee9dd9ad6b008c1980908a118218493c60b4f006133c074051b220428446b9438ee4c04800774b4c3e08f04c6c822846086124f183c05a5d8f000b0c25d1e799e070058bc033000eec143b5726ed1cab967300c01300077608d6987c11e098143b5726ed1cab967300c011800774eecba1b076eed1db028000ee9dd84508cbcccb0a008e831610400785d80580c828b0ca905604c001dd3bb012fd0232f3020658b799e08e2d014823360ed405bb42048745007e116ea9062097500d1c69af41ce30488823487002ab0f,
  0x32cbcc238898528686a8000f41ed7c8c4000eedb3b6912825c5d0c4112c2063ab63b6168390a4344e304b8007761502a8a4718664d13a00e4e7cf00c7000eedc6b8e148e4452000774eed798c3610218e23ad718eb1c730671e310000720cc7804f0c3000eec5d0896101603b1db174001dd3bb17416184086388eb5c63ac71cc19c78ba000ee9ddab63b61683b30810c7118338c71a2e8003bb0f61f03e8b312e5bd5b1db704169c20a270a1d8e9097000eedc18b4704e9cdf8b3000ee9ddaf35f21944f1ce71aeb1c63ae38cebc51000774eec4baf35f2d7c2b85313c774e79e00be108391d712e001ddb9f740e85753a213c001dd8590b0764ef0970be75c200425c425c003bb3c81002082d3ca39c3aa753c0238312293a42145a26d74e25c003ba3701ec44b6a426250003f4046130230710fa1ed7c871000ee9dd84f0e2659798471142250720c06a270478900780b53a85c0bac80fc08c0a8795b0819,
  0x5a5d8f000b0a85d20a0383ca1c4003ba6ead9c131de0fc16061af309e000263676ea768ef0e90b01506389e0f61300004c09e1102304b3b6130003ba77612838c2609eae4ed0496d0bcdb50891148386e219120868210343050b4f338270ce10278000781010d17680602c6e000774eec2280812e13c21af31122290620e8060d4058130785dc278007741ec622f3094128003ba0e21146a84709225d79b68112da909871000ee9ddac20785d80580c0245d0d33c2768ee4e3bb6770354003bb3243a4ef3ad05a155d61e112e001dd2b908e124ed2f36d0225b52130e2001dd3bb6b8128218493b6d74f18460983103888b11e13e1320a324eb1d684c000ee913023110be438800082100ba976026048d31923481702a9e5098001dd3bb13e2804522641810011800774eecb800912e1c5fa0230981186204f1aa3717caf312024424a0d3c60f0048007762244520e4180d61482d08e3a46e000774da021b6a,
  0xeedda80b02601cd7bb409e2444608e43a8245038d062701c620b3482082a8564b080c0cb2926a41c832951aa0003f07942030c003ba77640846b94360e4c3880008e124cb04f000ee9dd8056e613dba04c5a4d616983d08a5d80580c0245d0d81a47680e42b3b66beee03f3b91506942484c00012c232b909e001dd04a0981142783d1aa5d82480c024f08d22f50ac130003ba777039ae049086b09ae84f6bebe41c8881085cc058132ec5d42082f40a13c003ba77627c4504f0e222c6197606c1056cb285bccb08204f000ee80580c024b6456ade3481002b29b186001dd30b44c20020976016030e3871000eea13226082100bb00b019050e3b0e10013c003ba776ae424b5c5e60f445176016030ba18f38eed1dcbb6770130003ba77602402b736e8131693585a613c230450e21f84f8a0364830099743600ac1c08058a84c1e04084c238bb1aa3de031be97f6f6de404800774bcdaf849086b084b83c,
  0x372bd4758561846900c00016c3ac610ad344d8c2d8b600007c0d9c033c5bdd50b4750308003ba7766e40517233c2d1d53a836e07cd10560b67e1638620723704e2f416ccb0880f152642d1ea402702d8003bb0620d19510a220a506123648e2d85b000184f8061000776ed5c980b768e540c0ea1d6fc40d81f2e4678e00b4754ea00c0000b63a8fc0ea000eec4209140c3ac003ba0ac16d7ab63014238b90dc1d4001dd3bb372028b799e168ea9d41b703e060d22d50ac16d5e8dc0c424dccaf472e80c188346544408310a5288d9238b6030001dd3bb4169d194831282f806e00025e3a1fa8d5000ee9ae9760160320a1b95ea5482b04b000eedf3ab67e07b4edb940ba10dc998f08c0002204b08c76c198007746b4b83580e2118d904f00eb09698332ec6580580c828f3ca90400acb0c03800774074b799e16801d798430c27800380077630dd50077503545fbcf5a86a81a00c2f2de5bdb7d3c07dc26807,
  0xd007cca8950001f03ead3166074b78c2000ee9dd8950f42ccb7b82014e117a99770a21c2d1d34e41744c88d4d6254000eb0982cca916f0b4028cb895000ee8c63583b61782d076322770259b82a41303e8b36bc5bc2000a02c5e4280001d6da90aa5810a1300007b112da92925813e2550a84b000eec258c203009c261d03ba16cef9a4758eb413800774eecb82f35f26e03e8eb122240131b26120742819e2de1a8308273c009c003ba32cbcc5b053098308003bb3c011c2d1ce344eb1d68b6000ee82a04c35a1c4619b204cda80ea1033c280312520980003d88a11211929856098001dd2b66b076c2d046030bccd107b71829025800188290d238c08c001dd8730ca7400c000774eec1984c2e013dfa02e07a118038d5188060219e33c01503099e74a029d204b036075e11a437215875b625f2100449774b002c401c700e001b20012e05d8059a62e80e45c2bb0ba12c003ba32cbcc450890960605b00c,
  0x774eecdc0c212a3adb504c4b022c429c4428e31c684c000eec3e07d6ca2cdaf3662deda47b80a12a1d4350f31f2774bb37c016decba3790725e04a80077406c0e9c4778f08432296c49b4490406c03e4003bb8501f40d9e038cdf1d7b7b75cde5d61787f60e47b800774eec389632e0d60d9365184d99b50266ce02508a1003a0b81e88b2de09ce20340a01640f9cf33e18461000774d60edab60ec1d43504b1e66e03e8eb1ec001dd8b33a6174e8b94768e4ddb2f276e3cc003bb1d8df0298676f6ad8ee3790c05e15d0420185e477000776740ee8601d8001dd3bb0a01602c8951d46b4618716d4098d92114200745016f4a42d01a3a739e940310500001ec450894a63a8003ba7766e04a9e03c6df1bdb792f00e475102364309b5026422075e516f0182cd6a09112a001dd0ea8501f45996f01406d7abc21d4001dd8eb6d42cd2c3fb85ceb1d68ea000ee83a8950e26c86136a4a40990809a03a548e205a,
  0x72687d79081050001dd1e82041a92f050000ee9dd84c0a00a18505d6d41e4dc07d1662883b1d20d49792e08d098001dd3bb128dc43e87b1662883b1d20d4e15c23822f6f90070385e0fedd7bac75c140003bb050c281c36a0f2b5cbe1780fade57137b078df0e8028000ee9dd82b73e0bc153a0742e8826028614181b50796bc6e03e84c000ee9ddb710f42503d87c144861172df0ea1d84088d3a46f43500b5e86040e84c000ee98536a0f26e03e10243a98040828000eec048076ceda4138056e60a1ba1766ea0e81e8363b45d02605072604ceeb952ea0bc153967ccb08fd068012001dd3bb0240300a174050ed1e13b638eedc14000774eec1b03d074d70b986172604dca97572cf98e885606875828000774eec298043bae7c1602e740d70b987372602c09b953365d5cb06a05474426000774eecb803d05c09c770501ec1602c84c1d430c132d00e2da8d92114200745016f1680d1d39cf4a018413800,
  0x7e0fb852058001dd3bb6f4de41504f7dc1a8f19db05a0bdff21c43cff4468a17280b1c99c701e690c90b9054001dd3bb6d113821af332cd702402e05a0a4262c2186da90809f1408319582b4041717a01d2f711c7a90b48e1a8003bb0f62244509441c0d426000776015b9b74054130ed9da08e0a8003ba08aff826047092d7017097098000f182d05e08426000774eedb40435e6d701702905a0a822bfe58430c23c2a6d46910820f75a22dd6183054001dd01c186b9db521041e23c458a084c8692f1963cc0ac358620d8618cd01301e71415000774eec3d889114d91b520e426866130903cc86826842868bd4c101c038001dd3bb6dcdc1b3b693b67682d3750bcdd0ee3730980a01602e05e0a9ae17c0d4108f417d72c029ca9817260a0003bb050dc43d07b1661a0281ce070df0bc37b6f20a0003ba776e35d638c75c711d7868001001fd850000ee9dd8286141743036a0f26e03e07d166141ca03a,
  0x186c41b521013e22d2f0fb0ce1dcf78420ce00035ac21f6000338773e01dc003ba7762283d8896d43e47b03d1d6b7c4f88b42ce35c62f038a04d4d1863540e0f7b7d6f6de4351800680314c2f51ec001dd81c41c0d07c800774eed3341b4240d04232c6bc4d8a9b2f1ec001dd8c20942e44536a0783d87b89f8062350abb5028249da01e45e81d04831172001dd3bb41a2304888e414e35c61c338a04c7b800774eed3341b09a149c19ee7041dccf0f600030db521042227c610007741284488a6d42e5332124261484203d6bc7b83b8b9000ee9dd89500ab7d0c89f1160f50ba0d71ae30569c50262e4000901d68681e895000ee9dd8457fc30db521041e27c5008b84c8443986b078100350d333ce940b3a438a7c5d683875814022800774eed6283830ce4c09b9538abd1d686b758679fc3827061ac003bb584d741e0400f81a81637901a151bdafa6fa244d5073000600bf80c0d4000fab610ac038d202f,
  0x72124c32f3130050618131ee07835813000eec360490c2d74cf3a5014e90f88390a0e35c61a40acb0c2109a13e30c502111ee2093386c000ee97c9c436822c4d267134001dd3bb5e6260098c31722745021d43ee5048b933901b0003ba776c2c410804cc158d23ad02403cc01c7740ed409bf95e8e943619e026001dd8f70801a9bc80d6f6be9be8913542e4003ba77628c4e09f6d8875b6b947b2e4ce4c0301e998d2056130001dd04784c78cf020f6ba8701e06733c18830af313e200412f402671d0400c0ce001dd3bb74a029d221b0fe2604b04838e8204001238819c003ba776ed409bb438a141c638d090001dd4316d010d79b5c08a19c2404784cd756107e078da8f691841e1480788a5ea114003ba7762e43383c0803ec350fd6f22283db7b40adf9be9ef3e00e0268524167984e3835e8e080b9a030e030338007749786189f6d48407e8007763d83b9e633ce91d28fb000188361f01ec001dd0f6,
  0x1fe3d1969fd4884fc1d0003481582dac30801061cac453402c6e000774eec3f0d56b80f05c84713418a0a19e76a02dd2ac430016dd01a47f2eb44d00001803d621a20b62e4003ba776be4dc35f5e61f44808b122184e246c33ceb41c3a5758e90280b1000ee80a03c0d618830af3186269078471042000780c3481582da7458e2741c8383ca274003bb1b8ca61913d2822c51f09d000eec4d10211e19dca21f01ee4c5689a000ee9dd89a5e803c061a40b6d8c470ad76aed194a1d87441c830a0526268003ba7761b10808210071d0eb93728268003ba1405482b2f54b2208360007746780501d0361142386738a23045a1f0d6001dd3bb11a284811c7768ed4338007746e50788208e001dd3bc3707110f88b08a001dd3bb2f8d710e06133c0280d97d084105fec397282b5c9814000eec02b736e8114099db3b411c09800774eedecbfe0ce774748540260d81e83a0a0d71c1861704678098007741b1629e3,
  0x3c80e8003bb1dc14c1e9dd3ae17c1b0007760a41716f3a4e09c2b84050001dd3bb012db1b68280660a80984f06cfb8edbd56d010d79b5c01e3f46105c1e87adca038726b160a03c0d60b031013000ee84503a2307b4078525ea03c0003d0781301d000776ff9ec8d5074aeccb359086774748660c20e4cf3a5014e902838d06ce30359a46ba15845abc33010806c39300a6805836000ee81d368086bcdae0c21863d1b520f42022c478a01b81ccfb85609a690cf01b0740002104058a3d0003ba7761506e0730781003589a09a690e285b02e5e0bc83801880db188e534ca49e9411e08f86e000776de40bb7b534df492017000ee9dd87358ad78cb2100701084888b4042682e9c503a3700636307ab1995c472163d5238dc000eecbcb7902e035bd9812fc3e01e8dc000eedd680f2f2eb1bc9166f6df44d00077678cf005413ad74588a01862683099e74a029d2047116371d680e758d857d0506500e848839,
  0x1121ec450946d48390c842120830148001840ac0219608ed61010100aa171ae9520ca001dd38609abd44108a4206b61f859000ee9dd8336ceda4260360501942c8ea3701a0398ee1743a4eeb7c6f6de4bc0a00721405a3a704003012177040000cc1970c23e21702003e600100004a09b43d0f8000ee9dd8f56f8dedbc9781402e82db8f0b4e39c61c477822d900ba000ee9ddbff3aae51da0390bc1bc3c39376c2e8753b70f46e13a87c174000500dc140001dd9ce3a016c7a8002f25e0210dc000eec0500c2de2d01a3a739e705be08c11cef048b7b718de5c717871e0e12b4371062800003d0743a4299df3c01683980077676ced0750b4770398ee07a2e83d8683bedf032b7b322de4121782f21083280077612dce06873677cf0b9a6f8100b837b078de4bc179070030ea2ba0ba1cc000580ec76c26000774eecd6b580e2160d9028034090bc1790848441b36a0741f21cbcf11ced50ebb406c0001e83c,
  0x798d4062a38462fd89c0490004708db470ca001dd08510c9cd149c411c06ce399401616cd0052000eec4487b1140d02020541cdf84237d4b0dec403794165e01c84d000ee9dd825372164e3bb5016ed0bb976416ca40e8f02defd8189387c00d00002404a5dc12800774eedb404332cbcc4e0890f6229b502e0a419426b7904a029bd96f1b40d0fba056fadf817000774eec6e2f56f2135bd89041c8141eb7e058df426800068108201fb120001dd09012abd42903d0788642900004809448090000ee8d68713643080d0241b82700017712a0f41e219120000328250145e0120da1045dc4a83d078864328007740e02131f4067dc4f8635e8208003ba5ea3702909507a0f10c865000ee82c85209a71c059a02ec5dc0e852000eec4e08e41a164003ba77622509a123720f5bf00a018090b78da2ee0d18f9f713edf57a37b0b8de5019780720b8003ba7760b8168292de78dc100a086da1c22f30b27ecfe065,
  0x158dfc6f8d9700e05192312b0030003ba776028061945dcd8c2e85b4069cc4b08615846c5e0e3462d40a100c000eecac13b1e28c92423c2842f04c8bc000d19a1b471582b0003ba24046da7899000eed9632d2b0220000eb0fa124003ba7760940f887110711363ad0fe265d621703e000248eb4d82e80fb5d63e14818afe6922480f800774eec4588f388829c638d174001aeb441c4248000564e62584301f6ba07c0007a0f8d753605203ed897f031692d107104900048890b46062001dd8564e6231902290922482ea7503e5e40d1776c027c4013f1e48c51e3e903e001dd01f0ca0e418bc10a0540ac0c56a007c003ba0627884f8802a0d408a1212449ec188003cad844f88003e254bb81a03afb45003177acf4850ba22848890a7b03e001ab3521c42e8003bb728385c9b01604588500007768c91d14413e0007913f866254003bb2b05591d080000ee9dd8493c076c749940ca0e5d2ba4782140a8158,
  0x76c641db81b38e7084382e000eec01b6c026db5b71da6e00a58501a6d439c3e83e5c4068004076e20f83d1dc6bc17c14800614da83e87c6bc9743005f1022353001a000eec3b0753a475dc283e708609c1013000ee9dd81300c00cb8020018d9db481a052d7d798680e40a00f9ce3ba16803000048da8148280e41b4d10a47180a4003bb138224149da0b41785238c3441c98404b07a0601480018ec3c7503d0ae960258eb0bcd64148000f630c1200077676c0d0536f81501437b6f25e00f89c0f622425b080c418c1c8f83a2e9c5a01a000ee9ddaf30d01840fb83168e09d3aee03e001dd8503a40e40f8003c0278140c70f630c0d000774eedfa04f0520b8f01db3c61506a83c0186b4389b2034090bc3ca79f0e508bb511c20dda21d0f80d05d00c000ee9dd84d5e66e1af86109207c210384d80304387f3889612bbad10a1f1d6204018001ddc374d82384680c2f2d89bc8566f69cdbe89610c6a914320,
  0x520003cb6a006001dd3bb0d0009afaf307e0f8148343b87682e05f0bcdd5ba3733705c0170036d8ff1b6b70004001dd80d6dc779b6b756d8dd0b8373068001dd3bb0640383a0720cc0344f1dc3b4141ef85c0bedd5ca3b471cdd1c9b8c6e6ed9de1c4370edd3508b4ba2113a829000eecf29de3a417c3103a13c3d4070000cc1544f1df01a001dd3bb004d716e03f07c06873b756e8dccdc170006db1b6b6e6e07703a85f0f00b814b710f50a03e0b34ae9d440bb711a8b56e88610eebc0e8222f6e980700d068eb833268744e85fcbb576c008003bb3a4766210418180d0003ba43c23c46a5d05c000ed1de0b0068003bb0640ec013736e8dd4ef1da0b0008003ba7766e0170501d2e51da39376cedc0136c034db41e36e1eadf1bdb792f00f8ee0e70c4bc4e9066004001dd3bb0045bcd8382014e10e3b8510e228e91c40b01c03b01b320008003ba7760b40d0282de16038076704029ac3847d0e51da393,
  0x5701983a01b1bcef0e208b10e9a53b36207a4b4e59cc2b80fc0015a2bebfc1e800574b8c2e85b1182393803b000eec888f279c8d07d039000ee9dd9e54ae1bc3c2751022340b38d718710430876c2a6c0e9770650cc9f24367c4441a0007763bc79235064000980e88660a4003bb0a0e51c99a703a5dc091df8030cc778f21d08d40b0000c47a44a89f67c3a0a213e47c048003ba08810d79805000eedb3b6900400c14b6e6dadb01a03207605802b736e8dd40d3763bc3a585b770aa151bd39f0f81edbcba1332e880925536623001000774eecb7b82708e15c39d20701542a0580f61f8d687d0140f90888d360ed5c9bb43a2e55cb016000ee9dd839014e35d638c75c664d13af02c1c83a256364950fe8571460ddb100a000b00fb30c0360b4461b388002cd8839000eedc4305070001dd3bb5a45c03db736e8dd5bb30b6ee0d0003bb3b4c29ba8890f6dd1b8b736e0f51b6b6c2e00c8b7c2d704e11c2b87,
  0x56001ddb7a05ade41f82b3b81e02a0533d0ae211b93016669ca8430360751535e636c361708d0feb91b10373c21088023646e3c083c48016001dd3bb728e4cd39a5036074331c41bc22c438414d09d81e9cc396ef82a0007740ec05ab83206940d81d0cc7106f08b10e1053427607a730e5bbe0a60006a0d21ac7293f12908200015ab83d002dc303b0868a97131b61ae21c488d11c1fc3e0411da4cd9d02b000eec208376c45f8269074668e0a4841000eed1a23b292134003bb176f1d1c04b000ee9dd8700827f83485b200bddb12f546c074258bb194bf4a424b082001dd3bb08847491b441b03808fb8a69ee2ca7a34096001a2b5523e1100004177e104000911086f421800076b8c4883b000ee9dd83e704771c207807eed5c980b768e55f44233d0669c301b03b0b9de1c42ef0b4de88b10e1e93b3626bc24c1b8425c87848023746c52083a3407e000740ed7ee9042100077af311f841000ee8c79a7,
  0x4708d440c501f17a2f0b8de80950360001daba07d0d4bb816000ee8c818f0360743a066388ef04388b10c71d3488d07a2101baba3d2004193d08662f81e0160805f9b111109a004002e43b84449f33d07800016b3b07c44572016000f78009791b85c0ee07802c6698012703a104e6001000ee81e1b838ad782136206e0fc2230008272ce615c06e0007e02b05ab901f044000eec3c2fd6c03701f02d1f84301f837462338221171b6391a1a771b047ca62a3084001dd9e146052c9e23447e3bc1f800676ce8aa82d0003f07f33b
]

private def stream1 : List Nat :=
  List.flatten [stream1_0, stream1_1]

private def exports1 : List (Nat × (Nat × Nat)) := [
  (1117, 0x8000e0000, 0x80100000000),
  (168, 0x400041c000000000, 0x80000000000081800000),
  (1114, 0x820000008200, 0x48000000000000),
  (281, 0x800090000000000, 0x200000000000b000000),
  (1111, 0x82008200000000000000, 0x200000000000a20000000000),
  (1131, 0x9005000010040000, 0x4000000),
  (519, 0x82008680, 0x900000000),
  (1137, 0x100500000, 0x40100000000000000000000000000000000),
  (1053, 0x8188800200a0000, 0x8000000080008a00000000),
  (1073, 0x800100000000000080300000, 0x3000000000),
  (713, 0x100000868600060004000, 0x480a001908),
  (911, 0x40090801480680, 0x2000000),
  (633, 0x820080008a00880000000000, 0xa000000),
  (180, 0x1000000480c0061084000, 0x1004000c0a001908),
  (200, 0x100000040800090000000, 0x80000200000480a001008),
  (313, 0x1040094030020000, 0x4000000000000),
  (324, 0x4000060004204600, 0x1020000200001000),
  (663, 0x8002c0000, 0x404000000000),
  (665, 0x400000000004c0, 0x8008000000000000),
  (649, 0x9000000090000000, 0x800000000000000009008),
  (228, 0x8000008280000, 0x1200000000000000),
  (650, 0x8460008284600, 0x1000000000000000),
  (694, 0x4a1808084200, 0x1),
  (169, 0x18c0004018c0000000000000, 0x0),
  (351, 0x24200000000000000000, 0x10000000002430000000000000),
  (293, 0x12025200000000000000000000, 0x2400000),
  (165, 0x41000010c1000008180000, 0x8800000000),
  (167, 0x28000000684, 0x100000000),
  (183, 0x8c2008200000, 0x1000000),
  (206, 0xa000880028022402, 0x80000001000000),
  (220, 0x1c000000000, 0x80000000000081c00000),
  (256, 0x800180009a00190868380000, 0x222003006800),
  (270, 0x800100008800000098000000, 0x1800),
  (276, 0x2400000024000000, 0x800000000000a40000000000),
  (192, 0x1201000030000284, 0x8000000000000000000000000000000040008100000000),
  (191, 0x40010000f0000000f0304000, 0x8000),
  (166, 0x200100000000000060200000, 0xa000000),
  (173, 0x110000001044040000000c40, 0x500000000),
  (268, 0x400000000009c0, 0x1000000000000000),
  (285, 0x8410c00000c40, 0x0),
  (182, 0x81000040c10000002c0000, 0x4800000000),
  (280, 0x200000602, 0x900000000),
  (336, 0x100000000000090000000, 0x800000000000000009008),
  (269, 0x8000040180000, 0x1400000000000000),
  (418, 0x400c4000409c0000, 0x2000008800000004),
  (425, 0x8001000080100000, 0x200000000000000000000000000000000),
  (435, 0x90040c40, 0x4400000000000000),
  (423, 0xc0000000c0000, 0x100000000000d00000000),
  (255, 0x1000000000000202c0000, 0x4000000000006800000000),
  (174, 0x20442, 0xc0000000),
  (160, 0xc0000000c00, 0x5000000000000000),
  (177, 0x82008680, 0x9000000000000),
  (203, 0xb000b0001000, 0x100),
  (109, 0x200009cc30022ec2, 0xce000009800000),
  (29, 0x82008200, 0x48000000000000),
  (154, 0x200000002024282, 0x800000000000000),
  (164, 0x8000a0202, 0x12000000001),
  (179, 0x20000000000000000000000000000000000000000000, 0x200001),
  (188, 0x28202c0000, 0x80000000000),
  (199, 0x408130060286, 0x80000000800),
  (197, 0x80000202e0000, 0x4000000010800000),
  (175, 0x80000000000680, 0x10000000000000000008000000000000),
  (170, 0x1c0, 0x400000000000000000000000000000802004100000000),
  (224, 0x938, 0x80000000000088000008800000),
  (229, 0x800000000000800000000000d78, 0x0),
  (230, 0x130000000, 0x88800000000),
  (47, 0x1008100800000, 0x1000000000000000000000000000000000000),
  (202, 0x80010008c0188000, 0x100000000000000000000000300000000),
  (207, 0x21042, 0x40200000),
  (214, 0x908410c0c40, 0x100000000),
  (204, 0x80042004e22, 0x900000000),
  (217, 0x80000008820, 0x400200000000),
  (232, 0xa201e0000, 0x0),
  (7, 0x200e0402, 0x1),
  (16, 0x100100000, 0x20100000000000000000000000000000000),
  (33, 0x100000c20, 0x20000000000000c00000000000000004000000000000),
  (172, 0x4c0, 0x8008000000000000),
  (80, 0x800000828, 0x400200000000),
  (258, 0x8024000400000000, 0x400200000000),
  (190, 0x200000000004a0, 0x8008000000000000),
  (279, 0x60482060c40, 0x900000000),
  (291, 0x8004000082140000, 0x200000000000000000800000000000000),
  (295, 0x60402060d40, 0x920000000),
  (32, 0x40600110c0600, 0x0),
  (312, 0x44200021c0000, 0x1000000000000000002000001a4000000),
  (274, 0x20482840000, 0x200000000),
  (337, 0x114000000000, 0x208000000000000),
  (260, 0x100001000104092500200, 0x8000000000050),
  (292, 0x800100000000000090100000, 0x1010),
  (99, 0xd000c0000, 0x1000000000000000000000000000000000),
  (257, 0x4000002840000, 0x1008000000000000),
  (277, 0x41000000500000, 0x200000000000000000000000000000000),
  (304, 0x100000000000040980000, 0x80000000000000900000c008),
  (208, 0x10000c0010000c0000000, 0xc000),
  (210, 0x10000d0082000e00, 0x8022000000008),
  (20, 0x9400000, 0x4004000000000000),
  (3, 0xe0002, 0x1),
  (15, 0x4090000000904, 0x400000222),
  (24, 0x2060000, 0x100000000000700000201),
  (37, 0x5000102040304, 0x1),
  (52, 0x20010c0024000c00, 0x8000040000000),
  (77, 0x10c0020000c00, 0x80c000010000000),
  (147, 0x80000200a0908, 0x40000000000000004000000000000),
  (157, 0x800081100000800, 0x100001),
  (161, 0xc00084100000d00, 0x1),
  (178, 0xc00000100000c00, 0x200001),
  (163, 0x1004100000000, 0x20000000000000000000000000000000000),
  (195, 0xc0000000c00, 0x5000000000000),
  (34, 0x9000021080000, 0xa04000004000000),
  (150, 0xc0a200e0c00, 0x501000001),
  (73, 0x80000000d00, 0x5000100000000),
  (78, 0x80000000908, 0x20100000000),
  (112, 0x4000002040104, 0x1008000000000001),
  (194, 0x4000002060000, 0x801000000000000),
  (50, 0x2060000, 0x80100000000),
  (212, 0x20e0000, 0x100000000000500000003),
  (234, 0x1000080100000, 0x40c000000000000),
  (6, 0x20e0d04, 0x120000003),
  (23, 0x180100000, 0x50000000000),
  (69, 0xc4100000c00, 0x4000000000001),
  (181, 0x91202120900, 0x800000001),
  (233, 0x600100000000, 0x804000000000000),
  (235, 0x13801a0000, 0x40000000000),
  (242, 0xc00042180000c00, 0x800000001),
  (38, 0x3020e0d0c, 0x40000000000000000000020000003),
  (8, 0x20e0d04, 0x20000000000000000000000000003),
  (79, 0xfe0800, 0x1),
  (103, 0x800000100000900, 0x400001),
  (27, 0x904242e0f00, 0x8040000000000000804000300000002),
  (41, 0x800020e0d00, 0x420000000000000000000100100007),
  (43, 0x210c2100000, 0x200000000),
  (46, 0x20002c0860080c00, 0x400000004),
  (105, 0xc2100210, 0x2),
  (193, 0x4000012060000, 0x40000000000000800000000000000),
  (246, 0x1001000090000500, 0x8000000000009),
  (248, 0x60010904240e0f00, 0x8040000000000000804000310000002),
  (118, 0x840180000, 0x140000000000),
  (245, 0x840180000, 0x102000000000),
  (250, 0x80c401c0c00, 0x100000000001),
  (252, 0x4110402060000, 0x40000000000000800000000000000),
  (71, 0x10400000003e0900, 0x89),
  (151, 0x4090802040e00, 0x1800000400000005),
  (19, 0x40c00030c0d08, 0x1004000203),
  (68, 0x804000082040948, 0x0),
  (70, 0xc0000000e4108, 0x800000000000000),
  (102, 0x40c0002044d00, 0x1008000000000001),
  (106, 0x40c20820e0d08, 0x203),
  (107, 0x1000310200004100, 0xa08000400000000),
  (156, 0x1000000042c02021e0d08, 0x1c04000207),
  (176, 0x8040c00001e0d08, 0x200001004000001),
  (184, 0xb0082000b00, 0x800004006),
  (153, 0x41000040180008, 0x1100000045),
  (22, 0x44000082140440, 0x808001100001011),
  (243, 0xc0000000c00, 0x50000000),
  (14, 0xf04020e0d08, 0x40000000000000804000b01000004),
  (39, 0x2001000c000c, 0x1100001),
  (57, 0x240200020000, 0x81000000),
  (53, 0x40003020e090c, 0x40000000000000000080001000403),
  (75, 0x202060000, 0x280000000000),
  (114, 0x2002025e0000, 0x481000000),
  (219, 0x184818, 0x10000000),
  (244, 0x1180500000, 0x800000000),
  (31, 0x20e090c, 0x20000000000000000080001000403),
  (88, 0x1000090000000, 0x888000000000000),
  (129, 0x4000430002101100, 0x800000018000000),
  (155, 0x40000021e090c, 0x40000000000000800000000000401),
  (143, 0xc2000000000, 0x50000000),
  (36, 0x90040004, 0x4400),
  (81, 0x4e000c2082104908, 0x200c000000000202),
  (100, 0x2400240000000000, 0x1000000000025000000),
  (127, 0x100000000000090000000, 0x400000000000d00000000000),
  (148, 0x201e0000, 0x800000000000800800008002),
  (158, 0x800100000000000090100000, 0x101000000000),
  (159, 0xe000000978, 0xe8000008800001),
  (48, 0xc000c0000000000, 0x4000000000004c000000),
  (145, 0x40004200420002000000, 0x20000000000000002000),
  (185, 0x801000010000900, 0x208000000000001),
  (72, 0x80100000, 0x40c000000000000),
  (135, 0x10000c0010000c0000000, 0xc00000000000),
  (152, 0x110000001000000000000000, 0x4000000000015000000),
  (171, 0x4002e002e0000000000, 0x0),
  (11, 0x800020e090c, 0x20000000000000000000101000403),
  (30, 0x8002801001e0900, 0x1008000001),
  (35, 0x2060000, 0x801000000000000),
  (5, 0x421000000000000000000000000000000020e0900, 0x20000000000000000000000000003),
  (18, 0x124200c00, 0xa0002000001),
  (25, 0xa200e0000, 0x80000000000),
  (45, 0x4028411040000, 0x8000000000000),
  (12, 0x800080300420800, 0x210400000001),
  (13, 0x8002803306a0800, 0x1000001),
  (2, 0x0, 0x40000000000000802000000000000),
  (55, 0x1002100200000, 0x4000000000000000000000000000000000),
  (9, 0x606087328220904, 0x4000000000000000000808200001000023),
  (1, 0x421000000000000000000000000000001000e0900, 0x20000000000000000000002000003),
  (4, 0x800000000000900, 0x300000000),
  (17, 0x90000004b03e0000, 0x101800008003),
  (40, 0x201e0000, 0x100000000000900000003),
  (49, 0x100000000000080200000, 0x200000000000000008022),
  (51, 0x100000e002606b03e4904, 0xc080900000023),
  (56, 0x1000000000000207a0000, 0x80000000000000000000a032),
  (60, 0x8400000084, 0x10000000000094000000000000),
  (58, 0x800040488048804, 0x8000800000000),
  (66, 0x800000000008810, 0x40c000000000000),
  (74, 0x100000000000040a00000, 0x100800000000000000000000),
  (76, 0x200100000000000060200000, 0x402000000000),
  (64, 0x20600001104, 0x4800000000000000000003000000),
  (83, 0x80042860000491c, 0xc200003900021),
  (10, 0x8000686202e490c, 0x200000000000000000000c280903100023),
  (42, 0x2400000024000000, 0x1000000000000000002410),
  (44, 0x40000002c0000002c000000, 0x280000000000),
  (62, 0x11000000000402247a0000, 0x200800000022),
  (65, 0x10000be008602243a5808, 0x680882000623),
  (54, 0x1000010000fe008616203a594c, 0x280883000223),
  (0, 0x1000008000686203e498c, 0xc280903000023),
  (21, 0x1000008000404a0248804, 0x8200802000000),
  (26, 0x1000008040004a03e0808, 0x88000802000002)
]

private def stream2_0 : List Nat := [
  0x720655c78fb000ef44908e3f8ca8200fb3ba7ed95a2d0c62809ba611f6001dea0040ae2023bd65c2e09c23863c8194f18348fd23998a5a000ef50e37c06cdecf007932aedc0800a76cc48459ad13827a33a1e08077431a5a314ff10e0005c2b8c23c67000ef1dea1b3b2191fa88276eed9891e38ba22c3538a7126d0502601382790d21e080870003bd08e8710d89c8cf1cc3c99576eed98945d13c1010f21b000ef633a1e0927803c99576e029db2e162422e3380077827a0696d5c2024529b78cf19c003bc01402cdbc0d00011dfcc05000ab4ecbf5020028b0317000ef4ecc9a0c82097ba524d6c5c458972c3014d79641120761c121570b5971b660c6645dbbb63c7034353c84faa10a5ab800002805c8d570bb9e427d61252d5c00003606571c0491eb8a034052650140000c2c8f2c09b1762e000434829340004c0975c4b8c4f48d8fcc5d8b80077adf01b37b3c0d864907913621c4d00a40ab001a499,
  0x7085c4003bc77b2391f09877e259d83af48d17446971720561c780936e5c4003bd4a494443063658792172460008f9232664b42192931657056004c9092f2580523e00000d5c2b800012423bd644658570809112f2cb3b658fc444f249362c0004b8994d6998000790ca1e0f09e46cc11c2480b7ac88d101612ce27047bcb4a844444c936ca918001e06c21e401c972b002805c9647c001ae30e006d841b48e9305c50ab160ca18d35a66140650003bc77a235dfbb001cebcdbc5d71ee40b880077a21c4d09b4b41163987907edf1bd9716b800d1f1d9904810412574b22783e9ad01402cca03f000ef41a0472d6c48f1ac0704029c21ad70c27a01a3e0012484709201402c7d8823b20d1602b50065c4003bc5ecbb8370fb000ef6470fb08e7664120465c2081f88e124ca93013607e001de9324ae9644f063654774630c207e0b52323e16e0fc003bc77a268009632c2024098fb34400c061670805c5f3019,
  0x424194321e10d8179348964c48690a89c4360013326b4342610900077a76a1e06e6f8605bda0a000ef1de89a10e26d0220508b1cc3e86e5f89880508f13c964d005e006774c9baf7600fc003bd09f06c2a05107e01802b756eeff50da124142104709208b1cc3c99576e045db1e3438e940aba42d9239953db022001de9ad47c7fd05a1e116100faa010e22813621c000ef1dea1b424210470924380da029fd414764458641049b0b89b43f6e25c520a000ef4f007932aedc053b63e2919d28157485b24732a7b68700030e4242250e212000ef44908411c6b51f1ff80682dc308b708e08b68473b2810410a24d8918003bd1202a602201712e291f000778ef5b0af706c5c4da3b075f175c838f7ea7661ac05436c390d80082c280b8800778ef4d403f2e211639b610f200dae1580128fa4749676eeda2e8402ce5880a83f000ef5c14947088f80012b1e8d24ca00077a650b8836932780018792b0e0804c94,
  0x6e0dc8f18690e8bb5303a52e2e910f251000ef1deb740fa1b976a6274ae924721e654295978c516ecf9210ff264578ecb6f6e4dc123000778ef4fd9b475eec10f000778ef44389a430810481b444ee25c5117000ef1de83b088045b12f408e1482991735001802afa4368f8c99b40c7058500a143c178ec8647eaedc053b65f278c528714169b045811000ef5ba9783c2879bb8647eaebdfe80a762be5d98a576a82c4208b4ae9b02fa1e000ef5d800f75e8783e86e314e95d245d3b6e402f38f3b2fd51f00077a780f08367eb175c7b9043c002299d7436001de3bd9340fd292fa43801801a0a2b086c049170ca18c3ea664d69a6399e03c222c4883622b2390f46703604e012f82c51f48c3561a2315159170011fa47b4b80c4c90f0001da22c4689677f035348195f05fc2f917000bf076b516a645c768006a4d3c8ba1c000ef1deb5c4361163985e0fa1b8eea69714259c4afc310028099a05a625d0d800,
  0x1f6d90520a94023ec003bd0dc3edd2ba443c76dc738d1f6001de2d522e56644c9a35e999b0a524d62256da27116241843296c81280600d7def221c132242a10a49444e49d06b27d3824d8882aa1ac0003e86e468981b2ab8094d99f780a27e4c97714b292f05548ff61000184309244bb8001212489f54214b570001de80b6cc1292d1282788c91a110468001de2465aa5664d1179129ad292665eed8445adb0366bcb20890180361c404242475b2b294b44a09e42848c001de34668e4412d000248129f7a84814474f191d000ef1de8056ea65621b7776e041febb65b6578f186a48cbdcb88a23686bdd800e756625f0ba548c001de3bd124238422602e26d10f00e6f8bb9bda46000ef1de9da5f4e0c8bb825aa84cc68058a22384906943a96d76a4674a780f0ba4094fd50f1fd02a295b21da000018019594a2001de2fa22eb55098058a2238492513b496c371da000ef5ba2463c2191fabb7020ed8af36f,
  0x1041e04989410a82d0208a1549b13e800778ef44389a40886049a72000ef5b0a7d48c0f9e704800a5bd7bb8901e2205538b4e40f01c3e67b4e4021b8f58c65432a46000ef1dea025b6e384a81071a654ef06b7ea76d87835114b653900077a9c9230470780e0b2bd300add5feb7748c001deb0948c0157bbff1102ad02246000ef4aca0a6de191b824648c001de9e13b2178ef19375eec184800778919333e4430918003bc77a13e0db094fa121e703e00add4b7af76ee2adfeafb4a60344621d0921298ba7d000ef53ea720c87642396500add5feb774fa001de3bd0fa1e53e84879c0f802b752debdccab7701e2a8083fd2feb6d0980e0922516e309000ef53924608e59402b757faddd3e80077884d6a88500b1497ba72000ef6448934cc21502246000ef1dec8c022d7d6d2510a6148238483b413e0d9d90c820923383072e086b005886fd5db80a020ed96d95e2e0e240680e716fa8511b135e2b447084,
  0x1280f8550a74d8874003bd086d841f045434824458834d6810558c40002a853a6b086001de89310a8101f000778ef528b5f0a6148262464faf382403e00add4b7b7771203c21b8b0783120dbda5880e01e000778ef6163fd0020090988511c24849a1d8e21262b1dd4fa18dc6b8e3f6df01ab7b4486285388a0dcff12a0c4000ef22188589023849b3e086b110e84a58c1f58b1d749e97df808a0ee77a3ea86516a2462043000ef03286332a778082db15429d8b316000ef04a04f8367643c0827ea0416d8aa14e9b19f000778ef44d3fd8c4dd16d9d7086041b915c6e0dbc21800778ef53e83c89211d9596500add5bbbfd42625042c0512700cf016b58882dc100909e1e44538436ee19db9e376c9f400488878b101c32b000ef1dea7d4e4c256aa1300a2504289311c810550a762c1ac322ec878dedbe27d000ef5f19954d8edc0807476c578c6b6f756dc1d53723c6c580027261e001de3bd4e413ceca13,
  0xf2e11c31f13c80d02048e2c3254eeb2f1fc5009d2481fc001de3bd61cd704508c106cfa068798e6780b684901280cdbbb676ed1c003bc77ac492bb90156e3cff9b7140038d933e000ef442893128141034030925acf03820fa1e5c23863e2791c80407aae3c0c99562c001de3bd61cd704508c10601001a5649695d890531562a9c82064087fdc7849082280ca9b22d606569800778ef52327d67c8f8f09d96121b82f006006778ac2cf714025c4988030b4c4b8ae81a680b001508059d1f0000c88f8538ae62c8f8003bd4122284608381a81055a6b4d895c3a05f47c018019585a6b3c0d89b3468f8003bd3268f9023b01360fc49baf83e7751f00077a2144989407c81853b1681a784ecb090fa1b82f18b3bc060202c867c001de0aa0c89b1358741348f8030032b06a404b16000ef1de98d0126dcd4bb700a8f9db1933c617d1f0004368280327d000ef4279d90f02090eb0e11420d2b8ab15481123000,
  0x6a42b8462091f8001de3bd6a401801958340b9404bb75eced82f992760ebceec5d06cd480021b612191a98c46a4d480008a14e825ab000778ef578a6a76e1d1db1f16a6001de3bd4fa0d90388a4d4bc52b3b70beed8c9c5d712e29a900013626a0fa7d000ef1de89407c2a8538fc00c00cc29580126a57b09a086190ec85f3bc649d7bb01f8001de3bd10a24d0db093fe1904e26a4d6bc43a09a76e635db0093e26a41b00591cca9fa32d1f83f00004d48c8f8003bc77a1482605347c11c7f27d28001801bd6704e11a4a4833ed3c1b3162c22b8099a21fc001de3bd3e4e1a04b88340851c7b9069e00022836092c598b00077a21449894806819c3479692001de3bd8e2b10228362809218b43011881dbcb786eedd4b0bd6026024d1167018500003bc77ad9cfe20613d0350196d720025c79b762c000418884a481c43a4800021423bf989a500003bd09f06da38851262518b206806018018492b0781c107d,
  0x3c4dac3985691482d2c35c15c0397b00f000ef04989407d1797b20b7d2114070102c082c003bd436dae4515841281df489a76ed85db0368ba560003bd10a24c4a03e40c82df4c4c76e0d9db3e27cc560003bc77a8f87e36b9143402884e30a788030056ea159bb9586ac82503b5c4ac264573e91341617c40d76e0400741c76c8504e2600df021642d808a3f0003bd10a24c4a03e8bcfe90e9ff1321142c09c4c07a437958000ef1deb52412d590389915d0344d2b9086614328d06c200cd02e52b0edc04c4a76cbda0e2250bee28c93891a00001b0456ccb184b0d01a0000030055eeae4003bc77a192472c81a001801c7a030681ef3b77e8ed90a0d0000ef04caf76cc0140dabc2b65900680c87cbc15cc0c85d08150aa21a0340003bd10a24c4a03e15482cff8a713826a068434201601b0456cc2590638a7130a9dbbb66a4614030055eed48003bd91ccbd96bc219cd48000fc0a2138eb8fc0003f1ab248,
  0x15c9603986f846014003bc07012422c642b0961b28ae070001de88512625231a06092100003bc77a4dca0006006ade2abd65cb12967b82012585c20ae1186880c47506c0d1a79f210e9204405670c6260485d3428513580a142195072c6080b24b13456742e4588340004c48312d46e588003bd462d159d0b9172001de3bd8d4bd82f992760065d79f80701258b1612ce5884401512e6e4b0800778ef4a04715880e0229586ca2b84616240e015bab777fa7acf51ec8ca1752c140000ef0b11677ac04c061a22c4000b18502801582dc25280000f5b2b0ac58c0000b0125b4ac00077a21449894692819c2471704019eb137000ef42a04d09f22028b4710a24c4a3168067803c8fc00c00cb197d704eddc23b670c7c47e000778ef426b972d6d85afb96705159c204470c7811f1f168e0c195b900682144988e91ce3d97b2a5e24dc453101f8001de3bd1f814200054325155d800f00c015babaf2b0ddc271d7,
  0x8e4f907e000778ef5ef9dc3b077c2ec577c81147e18556ed76298690851b0c1c476c0eac04895755175c53af712ec4c99b58e05a23a80a4130d87e0008dae81cf46a0131bcc68691f80002203b1acda9ceb6c89d229038fb0003f8079850681446b00008e0d01a00017321a2b39d73ed75d00b90001101d8b16d4e75b644e91481c5c8000a8135230fe08e3f058800778ef4d439d9180462b0388aabd22e1d80a6dbd7d1df6e026c1b0457c87710cc6e07200001c85070001de3bd4a2564b2ad56bedbdce85209814db839e00c0f0ef9d890d15a2fbe47407723486988660e3c8092cc018000065f421dd020a79ef39f21df8be77234c6e6c0018003bc77a13e2b41b08e1208bb61934765292f70c820a44a6b4cc2616d81b1ac6bdc5039112e24b21b40182421c30824247594806000ef1deb9b892da0008026d321e458fb0781101d8fe01e11c7e0340a2138c29eb3ae01802b750acdadbb8400705ac04af6,
  0x4e646c002834eca106c0d8000f04a89211c43546a2841c40017f9bb23638800039016d983eb295f6075e427b23a7121c0de1c43fd5583900039070a8423a0005cb65030051b098c5dc1a4a2260296ae1399c43843805c80023252541a765083607e0007824845c8b9000ef5cdb615eee70190fb036e75f79af6104fc9910a072ca57db7c03adede43c12422e54200b2206b55c14b26caac1c8006ca491421c138a5106ea741720001cc83172d9c059105f4d983187d3b6ca57d86926c0762da9c79013d55145294c041c80012e11c1ca111140e400119292469418fb000ef44b83908e8100591001c21db30630fa644edafb6520549b3c85ad0e090a8455652c5c800778b717c0390d21b8c618e0140540e9ad7910e090a84296524e0839000980edab80c6d98052ee29652554bc11fe0e4003bd892da000b6900c0e45c8fb90c3f1ceb9f6bae800300077b1541c45c6dedc22fbdf1f8dac2636d30ae81cf207,
  0x146f0c44a09092001de9a474ee99d215171207c0738b82af482e163000ef5dbb8f76ce44ac94e3ccdbdb8b702c2001de830058f5dc5b892a8050d215174ee91d3159000ef5ad93f0fc1fcac96129c555b78316e0765b893f0000c0161403bc188ba97402e584003bd5625e41903102e088ea9d9348dc5d3b7074cdbdd214e2d2120ac8005605e0181322804fcbb1a60244fc0006f0b8764a00007782252f0673cec7c2e09c1449809f80077a1b43e17674adedd237d39c7361ec2f7124c8003bc77afddfb04d8ac13c2a35b6265e21602c0607643c0820de794bb39005ee940b81271ee90cb00e78654e15a6a906380d7afe17250c6a9c323a3880011a292f24700005fc708a18b9000ef0d42da6bee7429852099158278470900b0ecc9a22e1e04126b4a499a4488b1f8b6d138911200e40e01b5f00e4003bd17281012bfe6c20c9f790a2200e55680e1c40507f98c5381a48d92138870870039000360a5944,
  0x829118980cc52e594003e024d050eb800778ced9e90939a001de3bd3444259dbe024c3dd149a2000cf6230f1344000890fa67a5f8003bd121144fd969000ef40701f5f82a4529a13f7144b380077827c472182cc001de1645f413828b133ce1bc401810240500b98335efa4ab07344e280480a112c6e17c2606c8c80b287a5f807c703c86089e93b921296374e51650005f95c00e608380b2800778ef44d08744e861020902c8001de3bd8ab231af9a80a6be84d0871c426cef8320628149f8000601208b8e20000e40080800e389ce93f0c22082d1d90620c0aa8390005909f85727e001de93f2c61f83f96429c555b7832062dc0eb3710b279cb2000778ef41802c3aa74c24062718899c5b892a60c8eb0594bcc7c530a115888e27964000ef1de96132a65824b8a75e0b4163897625555fbb2062ed8db3b47710b6093b98b09a8b1800778ef4b1ba56f6049d237d34d0f5bf38939a54e1782b0931da2c25e,
  0x1389980ea636c81c4348760bc608f48643d4001de0961223b56e07d3c2d900e9eb0d21ad319834d618c7d9651b87b00018830218cf5800778bb4370693c298c358894d6b707dbc11b8490f50003cc378478961ba3b59287d1ba001de26944efd1318710d26246f000778258488ed5f0b703e8773c21d1319651b84688c9484e8a08a18d44fc194359811ba000e29c11b83746f2801b8001761ab0d2225319e6000ef0bb2ad0d21b9319e03c2fd04486b44e6ad7c2dc4d617c7d96538a7046f14a1baa00f10002444913fa82298594003bc77a4fc038017ee594aa94e0640c5b7b703c413828b133ceba43798174a049d21839061ccd7b60144281139b675eec09f80077abe8b31e210e26c4d2053c4001de2e93481400936034c634510a043099df206381e788003bc77a0c0160487b85952e8500a30b17d166348e940981402ee90d318d32afd4ab0560b07dcf3b1f064178518a26c8be0b49673aecec790fd,
  0x6f605dd237d2acdf81947627e001de8680ce758e983271854dc5b891d6001de3bd27e021af9a8007156460535a4374ef9d80620ca4d15e3d51e9b031103006cf608f3f03ac2126936817c2f3b003aebcc39f10c6c8c6e800778ef44b0915b8c8e4087d90844c75a070d2621d801d75ebf4ef0741d6001319832ca1946e26b234524a428140e0003b8636c0d40c3a701d63ac003bc3f09a4da05e03ad90fc00077825848b235b81f4f0b6403a7ac3486b4c660d358632ca3708d149290a04fc000778ef4ec2ed0ba1a531983112b70f638a712efcda3230c6194b2a6b1b8468a49485027b0001ec0847c4ae1ad646084318654d29acb29f8234524a42813d8000e33c12467e0003bc130259121f1000ef0f08644cc9ad138981206b591b640c60840eabd9007b0003bd13426c43a053d4000710480600b0af49a04a0610e2521ba06cf51dd3c01d82f06e3163b55688b11b0346e8007787a81908f3d89a513ad7,
  0x6e055041b71038661adb1374a15c2aba431b16109800778ef5fba0b4265e04a0851260f9030a71540a97b82f0650bcb331c448559c485801a05c1138b5d85fde806b3ee0a8003bc430d58552160540bd0980077813828a553ce2504025e416001de1785ee5981520a12824d2f1f887e07015000778ef50c35615c8592f39087ee3c0e1b9414001de02a8a22501f0933f029ce685b0b09a81500034a6a80b9f8000ef00e18d27e1587912524e9814d06a2207a51b12639a001de3bd6ac8f90b218626e421838f372685fa80e3ee0a8cd08327e3c47933b054001f891050ca246193f000ef47910865e3f4003bd6de6b1b81cd2fcdc49312f50c2d0003bc77a17dd280100e84dd23f76ece6cebb206eae719d82a0723c87ea2b828ca85a130106a3815000778ef41cb621bae74d42e900201c0413f29c555b7831064dc1b89ec0cc764f49e70b20e4002b03d016c2c1633d8001de830058d88758485f4598d23a5,
  0x344001de3bd6ac86109a161542b9fbb9005ec4cfb20b71e1782faf72f0684dcaf24bc5993d01c01c1613018d58c089b21a21069cdd737c6f62d052b2c4ee4e1f0130866a49d68b4000ef0788f26769e8003bc77a13cc69936584e1f022e6764253b80077a7ecfe8a54e6001de998596e9452ba4344688003bc77a121ee02a4ac2504289307c9c139b9f618e803d875306978fb874054001de0507ee82d2f2584e6001debab03804dd53f43fe9c00043f31ac243a258000ef1dea186ac2b855216720e3cdc9a1038dbc07370490dc58987b0e4754c18664ac001de0520a814105b134bc64c2fa48000ef41521307ce7c4a08512629c553a061886c17832616558360173020a800237436decc085c0da1bcf3a1b000ef5be37d78a8dc003bc0ac1552f231000ef62c9785eed75b038c0bc5981638b3f0e240e43f3070ac2aa1b000ef1dec49430d590b0ae154e41db02f71eee0dc9a15e46e1dd0046de038b33bb,
  0x4841b43785c3ce7d0002c4064689cfc597401d526aea0ee089631f4000ef0280523ec9783a8775d4b18111a20002d0d121373e25042ba04847d03686f0b879c5a00077ab122c9780648c53dbab038ea9759f40ee7d0002313069ec003bd302e95bdba46fac29c0381484001de3f74eefb0fb1780646884a0851269085522763e2813d81c3540896305b0c6978d100031a69c3523102e0883198b4f6001de3bd002bdcb31f80386351885675c18d302c60d40880f9e963e69df221b14eeb5b8151866dbc1a95a4f63c89312753490888242000ef59690520e8cd3d800778ef5d2ba441475c7912524ea691b110436001de41488c4c0848cc534828003bc77a861ab3131542b90b05f414e401aaf80c6e3d631a103e9e8a8c463ae4259d9a2000ef45a09410a24c1f27014e2a8d12776183ad0d9830648c4ab14002e5d05a0000a682d3b800778634bc2c45eed81188550ac0c8b302c3ec9a9300630d8b19b2022,
  0x774ec9ddbb4494ed431000490920003bc77aaa44a374892dcdbb3f7416dd4f3ab732619839a5e3061ddd59e475482c004568830acc99e80eeadc003bc3e81895ba186ac858550426c09583100077aaa55bb746e6fdc281e70e660dd5812038ea9fc1810841acf1ab7000ac2221e80b016c2121d56e001b8be4552001de3bd0580c0fa02a554861ab2165522a85739005e1f82a07f71e758e99d53726843187006a070071842a205c1500055284d5480012824c42b7450caa83f0540feaad269d90c2aa8003bd552aad551402ece95bdba46fac29c0381554001de8930b497d18aeb0c0071b997a6e0dbd5580077a5e02d057496655cabb771ee51db39155400026bf74165e154800740e7c26c2c50c00015062054001de3bd2a853c0700d168861ab2161542b9c81b971e7d0000941266a85a000778ef45a1f44ac861ab2161542b9c803571e684dc80e0385455f0170e01d4311840c40004a09310a7d13b8eb,
  0x126251f21e73da1cc15183714eac09389754604f206b0de9a8c9877054001de1e83b01602da6a3da001de3bd0600b0f2a186ac859f4bb676e79400085126251253a03da0a817832448138f39e50e61acc1981024794002c46c212139224000ef1dec773d4921dbbb63e2c710282a3ce1cc3598330204815000778ef62abe409cede24afa6e0ed9cd8a7154dbdce22429e538150960286042e86b5f67dc108703589904e02a000ef02784d3ced6c3c0821149a92500077a92819153578e242738b3ce1bcc0ba502e049d2156306121d716b3db0cdc6bad71c6c0fd9663da001dec51126b11ff848408af0003bc77a7a849c7749061505bb709ced8f39f14481bc4020512a6053001202a270d824a000ef1f49b844e25524000778ffd7ba2712a82c003bc77a0a8aac8629c0c41936f6e0189434566e2dcdba2184aa2a9b007e3ac7642c862000ef1de862714ebdc4bb1416861ab2161542b9c83b66c0e3ddc248,
  0x206aa8318a73eab241918e34e5b5d73ad86640c003bc24e4a095a9a48e40c81800778ef4c69f40d2eb95f2133b2904323f511429d0ebb75b6121db2c42de0c8b6c3375a69d648f025049d9ba9a22084c003bd30297d2e3a50fa239d23615ee0c8551f007c1215f0007781915526c5b62a92080077af90fa2bf6e00c9b7a132b657a19abe75a228539a74221216316f0fa94d279667eac401aac91e04a0932364824150980077acb88291045ea2c812c90007756205e0907815f80042656d55433302971d68142cc6b95f000778ef4323f54d8edc553b64ac4a1a334320aaa8003bd65ccb482a560007798485e09097d630634260003a0713bc7d0003bc77afdcfa39f0c486109ad215c1ecd480e2de1212b1d50fc1880024b7769900005a104765250004ac84cf28007782144a2aa352e800e2423061a431000778ef404007002189cebf773c794a745690c555b7ba00620c9b847705486189c68054001de3bd,
  0x7125bc2430c0f61b9210790c087525060000ef5c5b8c8a0638003bc77a14c2904c2f8861ab2165a42b855390352e3c071702de0702423e6126343a0694c02704f9ae2f8001de085126250d4a1301202d2084f47c120b796b01c076199a775aeb8c717c0fa5f0001582d60c8b580077a634fa06975c9042421d408c24320a73029704e08e34e6b80aa410005bd6200e03a0c8ad9a7866eb52080077a21449a41562d6c1908a42640c243dc408c240e0aa31a960352603022704701435c84c0023e7ec1200716f482000818487b8c240e06431a8743a2130005bc0f81d58c5e43e903000ef1de8626d0da481a186ac859690ae154e41b79a971edc00480e3705bc4f848256da9b8b6c61d228310000a614826246612bc8c68740d698095800778ef4428931286a40480b206e7db53a06d8db52787b0dc1f52718a702e95bdb80748df48180077a9dc2904c4268f8278483b2928b787801d090bf95e76e1f5db25f,
  0x6f8decc086d4080d4ae17003a07cd395b75b0ccbe0003d6620c585e042028bc97000029c5526c4c01944709c3166c0d70210da001de3bd09cfa1b00aa40a86154b706de57e0680b1306a4310000580c03386273a181cf860000ef1de85209814c3117c73c1b5693564308584d099426e412938f1066ddd000e2de5c02401b47cc252c1ae0d627130062000ef4428937401b5c481903ae2cf804f3b21e109a0212ce3902b8d05e0c8fa86d00026933213000ef4c1a240d20c8c09ea74abecd83a40fa7c0ed84871a0f9c709c3f67c0003bc5ae5bcb809509006c1f23e4e429d2c18d0d2605300141386b83680077a5e03120b7fe21cb21ea404e38240327aa775c4b8d716188003bc15c2510c067000ef1de8604306a569356154039b7a162e0dc1c83b605e071b8b8f770ee833a4a4c820d870590ae7593607e0c0001dea130da1f22c1d66f819dbd9810ce000c69930aa1c58726410684c003bd10a24cc73a0,
  0x712e2cb780077a6c10084f494254eca6c0f06c0003bd3021a4c1bab036ea8ff3f440a810190483e46c0003bc77ae4017b8f8ee6dc300000c12181ab9d73ee80d802e3e02285421806a000311d48e893d0c000778ef56cb0b71ee49c89f0000ef42d0570aa73cea03d3a8001de3bd0ce6c0d4ad26ac8610b36f01c2a9c83b605edc1c7bb8432dc6153ba14a9903124a360001de0936e8620310570b4aad25adb14e6c00009312818a3a24d494184c400077a9083486e306925d5b82710ea9c3b840c4001de3bd0a6130291d88ac77c188320ce1881ab9e3d4e80be06931a06d6d95e086dbc35b70564aa404c6b06a001de9813b8dedbe17c000ef1de9a92f8e29d7b8976264dda85e0beecc1ab5642c6c9db3b706a001de89355297db836f2bc06cc68693b8df1bd86d2e0810ae03506a001de17c5a4d590c21601c2a8c996f5ae8642f05f0842952fa6c612190be00077a24d54b706de5780d98d0d27d1d71dc,
  0x77b0b02885039ad58b7b9005ee3ccabf50ca7a41a8ae1188241a80077a0d4559a15ee6e4071533260d8a8a7343627d7ca0214a0d4003bd3fe811380aa1380d4dc835000ef50a20114228101af72de2942520513e7f5be0366f7088a99ac03e5bc0042f0945580681e346128003bc77b12502270138634fc0564c09a8360656c83f41116f0650bcb52c401a6c1ae12724ca4cb7800778ef44989407c7fd030a71549c04e18d3f01593026a0d8195b20fd0445bc1783285e5a96200d3605fc9292724ca691b11039a001dec0c65a6c0001cd58c5bc0023e0a8578001f4072001430510a10b0c69950b07342b2c64c00883636406a001de039054d7c1a8035a4214498942dee75cf9a9740094af02e060860f808a054001de053098148b7c563be0c818c7a2bc6a5cf060740570be06930606d5815f0145bc003bc77a0c01615e04a060d4b9e0c07c5d015c360e3c450a772b1ddc8a1141ee4c1904871c7d4b7b8d,
  0x8acd81db81447ced95944787eaa5351e90b0890003bc77a919121f259ad8dc520511822d1f3895607b53d84e0c864d3505f3e4000398663068f8003bd47c7c9c4b8a3e4001dea24714e251f24612823104a46000ef12325e3069ec388742ee76427246000ef42805188264df20634827bd9737f1fee0595246000ef0789271e4a4d208007782a8573f76c01412f1834f61c4399773b21391f000778ef4f9205404298529a7140d80281cd4bc890003bc15c2a9b005039a978f90000760b0223dc2bc0d4f93564482b84620906a001dea244088085589640a12817a03448001de8aa7d2edc0a3b64027f901896138128d61fd0440d8ab224000ef41f09314e2a9f49ff76e0504e3f476c8044b1ac04407cab15106c7c8003bc06a5bdab25509c7c85708c4120d4003bc77a9792c0120387c0559b976eed9009fe406295fa04a40a7c8003bd4e0810f800087e0e4c19cd000ef04989407c9793843f07260cb7800,
  0x2761d9a03cc30e4148312547a34800138276cfc9d800818f50b380013254cab2254420740f0961386b07300077afdd74b620a0146160dd5f50c22889f348e940a01302ee90cabf531a698ab0650ac288191e95f0981b005d83ad91a81673ae64d0d95b48239a234147e2d505d8ff1a4a586900077a57a0988310a221ad99c6ac8244f89a158669d281402605dd21b94f65596720c01c1452083214a64c31a0a6cc918003bd06a8910120414a2904841f2a65580681e3468900022405613427a860a8fd8bc1d94950aca007801c5d0cb014448001debe913225ddb81476c7f900bf4138258d602203e558a8836448001de3bd7ee7c92e8500a30b17d43013e691d281402605dd21957ea634d31563f81942b0a20560c8f4a604e6175b202b0000c4181553e4001de83529c5562b36f0640d9b81526f60300937d3e4e7a3b9ea74089102896404e29c49b3336edc0a08c76cd8e0823e3da0d4003bc77a2a8573e9,
  0x8e0d8ab24782e224469006728685d02f540f002380049e8684588d08e934238000640bcab3cc20493c001a611291c19036434fc4458f81f000110a416b8938003bc77afc47c01c201008d522e19c344658a5542934003bc77a3e0c69a60ac42007189373080502674928a4610c345aa84628f8000ef46593845a924003bc77a56cd081f14062610109208a85148c3210001debb720aed9e133a45e4107c15b1f0001de3bd08e0780695b6b88860bc022004208122e4523385ba9408e001de3bd2a65580681e6b88860ba4732afd432c0b314facd086c05ec9cad8a4201009171022110686729448e001de3bd20aedddb22f458f50640c731a6789c1f54ce1945040b54c91c003bc24c49c79293442001dec0c7988b09c21b0003482684f494151fb1783b30b0a00782ec051f4996856038d2000778ef4693e910e2184bbb7028be8ce3b61cc1442703206c604a006f3d21602d9e36249a85188d1226bd3281c,
  0x24a8f11d102190001de8ba6f80d9bd9532ac6040f00d82e500640d22010081790256c8b89713e4742e80016756a6e02c40b1a4001de3bd734e6c0e817002734c19af18ee70c088905ee743785c2b4891ae1051a48b117bd927032864bed80299d5332712d02e13b59190001de8ba73401c0a01302f050dc18335e5b04c089065119f88cc1963fd1522d2723259435827c461ab8ba000ef4a89812801bc5d01c80493df89e920101c2da2e30ec9c9f0ce22232c4808f544b584c0ba000ef4e698335e2245d032840fc4f481f18e4f8c3b652828b4650c96b0d5c8c0ba0000380f95b03e0000f00d2b631c003bc77ae69bb39b00e558ce37573905c0f01701ae74ada240a20bd278d2302f30ad42845a1bc82a1b7da32063c014cea9993896816d66138ba000ef1deae90a10b028c5141293823ba502804c0bba432afd4d318d2d90502c089064ca2232491963305da675362942380008e544a983608e0007c402,
  0x2302b83f0781049b05d00077a639c495306c545bdb7d6fce0185381188001d00eb230f70320661f0fd46208310a0510499813e198003bd89274cea8760bce30f4b8b064e24a9918000190333f52c23e0003bd90c20c4402c7b87941db5b3388245709f334e95bd81302ee91bea7b2d8df822c76174001fba2448c6901404d09e9282a3f62f0d6cecc2c2805d83c01402605ccb0472d8038430875e46bc700b95fc50c6a9c323a0a0003bc4bc69844847000d8823c1d10c21d7d19c09c144143150de6040a01302e6e0b609808a868140001744a86404506c3e08c1b67865444809602804db21b839a0a0692af1de1d8140001210fc690ef0b01d95e8280850c4140003d2d991f3516a03bc778007784600901a302500379e90b6348c38910ec99c8c00039a6bc0f8d2112460003bc02e089ee15130231c069400de0715b05b1a4234489ad4ce23c3b3271f0001de3655f04a5ab915230d38690002ac54c06aad
]

private def stream2_1 : List Nat := [
  0xef5853813ca001de3a00d019431c862eebc0d30f80b216c4242d4d49a2070a2116b307c000779159fb8355d269828051882d817d18d326f91108a21410b431a09434b0cf788b840426149a41763314d1cc000ef150aa319a690003bc1047a9ceb9e8acfdc5d1cd06a60d7d36235e138b1c0f2ae5502101f2ce61c4307a598d8044a3e4d4d8c4b99a000ef4b089912e7f90089c12c87cb3800778ef4f5376028be9babe909c586078866c06e0ce23e0e07798aa672521604844557a10a189630004a4928f146a4a4003bd4048144b161000e80430506c02e8003bd104311b8b7e78b218f61cc8ec61038082000ef1debf78ac0d5749a60a21417d18d6c0288502024ce83c42063112939619ef4141a9b18820012181a8350001101603b7b80a1ceb9f188460330ba5d21f8b38820f0584b199608a0d8cab5b039160238280005588c0171041e03f1612c6654a01762ce00209c8610622042b560080b1048ba,
  0x740b11b0b9e33e2481f0933529c0538aa8765a9351b00ca4949397f24c8d888105534a9859028000ef4038013e40a0aa94e08a0d9b79526e0dec060126fa3e2198356fce75d638034c79643007000ef1deb6f7ef159b80356c4208f539e5f46bc5d3d175a60e07bae132219b02cc0e01cc44a676c6766191632520ea232de2244b9150f71fe8d81a8007782644d36035e1c04e26743e2584c800778ef5bd817002d88d325d6fa5562494e75a14616050736375b798d5f4159b039c6e0eb8420a01442087c40e49c99d04b8a07422c46863712b08f71ed5861a9b1c4621244a14a2a1fe208003bd7604120a3af246001de3bd334e29d7b897623e0f539d8acfddcf0351746bcdb3625f460c508a012c13a07b603388650f8810e62404e1d96c64a42c4460289a8971cc1c0c10919c337850c7c00077ac9ca0b4a45a30864a39398001de9cc6e2ec9cfb7e700738f28f890cba4f61b60fc9284242d62a9704f8f8,
  0x52e2950aa051383e0003bd1268741f1ff0c8271849e924a4991b0ff220a5c7b8002a65580e866000ef1de9f2050554a704506c549bd80c0ccdf5bf39d7006a0f2c86050001de3bd7ef15a2aaf430ad82430820a22ac553a040a811cf1aa33203845c4232417d350646c604c0a1a736428033000778ef42203b058f7014118188e74d439f11020c42c13104199adb566de6a518b7003860db88570fc95c14000712038c741306a001de3f70500d4f539e1bb2697a48c33815027978858500eca4a30c5d83c01c03e050d79535e43805cb035fc4786a0d55080a00015e8aa615d005110c21d7b8dd000ef1fb2f430b04dd00b2000ef1741a80a30b0410352bc6a41b01c03e634c915113418c0a12524efd4f492646c3fc88238534a5deea401a2a6c4f0ab3706c84f8a56500d40041488c9244d00015c25046209104001de1562a631c0681a33e6a44a035000ef01902f734558a980d03cfda2aaf430b04c28c2c,
  0x452544aa2301fe5480001a03e4b8003bc77a198ab3af03aec482b9f764e81da2e8824ed62c1773268c42c85a3a2c341d105000ef1de95e250ba22a9920a24155b83a0bec89030ab20a000260535624a0003bc0a2ac620c4b3261302f85e76a18cf9bb320a6d6150a70429a96406420a001de3bd25c07119a2e7ba4a1ab28836441482800778924943567f6a20d90ce20a8f49700077a0f849b2f85429c83288250001de8f70880ec160667b80d462036038546098836f6031adb7d46eaedbf2318ec3dc0004605a0c8330f8000ef02203b058199ee15e08a0d80e45503e5440a0f809814dadaaf612634450830e81a84d1281ee9707d1291e2a51498bc17a9107b80077a23d021ff1384a4003bc33e5cc4985e4be3e8003bc24e18c0a0f7534a4de50fa1ee001de1925d018c2898d0e2268799271f104e2a0881063c5ab2954d8d6d4612d1f0001de3bd1eef29ab0f10189a8d92930c82c0f4a360bc3fc88364,
  0x3362380800077ae4dcab2d4ac7f89a89c65455c003bd2a4544660bb196ded4db7d4e6dfdc0952000ef1de90506c55dcf835188e81d7ae87621c8bb3b207455503105000ef4e89d00fa5d8000550e41a4ee072000ef52106e0d260ce838270658c003bd3265dc2d0570b2155869913a30e81d0142a215c003bd7600d5d7835000ef1de95e8aa5d9c1c33704669d73ad34c6c1da9570a214d7415700055d849dc0d455c003bd0988c55b9570bd12cb1be02604e14909340ccbc1d43a1965462315700064cc90533600000701d33c69c499a600060cc6851334001de12e2aeba02984c326d6d8497c3b02283585d0be9b12f8ab2ec001de051882208c985e76a18cf79571e712c93235486d6c583c616622952957000ef1de9637c05ccc681b29e55dee36f75edc1d8be4766554dab2f15442d9e15700092610173000ef4a93af762eccaab64408cbe150a720ca20b1800778ef4540931566c90bb8f720554003bd,
  0x1c8510de0f7000ef04115e33415c970b0106d6c260565ec15c003bd0c00d63ba0112c2c0001b02a20504d43e1e60d60988610621478a8d6b64942b80077a584fea001380d4003bc77a6a0411a91ef218828370200d46239f75ee81d8ae87651602bbb476a040001d83d01640e000778ef42f85e8b4dc4cfb706de068003bc77b15a2a8103340700d14f2a86c1b7baf76adc1d8bb336b0a8550a776eed90bbe43b111008000778ef4393ae30a14408383866e09d69a68826482f8633de1a8a81121e712c9335b46a90c450b016a2cd528100010e9b1b22154540003bd1fe5481d3226602a88832e224001dea3345642897a431fe001de12e325105da8630e27bc350101e712c932436b68d4450b078c2cd52810000ef1dec202a4041d7af5590ec4539127666c944907020001de952892ebdbb3b16eaecc08436854824cdb2e11c661950ff020001de3bd104eddc7810028544a83b67220b4aba6a8ee229ab198,
  0x5150a462841000ef0331858f06a42881b082aea1008c000ef0560ad1186d5b3199036084b5066000ef420c7864480d980aa1142d466110520104003bd652d91978ad662d9888857000ef5d801d032559d799a06eeb8f781c866eb4d38ab1262a10b81c000ef09716a7b3080d490715ad980e0000207a9ceb9e0af15a2a81c8a821a433145f413808000778ef5d01850381302997c0ba1a4bc98303a06cbb954564ed5d786b76284dd99b5038001de0440760b1ee1ea0cc06c1b05735f26a4635b1123506392e5663dccd04f4947917b07d0ae001de1f408ad957b1ea0dc1ec29a6055c76d7d0140bc1e4dbaee1f846ca211e5fe714910f7000abca88141a8669fb04f018791598761a80003807108a350f50690a69817d3f609e030ec8784d84488d91e388390e19bc286350003bc112bd05904f0187643c06a4d8980890f70a22e581afe23c3506aa841a8001e21492240012034b272414000fc236478e2307,
  0x280c242a80077adac2a8564f72284601c0cae90c5ba6752165d401c000ef10ea6a6ac230003bd0cae4dcaa013fc2817c8a505049493b3851c4185b93447e164003bd65acbc830280000a0d806331607208a1d6ac070003bd7261ac361e172a804ff0a05f22950209c03849599b3826a4d05ba3f038001de05101a668cf83e252874b48a70da1940e17f1e0499999352688fc1400077acb595135038001de0281f004017030062071ce92873d1597a18590ce8008000778ef4d4486038311cfb8a75ee81c4bb15d0ec820bb456304a2c01c000ef42c8553a2e0e19b82758b9c20800778ef4942e88ac14028c71562b11b09f98881622581c32454c2f05f76aebdd8bb32aa15c1b9ee118e0e19b82334eb9d69a7048d94560ad36ad9998911514a1c850c21949140e000778ef42086b0d8090490ac15abd52619f6cccc40d82509e5f88899a454a1c9a024000ef42e02408207586b308f0c88fe22b2200945508e,
  0x40828053801616c318506c002000af19a361154388014c01540080077a350ff201138815020a50a4001de2e81181443230909a001de3bd098135b58012da9ecd488c91418c322c83d2aa5ab46116a824ff13f1380040001c73a149cf01c0001141781c73ae782948c9343e02a04f4947643c1e30d43dc43adf6c2144299862f60240580e2d8efe0880c35b0e090b062969d9420da1ee001deba01eee0804b8430ce1829b88806fa8f01fe1521f52c8f7000ef22aaf40a60fd7d0f80005a8b601518a150279d90f078c352ec1a84a52b8f7000ef44e89e4083500019a302614348c5000ef46e8822bc1482984c578ffcf03616ac1f443c0d40507029000778ef4d4082352024b580b2d45b1c7815722071c93d86d473c380710348756981c000ef0af19a0b31542a81c8a822041b5633e8250a0b5138310830f9674070003bd85012d1922d77c3246529c188000780f16642d40018b302194340633ea1640006a,
  0x9347a9cebe9371230b08981f08682a04f494ff8ec8510a65003c1862f65609700b012640da3c35f2241300766c815406014000ef1de8dd1046de0695825c024ad9b26dedc00e1ea12a6e00e000038220428833702d50489f7e22f9b8b6a61c070003bc2bc66895c55360615788710a2fd432a605907a467910538a5c5f0be000ef1de92f1863094aa9445a33c67800038dc5b9b6a6d8dd18736d038000af19a8aa6c00e071038000450a814e8446e800778ef40e1b240a8105281c000ef0551b037027c95a605d0134350636d6b20f4b6d27eaa45a81c000ef00e1a83d5269cec8c1f015027a4a5ee764288532801e0c317b2b04b8058098226d1dfaf935e25d0d0a18ce24130055028030c83640ec05000438242c18a294b4ec154000820380d800b9d3d4579cf4551ba14dffaf72c22180e000778ef4d495825c02c0495b6dedc00088310a2d504b567e2f31e121477c2ec6609c52e004003bd0a49ccfd9ff,
  0x27e000269850b0dac322c83d32284d3e416a4bc000f70123142984c0c8c247b80077a0246284d0c6191b598b3d2d996436d0d8f90528b564e7fc9f89c1ee001de9fe1ee1141b001002000b516c02a074629b00c61c47b98b0d23dc003bc77a614268636d662db685433e8245a89c65a310830f700024c948281e049d9c28e20c2dc9a23f0a8001de8140a80b8188f72e4e45c7814000e4a1cb94256001de0f790c6a0430875ba3dc000f77250e5ca0f70011580e2c10a6144c28f7000ef05f08290c1501b8461eee75cfb6a740db174461310150004560383ddb039e8ee7a8558ba81a6156195f2d014c3e80c5f63dc003bc3520240599a2be1ca379851ee001de1a8934e75b001c17c001de8dd10521a068540aa57db036f038dc1b8b736d4db1ba4610a8001de8aa1568102a80077a1141797271ee442a456038b042885330a150003bd724c2c2a0000a91540e000778ef4160300761107b814720e3c0e1a8,
  0x16a001de8821062204295e0382f06ec0d4122d443a134a4d842605808a0d8c2b660c82596420c0362722021471ee40440000a214cc28bc000ef1de99f3522d4070092d66c0cd0c40e2e4017a6c71efc4d90bc0a613034a524a027c5a800778135740580c8b21b31e92204285285e54cd905e12d536cc87c8bc0008504e0c428af0022836784310003bd6dce64b616a7304187cb3a28a001de3bd002070d448c73d269d00f809e928ec87825ee4017b8f2c225d09af10a6004003bd3c61a87b92f13025c6a2024c2284489406b8608c300c0fa61c9780001202cd8940000ef500a571224bc0026c4c03507b80077a154af01c1043760680173ce80c28530983ddc802f0c0e3cf500903f0f9b083506c004003bd40280c4b0f706a7a81b3611ee00022c738987755f8761269647b800778ef4d48092d666800b9005ee3cad92e364dbcd83700e29b07bba57484bc34a6027e4a452a1540a2700080077a810ff89c,
  0x34dc4e937005edbcad80e000ef4060780f275406000018c38ec8850c81ad2100c000ef1deb71034dc0e9b6f0c81accfa4210a030003bc002070441a891821c430f809e928ec87816a2604b80c16e1442980e002001293611120c8d7a1a032f0c5b800778618bd80e2806d05080e000ef4060531f8d852904506c419c838f2a0d95771442a4710e28e12443693a9bf4e21f4371e43b6f9c5b8f01e2a9c0600077a4e49e13a5508a45b8b7000ef516a322724e40011f23c9d0a90000125acc606a4c046c8f121388540001e30d4980ed91b02a478781c4242561709c50143686aab54e23c5f3aa720c001e63c2492054003bc77abd80480b2d6055c802f71e07db321a2b6640db076120d919480c8710dc90924508030001e30d49804f01508a0d80fb662b676c3b3646520315c43802a0017016a6c20740a8518705ed5c0c41e04a878a3c46c4189ca3f02a001ecc2820c3100026c4ae9ade18510a6618bd80e,
  0x4524e02e00077adae25c8a8c23fc4981f14ecb8883305160e9e004d000ef5968b319c2f54781f000ef1de81a3b87600f9a98eee78300b081ae81c53af30ae25d8869326635da81b766580dab6f88edc1f201a000ef1de85c01202c0f96b31a56cc98420e41a9b79856e018d54ac86ac85d0a0aa1406c92b0f01e63c51a81f000ef1de84c6d661630ba06e8e78d48090164b8adc426dedc9b801a000ef1de8dd0ab034063838660cdc118d75c1c9d6985740e78d49a63261c426b6b9151850689311c69d081ae064ede20bb68960a006000778e75cfb6a6d8e8230ae83100380015e179154061d861277c1b1dc0d41acc6a6c03217cc980c000ef1deb6b098db6309851264a41f3a041ae79be036352dec04c3b3345b13506d03a0302c40f05a0bcb7054018001deaa9896dc197b6f21656d9a82f25acb4060007780ec2202c060005ceb9f6d4db0d448a1ba2080640d3520240730e10a92dd024a39a004003bd,
  0x73eda9b63a09148617400c000ef1dec568aa2f0efc71588d84fc8586d6132304449141ac3681a14ee557ab93036e44c6b8f75c158b543375a69c0e9932dced5d7bb1766090d48ad662d98888f650ea44648ca2689140d00077a80c0f8ad662068003bc018e7db536c7412290c2e80180005409315685c0680077b15a2a8bc3bf1c5b09f9098161b5985914e803239e0191984989440c030003bd09c1b40638a75e0b5c4bb1326ed42f85e76615caa80c000ef1de80c178d84540a772a8197ab9312406dc899f31ae3dd716e2d4036199a775a030003bc77a80596a0325a2b84a0a15eacc90419f0362acd3b2f1f2030003bc0166a24d39d9191587c0bc08cbe8f500b000ef1de88290c0380e4561780301b846034e0e19b8231a1c9d718575ae81cf1a90166995b9930da1c42f0633deb19b306a084b202683a15222853a54016001de3bd4069a81d2010b82941d0001e049879a350da001deb2d1fe3389aa87,
  0x10c21535ae541268032058894edcadad076c1144e010020001de3bd01400c04a0e894258c7c3b4c20317b05d66ccc812ac721a2d94e10b47a8b464810000ef49692c458030000f41e0cd804800778ef4cf9a910a4a63d02604a1542282f29eda004b692b4e3dc892b0385785e0073c07742f1d9568ff0fa26000e001de80b73ae780e15e178031b440d6d20400d01405e1823d00b00021c418864a4068003bd740804c2c1c12c1f4f047306c0d40a000778ef5b584c914615d008610a21d049a3340259dba0e76c0d90a20c1380400015e7b904c5901804ae802a84c302180d586e0a51cc06000778ef4cf83e352214498aa8f40981293f08a0bca7b68012da4ad38f7224acaf01c17801cee9e00ec178bf80b00024db584c8762313da609141603618f6c815003800778ef4038106d0da40a0010160b81880c350e76464568aa2f0ef8010000364300c73ae7a2b455178e80ef985098030003bc0180dc2301a,
  0x8f4098128452feb891401d28c7201d0003c11cc2a47a10a000439ea7400bc978830009b1358920f2001de97d2f6edc053a076c21cf1a524d61a8458fc0b81142a47a0b8001de1dd0c65fd3089e2368888f08937e7117b0e3242095142e228c074e405c000ef00e3625e80fd0e25207422c7687d3c11cc1b1138f4150058653b66043b8e74de9b5370af0740000a0fb37e710e28da0a80001d26b06c1148980b3b61343218103039cb026d4dd034578894de98cfa03a000784ec85e09a000ee9e00201d87688d12d03512ab605e0e80001c6b62c95694f0a60400c02506c115571ea0dc1a405a6b0283ecdf9c41b83680f80023e478a9283288050001dd3c0178080000d81acf080b00037441007016e75cf01c2bc2f00801a0aae80121853ba7800a0760bd0340fab613625817a2500e000190368f42c0120003ba7803b06e0bc9857312903e001ee0180365d0c1869028001de3bd0986145935f74103443883,
  0x600d8dc783200070da2386f817000066084a781804c0008d148292a04128001b8f046a8da3740840015a2b608407000778ef64300773ae7ccfba0126251740623520980702e3a8860958258e9229c88464bedb1c78616d2f35b4007000ef5861638e87501280077ae6c1280829ee71b401f01cda407000778ef40e45617801c1703101a77cfc84c0b0615d006473c67c4a1a904c094c02f514e2a901b606420f63c84b89627c0605658ccb5300462624d42eb2f6c8a5c8590d47601c003bc10401c1b8460586a63bb9e36ee80c28723060cc051602be06c0380029c53c0d8330011e8160007783742a8073be0d8229dc8f402cd4a6b3d401c003bc77a1300e0bc30ae81cf19f3520fa3d02508a0b5ee32100eda04f8336d2835b5b6d00e001de02c0600ec22007351269ceb9e91807c1d04e0a214cbd81f0000701d04f494d70ec87810684c3ca520b822c7e0850dc1f53089e236478df9c41b438c909c5,
  0xe001de02f064d84b31f815024d0b0060003742a9b9006001de3bd00c0a80080301007c039a873b2322b0bc8aae78ef9d85e8d881b0450621c8ee02c3d52685f2630ba075290370842241d02e234099d183313025ca4b2381c8150fc7b8f92100d8e5226d8d71ba20d6029d0a83380724c18db1b4064e3801000710e29bf1b40e80012023e9d5400d306e001de3bd13c271cd39b03006c7fa53934d89ce18327a2242139d0a018c32c844d23b103b553f4428a1348036000f5263113034b001b1fe60c1b8330007a8a78335de60c130ff1120dc4c3230ca18d3482504c001de36063a6dc3298f64641c873bf12cd1080aa206e0007992678e8d41700077a02cf51e14a49993581d11660d0fbab06606c4f3aa0dab8d7147f1ec4451ea2d26c3251c81d000ef4261ea4c69493588b64687c3189e4d2d924202503a454898260db1fc9e9336b40b88f9601ec4448723d26c8e464a2d706471c11c25589f87081d,
  0x4c001de3bd804fc48022e196344672a103e001debf382e8b48001d000ef0039a51080492715b829118660bb212a680d800778ef4279562a6d840b82218e629b305d15a7ccd285613e2397c32749c2920ba67200fcd16819000ef4178322dc029c4b8b718f94e91d30f01ade925b6f8e91d3b7b74c028003bc7eefd8a6a5d05b0b0288507ead8560058014598f39f763cc7c2f048158b14d2817014001de03b08c558a6ac04ba5680b8227340b41818a82a460b705d3e61580509215893968b2782ef504f3be21e4c54b00a0000a41194d34a575b2bed13e238183ee412b444580a00104c410030901100339d73e639d03895d654c0c83208216805006000ab55785f032000fb0770bed715b0b4044028003bc77afddfb1f600cfa4b0a2705e0c9c716e71ae25c5806000ef13b80600e5980509d13cc7cd53f50449783b85f56c018003bc372bcc550ab63e6a8320224bc1dc2fab6014001de9a53f0e9539ba4,
  0x13a5ccd722920030c6329e0360005609f5f001cd28a2108048cf019000ef1de83b0320d80daf702c0740944682856c848cb1768c94c90f02c000a881d0440a41503011e2785219703e2359301d000ef1b219d0bc22446a6742a244180000520a84799733c2241500034e6744482a000ef16535e11a2251031a42afc61009121e424822a3052001b315b56c298468134d2660cb85e03a23db201d000ef014a5d6f405c0b01288c6a8ad92314882978016000544d28330446a8478a413c9a42f05f3120a59302a060270cf029000628adb660ba0c19382613c0cc003bd13a27016a633550805281f4d2925a123021e0c00001b1242b45621a036001de0f51e449d4c82e00105c8010f53ea605f82d000ef00d88e44265c4fb281160a80944682856c848cc176a680d80077a098a88223542958d85e0be62414c258405cc84a303480a8003f103e6795d908052001de3bd31456c2eb2714a07d33c252e6d091810f,
  0x54001d00516c221c0b000778ef40501603a0a82284b0840c02404409e8983f3194ba280508410f66e4babb902eee0ba3b60d673c050007780cc4007c32c9743c04f000ef5c1c33704eb17384b0001a839874312dec0ba3730e114003bc0600f4198730fc5d92e842000ef04007c4bb0d03c03d0005e0ca858066001de9d10d41cc3a1ce312e91d2830000ef1de9d33ac1d83b9d530ebac2404404489a240a65a80a8003bd1d606ce99d60c6074003f5036001de3f77ec9742802e0a30b2123f50ca7a40b048088c780b000778ef40b31f3eec782fbf103243d7b8a24c606c0eb837046b8cf09d1220a8468a93306740b816000ef014b66212a8d4c8bb054001de81d6f8dec1509d35c4014c29f17e074003bc33023414a156cc924489095460a8002a053a3081480003a2680e80077a06ccb2eb706195c11ae13a694fc3a5152e91b320a036001de81b6f8decd289d35c4011729853e3000d80077a268d2989,
  0x4fe1d46fa820a00008d14923272813800778ef59431f0b40c4280680764502705355a0d88a8560b061e12076843004488230403aa0f34a45a43c64b578304f8100002543481180077a1d83d07d10209c100232b6b52039960270991187f282fd200b4a45a400100001d20880b9825ac56ca888f1d0c9d428561124a869056000ef1a634d1dc168003bd83305d169000ac001de9562a631c0f01735823d93c27696401170c825414c000336c21402280409e140000770b677818800778e681883230e0ccf50755f499c0209104ad9582aee244510de9ba1ae385410040001e82c17909e001de03302e088d608f64e1d43d2673bc0944885b304d942eaee922510dd8450000c81782a2ac058228171001bcc102a000ef02404463c118003bd7e4b01b0ab10d67a8438584c48084716612a684230d408a001de3f22a6c7c1d8462d45580f02a6c21395aaad0b0fb88b34d6983b81500077a21c4d9f0404290481a3,
  0x2700811b23f19a0a8003bd460d04860220004c09c298040001de0911281202222603c001de11809afa00ba5d02e001de01d0c6131af9e90760d82f00a02422446a63446ca04ea620263d49292624ea614b23618405c003bd2e6fc51490f18ca900980041e8304e812000ef0d9802112234d72236cc07c0f0f524ed914ca9811e3054b00a0000090620f11e28cce9ae05a4959a338204008003bc826208019a9088180ae0080000200300a7d2e75cf3f77ec118151ea2c2218ce1b8116868100120a21383788030404c0b97a2ac1cc13af8600c14a3806000ef1faaf76c21cc13a63112140110530eb00533ae40b016c27aad31817409174024001931650ac7180917a604174a61434c46e8a50d94f8160001ab38252ca51cb4f04842b000308d900909e35614c0002202ed982daad5fc5d02e9432889e13c8d51c872c110006cac142985002e13c02050000608d586b5dc510a59bb0a60009136664c08892187,
  0x448a341e0bc003bc02e06d743e8082108bc04b0e605c003bc77a839b0b241122340c2630e01c4cb1890d61b0058693aac952eb5f11e0ec111251e83d51d020030001f882221e0a524822000ef1de83205e571073246c20ec448182b4c61c10700e2e10cb18970a02c34a5d0544947a0f547408015000019008110b8
]

private def stream2 : List Nat :=
  List.flatten [stream2_0, stream2_1]

private def exports2 : List (Nat × (Nat × Nat)) := [
  (1177, 0x800000010000900, 0x208000000000001),
  (790, 0x40690060604, 0x800000008),
  (1028, 0x80000202a0000, 0x4000016000000),
  (1036, 0x4080000000000100, 0x8002),
  (1126, 0x9800000080009800, 0x2000000),
  (613, 0x400068000000000, 0x1008000000000000),
  (403, 0xc0000000c000000, 0x100000000080100000401),
  (368, 0x80000202c0000, 0x240000000000000),
  (62, 0xa000e0230020900, 0x408010001000003),
  (529, 0x604068090040000, 0x8000000000000),
  (539, 0x4000e000e0000000000, 0xa000000),
  (236, 0x8a008a0000000800, 0x400000000000a000400),
  (16, 0x8000002000e0900, 0x103000003),
  (278, 0x800000031040900, 0x408000000000001),
  (541, 0x851000000100900, 0x1),
  (592, 0x10c0100, 0x401),
  (473, 0x8000e02310e0d00, 0x10100000003),
  (601, 0x10000005000000051000000, 0x5000),
  (563, 0xd000800031000000, 0x210104005002),
  (749, 0x80000000000000448000004480, 0x44000000),
  (782, 0x31040000, 0xc08000000000000),
  (59, 0x10e0900, 0x800000102000001),
  (61, 0x1000000030000000, 0x804000000000000),
  (66, 0x400068000000000, 0x1800000000000000),
  (540, 0x428030000000, 0x804000000000000),
  (829, 0x4085028420240100, 0x800000000000005),
  (840, 0xc0020200000, 0x2000000000000000000804000110000000),
  (789, 0x4001000028200900, 0x15000002),
  (253, 0x202e0900, 0x800010103000003),
  (636, 0x5000010040000, 0x408000004000000),
  (850, 0x4080058004200100, 0x100000000001),
  (696, 0x600060000000000, 0x9),
  (207, 0x20f00302e0900, 0x800000303000003),
  (14, 0x100302e0900, 0x20000000000000800000103000003),
  (310, 0xc00282c0800, 0x804000110000001),
  (343, 0x88200800, 0x4002),
  (353, 0x200a0000, 0x8000000000008a00002080),
  (63, 0x904200e0f00, 0x8040000000000000804000310000002),
  (4, 0x42100000000000000000000000000000000060000, 0x1),
  (55, 0x800020e0908, 0x20000000000000000000101000403),
  (176, 0x202e0900, 0x800080103000003),
  (51, 0xd00202e0900, 0x800000113000003),
  (213, 0x800202e0908, 0x20000000000000800000103000003),
  (250, 0x68000000000, 0x8000000000088000006080000),
  (251, 0x468400000000, 0x8000000000088000002080000),
  (284, 0x4000000000000000428000000000, 0x2800000000000000000000000000),
  (215, 0x280000000000000468400000000, 0x0),
  (282, 0x200000000000000469600000000, 0x92000000000000),
  (184, 0x808000000000000000a0000082a, 0x22000000000000),
  (223, 0x6c0, 0x8000000000088000004080000),
  (305, 0x420300020602, 0x50000000001),
  (344, 0x80800010082080a, 0x800000000000000000000000000002080081),
  (72, 0x808420100420e8a, 0x40200004101),
  (225, 0x800000001040900, 0x40800000a080001),
  (355, 0x31440000, 0x408000000000000),
  (357, 0x11040000, 0x410000000000000),
  (381, 0x8004000080040000, 0x40000000000000000000c004),
  (470, 0x40010500c40, 0x400000000000500001010),
  (356, 0xc6000000000, 0x400000000000006000004c000000),
  (481, 0xe000e023146431e, 0xa01000a080000),
  (485, 0xe100e0000004210, 0x2010000000000),
  (219, 0x4008000000000000242000004118, 0x0),
  (221, 0xc400e0011404210, 0x10000000000),
  (490, 0x81000000858, 0x800000000000),
  (489, 0x90000000, 0x408000000000000),
  (496, 0x1c00000, 0x8008000000000000),
  (234, 0x110420402, 0x40800080001),
  (252, 0x2001000020000000, 0x10000000000000000002101),
  (503, 0x6018000000004008, 0x100),
  (560, 0x4008000800000000, 0x2200000000),
  (623, 0x2001000020000200, 0x1000000000001021),
  (626, 0x11000080500000, 0x2000000000000000),
  (633, 0x4000001040000, 0x100000000000000000105),
  (630, 0x8000011040000, 0x800040100000000),
  (521, 0x100004008000090500000, 0x4800009110),
  (577, 0x1081900000808, 0x1),
  (634, 0x4008080800000828, 0x200000000),
  (417, 0x6008080089400808, 0x20100000100),
  (179, 0x8000000006008, 0x804000000000000),
  (680, 0xc00, 0x400000000000000004000400000000),
  (522, 0x400060011400600, 0x8000000000000),
  (583, 0x480000011400680, 0x8000000000000),
  (611, 0x4081400100000000, 0x10000000000000000000000000000000000000000000000),
  (499, 0x210420000, 0x402000000000),
  (597, 0x100001081000010800000, 0x1080),
  (258, 0xc0289400d02, 0x10000004200),
  (397, 0x1000100400000, 0x20000000000000000000000000000000000),
  (102, 0x11040000, 0x4800000000000000),
  (530, 0x68000000000, 0x1008000000000000),
  (367, 0xc1200000c58, 0x400000080),
  (379, 0xa1a02020808, 0x1),
  (467, 0x100800000, 0x90210000000),
  (95, 0x4001000010004100, 0x808000000880001),
  (56, 0x210420000, 0x402000000000),
  (349, 0x30060000, 0x800080100000000),
  (73, 0x8204000020020602, 0xc0000000),
  (366, 0x9090830420a08, 0x804000000001001),
  (576, 0xc000000000000, 0x100000000000900000105),
  (573, 0x80000000828, 0x120000000000),
  (497, 0x20602, 0x10080000),
  (42, 0x809080020420e0a, 0x1000000100081101),
  (229, 0x480000024e20412, 0x1008000000000000),
  (314, 0x8020000080200000, 0x4000000000806000000000),
  (544, 0xc000000000000, 0x100000000000d00000101),
  (584, 0x100000000000020200000, 0x804000000000006000000000),
  (589, 0xc000000040000, 0x100000000000900000101),
  (198, 0x80240020, 0x2040),
  (238, 0x200c200c80490040828, 0x4000),
  (70, 0x808410800000828, 0x2000000000000),
  (185, 0x2000200, 0x100000000000000000000000000008000900000000),
  (352, 0x1001000090400000, 0x8000000000000),
  (358, 0x1000092f00000, 0x8000000000000),
  (419, 0x140000008c0000000000000, 0x100000000000000000000000),
  (484, 0x1001100100000, 0x200000000000000000000000000000000),
  (290, 0x100000000000010100000, 0x800000000000000000009051),
  (152, 0x800090082100e20, 0x1008002000000000),
  (153, 0x1000000000000b0700000, 0x6000001010),
  (249, 0x4008400a0000010e, 0x800004000000000),
  (296, 0x1000030200000, 0x14000000000000),
  (295, 0x4020402, 0x10100000000),
  (301, 0x80240000, 0x4040),
  (340, 0x40000002040140, 0x2800000000000001),
  (370, 0x1000000000000a0300000, 0x4000000000007000000000),
  (409, 0x82000000c28, 0x100000000),
  (421, 0x28000000000028, 0x800000000004240),
  (431, 0x84000000d40, 0x100000000),
  (354, 0x1080920000808, 0x10000000001),
  (113, 0x2120000, 0x12000000000),
  (373, 0x21a0200000, 0x10000000000),
  (52, 0x8001000090700000, 0x8000000000000),
  (175, 0x4001000090704100, 0x808000000080001),
  (260, 0x800400009000000090240000, 0x102000000000),
  (273, 0x420dc2, 0x8000000000088000005000000),
  (86, 0x100002001e000e0000000, 0x400000000000000),
  (101, 0x2048800084a0054a, 0x4c00000000000200),
  (64, 0x8000980000008, 0x10200000001),
  (39, 0x100002081000020800000, 0x2080),
  (88, 0x81004c08818, 0x0),
  (196, 0x80800000d38, 0x100000000),
  (211, 0x1000030000000, 0x90000000000000),
  (247, 0xa00080230020d08, 0x8000101000003),
  (81, 0x10000b0e00000, 0x10000000000000),
  (220, 0x30020000, 0x880000000000000),
  (206, 0x100000284000020200000, 0x101000000000001400000000),
  (27, 0x908, 0x20100000000),
  (84, 0x1000030000000, 0xa00000000000000),
  (189, 0x800000012000b08, 0x80000000000000000000000000000000000000001),
  (298, 0x1000100800000, 0x800000000000000000000000000000000000),
  (246, 0x4201429030000000, 0x0),
  (319, 0x8820000000000800, 0x4002),
  (324, 0x84000024a00420, 0x200000000000000000000004),
  (187, 0x80000000908, 0x40100000000),
  (180, 0x680428400000d08, 0x100000000),
  (195, 0x100000000000060e00000, 0xa002080),
  (20, 0x1000000000000b0f00000, 0x6000000000),
  (337, 0x2000000000000060200000000, 0x100000000000000000007000000),
  (312, 0x200100000000000030200000, 0x102000000000),
  (182, 0x9e00060210040c00, 0x4000000000080200),
  (12, 0x2840000, 0x2800000000000000),
  (25, 0x60200000000, 0x809000000000000),
  (8, 0x402000004020000, 0x100000000000000000403),
  (11, 0x100000000000000a00000, 0x20000000000a200000000),
  (35, 0x4001000010640104, 0x808000005080401),
  (10, 0x230020000, 0x9000000000),
  (15, 0x40224420000, 0x400000000),
  (19, 0x68200000000, 0x100000000000082000007000000),
  (83, 0x6820000490c, 0x8a000007080000),
  (120, 0x280468000000000, 0x4000000000000),
  (43, 0x90040004, 0x4400),
  (13, 0x80a40024, 0x2000),
  (32, 0x800000000000024200000493e, 0x0),
  (36, 0x4c000000000, 0x80000000000c8000004080000),
  (54, 0x242200000000, 0x100000000000000000025000000),
  (57, 0x10800000000000000000000490c, 0x0),
  (0, 0x60808, 0x80000000000000000000000000000000000000001),
  (2, 0x4001000030024280, 0x800000000000000),
  (6, 0x4019000080404008, 0x101),
  (30, 0x1000000c00000b0600000, 0xa001020),
  (37, 0x1000018809f00b0748214, 0x8000000403001800),
  (44, 0x100000c28000030400000, 0x3860),
  (45, 0x808000000000000, 0x100000000000900000901),
  (24, 0x842008040420c, 0x1400000000000101),
  (40, 0x880000008830000000000000, 0x100000000000000000000000),
  (26, 0x40000000680, 0x100800000000),
  (28, 0x190420682, 0x800080001),
  (47, 0x800180204200, 0x100000000001),
  (50, 0x60000000682, 0x800000000000),
  (60, 0x808000930060286, 0x940000000800),
  (74, 0x8002900000008, 0x200001),
  (21, 0x4000400, 0x100000000000000000000000000008000900000000),
  (69, 0x800090000000000, 0x22000000),
  (68, 0x9a001d083042468e, 0x8e800004082100),
  (78, 0x40000002402, 0x808000000000),
  (3, 0x8004d880000668a, 0x8e800004080000),
  (48, 0x100010420000, 0xc00000000000),
  (89, 0x1001800190000000000, 0x1800),
  (34, 0x2004600410000004200, 0x100000000040105000000),
  (38, 0x680, 0x8000000000088000006080000),
  (79, 0x800000000ca004d288000468a, 0x8e120004080100),
  (82, 0x4200202820006208, 0x80000000000100),
  (85, 0x4008000000004200082800004298, 0xa000000a000000),
  (5, 0x1046428e, 0x80000000000000000000000000000000002081901),
  (7, 0x1006438e, 0x800000002080001),
  (1, 0xcca000030520480, 0x4004000300001841),
  (9, 0xcc8a000b0720480, 0x4004000b02001801),
  (17, 0x42000010520000, 0x80000000000000),
  (18, 0x100000c400000b0700000, 0x700a001800),
  (29, 0x400000, 0x4004000022000000),
  (31, 0x80000000828000000000000, 0x4000000000006800000000),
  (41, 0xc480c0030464384, 0x4000004082081801),
  (33, 0x100008c700000b4600000, 0x600a001c00),
  (23, 0xc480c00b4424380, 0x4004004002001801),
  (22, 0xc480c00b046478e, 0x4004004006081801),
  (46, 0x40000010420000, 0x4020000000000000)
]

private def stream3_0 : List Nat := [
  0x41c0e04415f356849b501312d30cdb844102634270537f80fc0004b092118c0a41000db99ab362301b82b06d574fdc2241a230000f82020881420d3e37ee1760f1812304ac7a12a6988e49e0fd482460003d78184f0a0234464fbc601186c2460004d125c3d09541e6988f46141e001031ec94083d344004196aed6475bf7000fde6c1157c6001eb3d734e6d27188a1133a272adf9d27a83385f0f1344c51e2706e116f8007ae7a8f49e70dc7a8003d67aeb7df18382c0db5e6ce279effde84ea5be001f1a634d40e0344e791205e710007af389ffcea7a0f3de6be32bee41c73e3000f59eb9bd72ae5dcc2673ce1c2750007acf5d31a6a0d01a6738173201857836d9cc0d6564e246ad14834e20003d47a2ab9c9398003d67aecc2733ff730e5dca9bd5bef401c3cf65af35c895f720e396f8007ae0c417a172c02141c15f71ce4272ce97dce44f20710e4996728007ac12c24af09d200196b30723395ffce5,
  0xaf308334c7989220e58d41aa34d468d3000f588bb0102e494ab85309c8060d0e21c40024dcd4574af02bcc20ab31e44120988121848cb19ea0c9280063672ca38d41a69f49000009c14d979f67eedcd9c857090075b8ae91c5219a73fa69f370a00f418c480a691f572388004d96041218912424a724ef14722e001eb3fc6dccd4220176da0460d0110002244ca1b184001eb3d7022f80e11b76032a84408f09c14d9b1f67eedcd9c86d2bef35e7bd118465c0eae91c4d39fd1312548e4088002844fc81b616c045c5835c1c4001e98c21d6d68711117a84ec970f46c03080035c1c4445ea13b2544b87a23f47ad88610c2000f55fd13f276da1b31242887389d80042457caf80057530dfe0006e6fdc369f083c3ad0912e1e8d81090007f5030819406c08480003105e5819ab6e07a0e00b95f2302244cb6a4c730c2704d3386360d050090fdc8c00036e7104b095230460003d79142483f83105e5801fbb6,
  0x5beecdda2417fe0441f9444d40f47113b022001ebba48f6ec5d94c9012fb4020027e00c01715404c07e6ecde5beecdda2417fe0441f9444d40f47113b2be001eb36d45812a44bf302e510003d7070f809f92527683c3f1429d098c3419e7e805cc8063984ce42813b000f5981b01094508000570d21bcfb13f000fcc4883d02eff531a280d01a63399033d30830850834dcdac8eb276001eb0903853a042a6343085db486809d0241a8172306420ecac80acf8928001e84a87aa9a54e4dc8c00005e0c50b960454ff04188f088388ce18d0a0175f18e200015c37be35846042e8e2000f5c4907f4180fc003d611a2381f918022f802083d9a938d9b9c21a623c8334969e4f8088007acd21a693e1a6001eb0117c00e0448886da708253f208823c0bb697f321c8333769ad209f011000f59f00c21107080888f43434db6bf9094fc82210660605e4a487402d35a413e0220001a8e2094fc82230302eae95e494,
  0x1c40c4141573eca9de13c13923c8962a353a2c4588003286c4270816e4a9c000193ec6c4fb0007acf5c711582b607553cb5784f06034bd4ad290710008606c5b908154e0000d8e21c4001eb3d747286c248462885d4c4a5378406c3388c0fb279e0af23612381ecd710c8059983113e25112a9a00086dfa8310500acb51692a80880f19f9248e40002c05a5810d80008e11426176424001eb19460a9704342933e13840b340707247912c548a75518b63ec001f7bfa1fe724003d72a867c4608b0fa840b00007ae2084207b41a550003d72b0e540f0e272e388003d6092118baaeb08b2412e08c288001eb2bf6dcfd42282d0826525ac302b6388311444b86bc4b886948958710007ae3889da184181ec710007ae2904b89f41a6843d93b0004ec710e2000f5e0b4132128d8a2000404e643439a8e01eccf93b000140c90640c63899c46e146274d68e200025c520a2370ce84e8e2001324aa00904c07e6ecde,
  0x16c001eb0646542512b3390ac20d341ab130da0003d67ae55cd78974acce599ca414a20c1c3fa6c50a04eccb4d06515381e212b15184ac17b29db3000670154c902203c6d5b10007ac560adc12044059839873246be5205512f0599c33313a0e2141011fd29da40007af0f650a0e418221830007acb7c2082907ac190199f1082099a1ab0ae28975b3399cb7c003d77502321e88b922821d54249a0218c39fd04419183306000b08cf87b1052e8d5adf000f5c4643d116841610000560b5faaba000f59eb8e26debc66a30505b338244299a0674629af77604c0b3ba3286c4ad9f609c0c4cf88154eca99a064070ce91c81e33723c7912c548a75518b6572001eb01402e00614b0782a276522689528e4003d787a229041f6000f584b886092ccd2b0389490a1f793c7b231499aa3202b30188287b83140021b472fd40b02b2a867cd108b1c4001eb3d779c0500fbcd534dbd78cd435e0b424c2960a2184b99f,
  0x2c644c38640ae9a1020384000c5b989d106ce1971ab134a9c003d60560b4ceb326dc56d4e95840a0e01101633f058ff99120c1a55206454e264428a47c68a14e8006066c04e097670a9c003d77f6d1519937548001eb23953acc81402b0620e0feb3784a1902737211422442ce09c28e40036e2b622843016360a74003d75340b40137247302c4385736061ddd81677456e47831472001eb88a112db9354e80500c531bfa20d39117aab17ca68003d75b2dc974a1075e1381107c01098cc3b0213015d35239000f58d899f0f6210414ca3561041e8a2406ccdff2eb4ba15cd88007ae1f5d408c1166d646baa044219b702b062dc90804107a80c3486f40260de0bc2362001eb3d716c124231442ea97175bc202606c4607d7826254d2f29952383382f9ae105008b6000f595caba05eb7e6a3056debc5834ce0910a4cfcd0848d2014366026650d8aa709c205b43346740e11c81e33723c7912c53aa8d520b6,
  0x266001eb9333620780c97033e6983d8823562884c20c266001eb3d70faea04588c7545c10804107a80d9a0690de60cb80000560b55fa0582a120341802e0001ebbce040571e684107a80dcc8fa33e68845933000f583d882452e687d0007501f6493aa03c61c710007ac2d8248462889712997503204a4908c3120897906731014c5b0007acf5d5d0b69a8971b7b052b90a41101635e25c432d46e06b9ff05d10a20de72544d6f365243097ae39c78b6000f5c7139c05ee6d6f8b6000f58588b604c3e8248464b894cbac920fa23045c8e04405a652f23610542083d0f080d9986d12896c588007ac6c66a25c99c1226642933b3411ca9d33e3e99903884a139b908110a8a018be36dc2907d0007acf5c7d08110a69932bc2026139e09908181916802220e405b9aa305e0c499be92e03e8003d76e4139539b52b6ae418828360fe87d41486c8c0618fa000f584b1ab1389a02ba5612e25131ab9000f5827822,
  0x32628650000f01e5b83e367240400067670dc0324d840715c898df2804d87f107202d2d2292f221059b3b651724908f8ca56c328003d771af09a634e7824bc7ea33406001eba0c41c220d10007acf5c5b3b636a688d01b11040ac169703565602313379ce54baa5479ae5c2820b13ae6977b9904480cad83d266001eb8a211a830da8007ae680aa0827386adcd9b1000f59ebba8116231d51a22668401483d410cd03c33312afcd1739b738688003d67ae5c1080410520f5042036682183486f6dc60018bc2402f04d10007ae0ac16b6e40a5601fb95734e5dcc970000f5c1582d2665601eb95406e5dccb9a07e83169bf31f4e6dce133000f5d074b82b6fcc493ce79b2d097b4c68c400998001001ec3e9a016c001eb3d7162565ca8b672e4cc248462ea9712988c91c974c00530f0064c44920442c4003d62673512e15c0910a4110160413420acce6e0b3c178316dc2904b9b00325ac1c3324080b42bb34,
  0x182aad1e0891104d99d0aa000f5a090150446256d8500a655c3389640cce20d0384e01ba5ea682544bc44b606e44b859b586c62a8728a84e2ab8730c16c82a8001582b70482805340c0e25e92a25e8fd1e8fe452001eb2df062bc9342298340e13823e52c570e492a25e3c9b00b36c6aa8538ae182abc7900011223953b3960e19c111892b8051790002b68a81108911ca9d83adf000f5847a9d4d08a51541a0700c53823e52c570e492a25e3c9b00b36c6aa8538ae182abd4e80021e45085a704e00000a8223132f43392a25eb7c7905054e20442b2c94729d1f23e00061d6792e5584007fa405be001eb08911023953a2e60e0e01129d2b8ba41401403c55d4e8007ac14029a6b54e000adca202ca740001f040571228007ae689f988f79cf3505a0d1128e4003d60560b4ad9586decca698160440801c3f33441f03f36e45a70c2308811c5d4dc10182a328b598005e1ad74337671099a6b4f20c810000ca,
  0x1bc118ba8ad2b65726cb0c15c09858013300139b93142962a8000e5296760ea0d216000189b6f2362b8003d604405a0a9b810e2b418cd96e6c302811a290c40e406728eccd9c1de0da4913428a2922b4003d615c56017ae86e61e4568266e4628448674d0ce0368ad000f59ebb6f31219d99b3807106836c2644ed3c40b72212d40a01361fd06db08b015a3b9b027825e37d17aad2202b40043d6dd020188289b23787315c04cba472c0b0261a03698b1bc001eb0891029a1318681cc000dbae910e394000225d0dcc134d50d698c40cda0de14cba9ef6121566114728cc7141a84234378e78de00012024c08166001eb4d32b056db701d02c118dc17512c2b859a2c6662243c33415c0001c10144e5ac408196e42cc0041231214029867592819b801b0705ac570007acf5de724560adbde684908c5d54e8f21068a4188281545700a1890ceccd9cc1a0709c0280533924a897b6025c2cdb190c4e229c572af,
  0x4b81642d1e93d72943b070056678ac019154001ebc8c7fd33cf3831730561cbb95162001ebbce736f35cec8415a001eb3aa76c94c550007ad001090b17684ce6a0aa13c1fc3f1a51a42b44188f35a2c0112452b65701882b0500986f8464acbb8358780ce600c501213c001810e54c637c409801bc0486f8007ac1ac344d83e2ccc898e72281381c2916b4dc886081450394001684c6db8408315d336c6f0960aa049959930e437c002e95b42586f000090125810d2000f59828460929597749f0ce048c48b0000f59eb9ab79c915e6b6f60a0b4230494a8bb8ba8ad2b65701882816005245a2e31255cd68810c807a19ad015a0001c41a4e07249792e6c02c0003d60446b44748b4549a01c03147c2b4003d715a2c1e724579adbc4f02d13c001ebbf3356830468b0000f5c4789041e8301888d2b66b4110ad000f5d05a0d13c2344c9ad412089c795b71c0c4ddc8a13c001022390f82cc3f1a515470df9883,
  0xec1c0ce933000f5cf49eb0ec1c01599e33a560ad81e0a81d00b191220001eb3d72184401602907a4cd159360ae160f02050c20c52d4b31305f873822058001eb9e10c2e192d385102261c1b721ce55c0f136000f5c158f22b0151cabe772e4cc003d72207a4f586c3c9348880007acf5c1682b1e401cada5c6521943a02202c431bf4a0322df4f486b9a4790880007ae1982b2593c0ef5c23ba706ef0860007ae0b415a052b0e61cab971e40003a8660e6644770003566b4418e7000f59eba5c0b21692e88110a699e138e024f05c83914b67902083d0528acab89c0326b4c70221ca001ebbce73607de6b9d2b2fa9cab9715a001eb8ad162bad788590b42a8729e73d2e602082972ee54b495802c0c4bccb31540003b07033c67642c831ca001eb3d715494e52a5d0820a5e1012102214b4bc172a065143973140c41e3980a9018f38aa000ea9db2eb1be001eb3d7744ec0553a17641ecafcc915ae9458aeb,
  0x708e99c1ba73221559b20081621c4422a106c104d0b27df05a140c499a318620007ae4d9cac0b110e5dcc05645480041b041342c9f7be282c3127213600089d9d0940aaca89b0000560b59a933000f585b08c368ea8129102eabc022110000f58241872ec144298506db1c01e910000f5a002f06db0a42403d070278d9a459a13388818604c6d04488a4d53a1b726307c0a05929a952cdcab8859bf3844f0007ac4b07aaa39c82c9558b2000f59d507c6dcc081882b0503946f91034856444826602440000b159e099b90899bf384880000ae13935263130394003d61542c5229572b205c098266e4204448855f06e9343399522547ace4554aad528bc1be001eb01d03cdc9680890ac9a0588007acdcd6788504cc04550007acf5c5b08b1192e0da3aa420a9cc382b03c5604f0007ae0200389e766ed5d399f75237c5b0aa15a2c5758e50581682c9100524cdcbb952ae5640b02631c0b0003d7730f9cf3865,
  0xf59d507c2663102bc0b4d4224da02404a5640c8df07c0a09b4943de98c2a89889a43c8a0ea5283100005309cb1c9b0007acebd9acc344ecd80441a09c3942985558ed5cc882f1c8b19aa05d128c006f8007ac37db682404a31261b6907c4d8620007ac670da2ca0bc17444ce84d498c2b0b25a06381f0281beb4858c1659e41881ce455637c003d745a89e1408720f39152aab46a2f8c70007ac0901295c2b2db40c8c407c0a09b2d431c225354e10b8bf16785d188000c70959c2ca844055674638003d654ebf16785d31c001eb04818c024ac85c0bd02d3419e5f82240c883674b79740551302552f936000f58553730ba21441a6b18c0019a8c442e864440c4000310448851029a931a27164b7843c2882c0bdec90799a310000c40b814153c0b4d480841a276740bc4c0555d097c4a8c4000f586205d4d620db982f80c8093085612ccd8620007acf5dd800d00c0200136d6002a9d902705e0449b3a4,
  0x608d60428a7000f58d3ba813c440d98ac5e0128223692ecea83e13314e0a41e8411becd5159791103b04f00075e01a61a4505037cbc8ec10e2212ca6a98415c5399e14e000e410f6b4d6c760ec000d45a90ec39000053baf102019318612f0964620876b4d6c760a70003a8878e44ea310000c4674d68438881d8ca911a6f98445853a7914e0007510f6a6310003d6090310221766d2ea83e1331580a41e8419c6b919a824062b8d601930ba1853189a1289b112083158000fe1fd0b864c003d6986914188281be7d16085d32615c3626a57a98c44089130074da26c89a0904190f1d4ba14aa941282b076293158001eb19e04a090ac8193260e1719c810a225b9a6a0b864c0033a10e2219526a0c217131b7313420d361c800064c428815bc64c0033a10e2219526a0c2171639930001542b1ef1be001eb4d448adb41c0c42ec6160a85d04a618da01711222a7426a26698c348b23201916818e03a0a0ab8c4,
  0x1211fdb9ae80b80900ba6a3de224440625c9136444c421645087ab12345246aa8d24a001eb36d5fe0e1228af21645092b556d25d86fa063e875c2e9168c69b0c98909891fc313045d0170120172412209280003a37d60a06001229034d406a37c2b9f44d4174474634d8ba263cc4048480eb9d7001228ef05c0bc9a8ce49711c09174206000f5853b04602214ef00024a2a60a9842280742e95c4e43a4928003bc760c98556e207492b3a09c14d00925000225354e80b898c312cf24a090928008344413505c0ae2c4ef19e24a174ef0002b255c0ba04000c116792524a001eb02504829d67ce10babf0ef0006b4d5e338af3b064dad8640aa6145780010e221119d8000f58563358ce1122a36d48a0e20d0a9354680480e71d6095ac8530a0678548002ed30c560002202b13506e0ad054c28eb0c89dd398a91520004488e7ee14dac3031d44400020066c1384440b42e17053b0310ad65820eb15800075025,
  0x7a630d6b730042206a02738a868e594724873c1380029246ca42861aa0009094c23e534ef9d11a8355468d4000094121594ee06530b734ec1393c12123ec60e894f236a24a780062253ca328138a46d3c00054e14047a025d00bd3b8004c2dcc4a3700d69c89091f630744a791b5129d8000680da8013980062253ca32815047146aa72000c458814f4e2000470904549bc004674b64411f23c42e634179de0483a8283588c62157423c000f587582531a15c29a686b22392d80047c634120ea4788f0003d60ae14d3441947c001ac0894553a047a6344edc0310874ecbd07223c000f59ebb6d754ea0d509096c23e5c20f3580c4178269866342b853404f8d3086345c000ba98108875c003b60fc1203f8b66044cc54831050810929a05dc75c220df40c7d0d685d1069b0928007acf5dd1bc85febb9e3a4535639c4781e03a818d60171bc2053184e320b402a9d7000f58928446d25d86fa063e817631a6c,
  0x9c53c000273a20a018a0438a9d82ba6a816238448cf04a0900c94f26c7bc138007ad229721c45d20d44781d4348f1b98170a637cbc49b98499263c8861233ca328319e001eb0b131a0900ca3c3be53d7e0720a0da47333a65421d3b00012023d7423c000b1d6786b3be001eb14f5bcdcd7408f136bf153cc229e000d29c322e74400302408714e8a6a0ae1585898d04877cfe0502f031226c673b0714003d691518d7e2e81207f0001913fa312339df000238e888911015c2b33a3a2001d78033f87bcc0c1a8ce96c881ad3a2001eb14f0aa0d658c8a5fe7143f26a0ae2c4c6b0404cba24bcc20a07140008811223418b716752280e85747d135b4cc221e451364c76bb310e28007ac238498900a8bfd352fc0af308280631626356782629e001ebbaf76130db7335765069d9a3c4e6cc20588911ccd913a190aa53ca11c45d214d308d504e074aca0402e350a691f39e09c003106244886a00011e234183af,
  0x122ed0138290820f5b6844095001b497640837dcab9719e0c415c8a21eb891588e66e890698f51785e42e05e3267c631c4b5c64f88334904e001eb3d720e074d6887112b90840246948c1740bc176251540bc0002d8d8baa75043c003d67aef95cc8cf16c3e8413aa738ea1cd9aa19e001eb22b66ae683f8cf000f5c928913ae09e0004a0882b1750310500acbc2041be818bc8cf16c210d8a1011609c000cf21ec0c121c547833c000851026b5318612f62a226c673b043c000e421e9d53a26e1502a0003d711a1f848a0c122001eb3af0109b26117b18805626c67354760e28009145e0003d67ae53c2bbaf761229021793deaf931a6a006eca6109911a23808c634d86b57402b110091720cf98a080678007acdb4c603848a8b85b07e0fe4cc139aa340240478e7358098c694f0ae98d350992f00d48ba0402e0746f027000f5a61b6e5fe8002981703e155308965d2075020d429a530edb152445e000494,
  0x20d2e4ba8446da6301c03d76c8d43d87d354bb5e722e79af89ee3df18630c004b846a000950f3256a61170002543cc7a29c38a001eb3d797eda5db1541045d5ce3aa736ea0d51750005e448cb98a8da55f9f19867ccf81c540c5d43707104805c0d3b692e1fd360904ae49916c641104ea2d9032f2001eb3d7104245d7b7b0820b5bd1a245c1fc408893786fd1601d070b75968960d2982400627b73219c91b24e49940126000f59723720701e834b393fc0bd170002b25700e206000f5da72352744e8003d607a105711f1000f59ebcb95fedbc20cc33e65d43abb60ff19e343d81209bc4281c738571cd824384714001069727165fabf3e0ed8ba8569865e41481c4085e4003d67ae2442218c6daeda6983807a1fc3d87d2112e10b9aa5da9b1e73cd24a8950009909cc041215c2b2070e28000ac81416c287de4f0928002543d19f90800011c2284c2eb2fddb106000f59d9ba734e278003d67ae8492089e,
  0x2dcdbe3390b8d05e4d947f4eb311162e31120917216e0013082f1ef3121bc541b2000f58d69ac1d63a549179000f5823a6e5dc61405ae8049315162e41125b8003d66e8006619f33e0bb83718701802cc2cc24dc0b1b78c3384214453058cf1a06180012023cd107f81119e340c300093527886058001eb3d70220b04f24104e024baa0418669c3e88b118ea0da3aa2f20f4208296da5c4223950380600f3973648181217e57e1d4189832dcf1616bc404e001eb3d75c625103a087340adcc9f040c001eba064200915d179000245da1790620a0158c3186001eb1b38a87c448bb46d2818bc81a0620a0159784c89ba4ba6c1211fd180170488115e4c5038db560866408001eb3d73826ed3a881988db57246b25afe884a384602f5180003ac72c8da75000f581817d5c4b98bc01a07131262adc3960788d1c12d2c2c0a1477bc704000700e27d1370007acc157f817408af00e066582990004b92ea001eb3d7,
  0x2e390752cf6b0174871164e82a0000921261fd2b9a23640012aa6c92e6883e13e0000c41417849e9b26126e6dec16339b28d0f60428188c2b14cb01729eb3c5405d150001eb09011e3641402b0625e12793e4089b823c7f40c9d6622e303405ded9272369fd3d1471b2001eb2e25cd31406206000f59b79798ce42cd947f4eb311162e30343a4122e4102224d4a921d6810003d660a9ba3f93e5c4b9a6280c27c001eb3d74eb311b6ae30346ec40ae40191adb992d27cfe91890917a8e09f0007acf5cf81f39861b92b9a20fedb9279790e2811033705c61e81c4804ea492409474fc3746ca8880c199ce1847363640001704806893206000f5a322e245a0e04445b274320818be172b9db81410f52010202f5ccd3482a04000f5e031fe4c04e25f482464490801d68af1655aa04000dbe344672f20006182b0620a0bc24f6045b9364c24dc7bdb7c673651a042c6132261c0b85759e2a02e96e000f584808f,
  0x1560fc3fb9a76c330684c33e66c8f806e15600022844318340003d67ae0f420b6d2e2111ca9f072ee64660007aedb855cbf49e7c1db0821089b23082f9869b8f9cc23121b80b8cc1163823721029c0b5669213a4c78a50ab000f59eb9aa4aef3937bcd198001eb3d707a10414ba02e2e7dcab977323e9cd39c05f26a1ba07418e6cb50190486a9c1ba870aea9c398029e3307030c0e25288e27b3ac7546582f000478a711f1983613f0d019ca1ce7148198000e914a2907693e2871983300030c626528700007acf5c228446f0db4c64510700f5db3b721085d0ccb80fa239361aa5da1742f3ce016f35b9b0424a8961da001330c260b0167e090822ce6e05b80a8947ed2d5ac9131d04387035677038c86bb951ed79ed9302a454ca2b5f5602ac558007aefbd1c1002dc00016cbd1b2001eb3d78a87c4d98912dc364544c33e67c09f06e0e3308d936f60b19d279797b09bc428187380be30983736648a79c2,
  0xf5de73cd3fd1608023246c4e45400030e6200d031000f5976a570ea0bc003d71122210802e000f59ebb7e7600c01737d76409dba801004dd84f4c94825d45402f34e2304587d7506d1d500a0180c4228441a10c1b683d4211c01582d0bab2cc302404e001eb8313e02ac430bf05233103b9a062000f9cba0dc60c34a5f8e01905f8007acf5d91b6e1040905583d0820a46636d2e2b8dcd2071292b8c385c0ea1bd2f0ab000f5d9b36e9751b9362100dc1901202d30661cc406c4bf2a84a03895c5c4558007ae0c41402b410841c488607a104b896a72ae0dcbb8570e7bdccb9a41825237cae30e170378724bc0c4003b41220bc178007acf5c558310500acbc02f08a111bc0d06db145db03807a1f65c1aa5da9b1e700b0ba179e6acd59edcce488e2544ad0ab3e430a604a0bf182a79200ff05e001eb3d797e93ddb4a68925504249773926a30a087360284a1aa37422dd42107540bcc09803de18417800,
  0xf58d38f908f1f8151681751201a9f30ac154c78f9000f58b336a5da0a8b40ba8900d41a1f32a81983ab2349624a081ac498e480d4253201e87c8007ac04c0a9ac35427c5d0007acf5c228446f03423ec71333144151a75da170b443b0af095b939214d040d60138900d41a4115966ac05c1960824d364c09831e5190fd26ea6c5c0007acf5e2a1bf366f61b7c6911a11c151681560f81b2e64488a22400b132250099c26e51c8d607a0f8619278fb17f155f090a4768cc5b8b82682e87c8e81b42dc001ee3da1987d80029248ca61cb4f4a00670e8000304a8148570c3c6d0da00052491b0e1c600159ab2286304000f02588e91d8fb17e000f982f0e22244402e92edc83f87a4d916db70f4150610c28750cc0698426020b15c558693fc0d0f6c488baf84558007ae2fc1804007202dd025766ceecb239f1120b9dd3e1156dca5fb6f8b81c4c28ab000c54a61d43a71645f8007ae7b5c2383620c54a60ab,
  0x2005408c92256ead05a0a800115cc13150d24500000a026068b43722c638e0418506a02c540311dd1903731a244490ecb0e236438003d70f4dc80600a2ca590858ff308f380abcd37301a4112424649cee10d0002383a8661d09824112424e770858007ad3101f1bf4eadcca60750dcc687f8006747d03d0fd000f5a1eaff6de5e47c87588e7ccfa1ee6e20a02e85c4d93113a94d7b4c640a80b2c68f0120f900059c060f91f2001eb0e92cedb4064bc0143e44c9654dc11e4ba5705e955719f43dc0903d05c330ce80a8963723a4003d660e1d4fa1ee0ba1724b99b5c60907c8001f259074a6e08e92c17a553e67d26207a4ea535ed4813b849c748007acbfe5bc652f319c3a9f33e87b88a10b0bb25d481ac1d23a4003d61f202823aff96f194bc8753e67d0f70280ba58e4b8133583e4003d65dc0bc0d1f43dc6b02ec971f2000af469170001eb8402c8599c700a16ee405c0f91162303ec714211f0150b7,
  0x7aee581bb9516e2a11a90d21c0a88191c35469de700b1d12fde6a4f496248499ac35b254780f3256a60540007acf5caa082354f35e711c00127236c7e21c001eb37808a11068199971145b685c8ec0a8819a71d0408868007ae2303e88b42040c003d67aebb4d50570acf3805bcd19a2483f893359254d6a2e2040003f4ba1d0001eb26c0ba3a0531ac028408b29968f2334b182868cdb87a103982d00668007ae0906922e46d304668cd0000280d1682c634a3c828980801a34c1206d00810006e4028b2c7968e3d866acf07cdb99f9041d0000848244803488129f5582d4668007ac6fe2a1b37b02345c02a1d2220170890f893c7ca6e1fa16536497150db4b3ae30ea0923636e150001eb90d6e0438b2964150611e7015016f347f9bc3fcdb85a0246e458c34b1a244490ec91b4f49fc668a8000524a894c3942d0003d70ea19885ba02ba9807433973e0f9b702402e58c8a00b15060c780f425a1a51fb15,
  0x16ee408682b1e60689808c0fa22e389b481a11423b923e61c4ff497738701cd88d384610410660582dc003d67ae6b0d38a211e29a4b892354f39e6a25128484228713e64c0003d63fe81434a5f602184908007ac5a0818ba34e472240361e6068d60a214c249b924f09c114ff90d000f59eb90d19a8d5c783871cdb636ad72cc1104882d97e40c8e16735493c0f3ce1260fde69a9132834668007acf5c87235748335d302b05a5900c00a23e2303e88b8dcea2309b412518dd533630e1c8668007acf5dba23534e6a848bce016f34d6a6f12647c003d67ae40c8e23534e6a848bce016f348f4bf0fe114220d04d8db57685019a060053042d09bc0a8352c6334004302ca9b0668150c8648668007ae83504a0b132478003d70800e4b216671c060050b77203cc1a82b2c440cb40ba21a0007984508e7ccf806e0e261cc280b1e6001eb3d78e27fcd3b92821044d5bce016f34d6a6f1263cc0047c8fc2dc003d6,
  0x7087f9c1c5a172001eb0f31f26fc66bd81d23340001c03a43461b020503e48102423e241364c23de7b42f05d30e7d02b0f9000439824970bc1c8f711f000f5971ae807c4380003f1261fcd682e21a001eb1632ce0541f17849ec080ba3c38420442ade204001eb00a2c659c0981507c8f0bc1c24d893c42cc26087b42f0f90005a0b280a1e6001eb1bf7b00b8448880f893c7c8fd08e9b89f49719a59079b720f52526b98230602c668007ac0325e0b41e63fdb69720eb1b0798001067c1b706e04860cb93700d21893048224849cee0f3000029b907a6e135c1881a016614668007acf5c668b746a3cdc783871cdb4b8c6d5ae5c82202d122408819672386a81224b0292b64c06116e001eb10e1e60ac169640144344607d9546d25d1212043cc0013023e0688680008a9b823a3527c408003d67ae40d1a9a72386a8743ce79a47a5f87f08a1106826c6da6642f1021e6001eb3d70800e5ba9712c8dd9c700a,
  0x904490941dd3a0524008007ac02cc2984030068e01ac112220e10011560acf98010001983a80130a9801602b8ae218f82e58b62ae321051f6589f0c5d156001ebb840687f9c186962f2089491d248740558007acf5c2384a6f60056cbd81e66fdbd0cd1d22acf90010000a01f1691f62fe2b3e11d20004687e5c00606689345a10a390f310a075911870dc170f70cd000f5c66ba330af3805bcd30eb9a2383e0dc808668004dc1c6239f33dc1082f0f36e6074668007acf5e2f0b971f0b41c38e6dab88169670182f8de0c378925d162e31320906684727c3a4f9b6e0ea6c85c8001d20a03a8fb1fa1704b1ef3721840a1821d2002362ef1fa2207480095ac15e287f19a001373070bc1c8f70c3000f5c470931209b26126e60a9a8120be1f6625dd3bb17c0002e05d3e86202b0be000f59eb8cd0560b461cc33e67c0b21666de1b8050180349b8d91bf7b05ce4ba578c8dc04413a0f516ca08be17290d21138,
  0x1d20003705c3dc334003d70800e4b236f71ce41c8bee3c81c45c8007acf5dce3cd736f3cd53d0170000318700bb0f0f68b7000f5c3385f0f07b4f73847750f1c1bbc0b2ef52582f4be214558007af1440c0ab0800e4b216671ce41c8b933c914a0807f16e92c2a0560b314c0c0007ac1cc368775db14c2a8b7000f59eb8e846a6a9e739b016f35ce8a873cfb9c838e2c8574169e80f0160fa24b5da1cc558007aee3e16837070e39e1c8b3522a0003d67ae0611a9aa79ce6de6b9d976e783fcbf0ec2a0f1a6285af0c0c0007ae1a03586a3ce665e3bc8150001eb84c0ec1dcf4876000f59eb840072590b338e720e45c99e48a50403fcbf0e61b43baed8a61540c0007ac5d5208a816f150d98b81720e4201666de590238cd0140044709312093d168850560a0e10f32c4054008000021c4f99ee88e0ac142e61e65885fc567c2004003d692e0057344707c0bcf806e30e0c40c01a0f4702630896021993002c,
  0x8be408003d674e2e1bbb806f2e04f70cc8a240976aff0b2330003d70e61d4330fb7090f1c18590e25ecc8985016408003d67aec85fc3820fc331b6aed0ac1542c9ed3320d5e400e78e6b5378cc000f5c398661f6935c23ba77ae0dde0cc000f5976afb0ac2ac003d67ae1041e83b3e25c5b6b9501c0f1cbb7774ede64b380731144403226426b44703c000f582204a0971b4148ab08e61c748759c61f44590219821a49b6e4a00e4159545c80f23c03c000f5d04207056e68660cc000f591082b3e01bc2e25e204001eb2ee1446b0079aa30a2083824c1d2001eb01859701c15a211090e45321335803cd54ce12c931288df156001ebbe83dae3c30b8e328060003d67aef9000b7774ede4d3ba91700605cc418bc3cc668e97301d93739772af607ca57156158fa001000f5c668b84aeea82bcc30fe7a0158438cc3e4003d61d2bfc748007ae798f38b71e6001eb8cd730e5dcabd860e02cb78388a113c3982f
]

private def stream3_1 : List Nat := [
  0x252001eb0478d2b88201614dc03cc291f0004089804b0944a4749343dc7ce0391f204001eb1340cc4e01582823884d0a0961466a98100f12e6b09a000270db89c00008e3a4748007acb2c2002d46a470d521401e28cd624d12e4e0003d680f0247d9ac05003cd519d9701c4202cb268002368388e64c00002805647c8e11f000ea03e88c206ea8949ee3e610c2102b8be4a4001030ea61c0580c30b32838c46252001eb3d76eadb5bb038204bb42304723a414f9c0706a47c8e0420571dc810007ac12024b2542228c5002b6046ae1500f35847c003d70aa15a57bc878e7bcf803523a001ebc3e3dc1542b1ed95e0a1e44c378e414003d67aeea03e903116231d540d20a40a039ec0560b4b638e014e4180b923f21303d07130c61407902000f59eba141051848284809261c2f1854d6f3807bcd30d1d03602b3ea414003d67ae9760182b05a5b1c700a720709c900f3f26183d1050007ba0384988e7ce3002b,
  0x854255c22f57064c0003d65fec90258834b0c1c2b00e3364c0003d67ae1d47da5970825dc19ac32203c0700c35463cdf99012c15834a224a4264060007ac7ccf702805701ca28475dc47c1c03e2910900580f30e6b066c2a8422682021f3e82703d26749c2589811f000f593705e08061d0f00e1306fca40007acf5c8fae24427b8f98400507d1374ce0f402c079873583361509b376f08053c15a087c0a89c4ce2844b1b923e001eb3056df0a8201ac3e803e67145000f5a34ad5282001d41390ea50e1eb6f28210234c6a2720002387142461e1200b286001eb3aa8a861cbb00e0166fcc282e0e20b5b79410007ccf7407268c15b788a10c1009c46a8d24e40002b0508749c0007acf5c2391f3dc0a015929268b8910840112f74450851027d13700e3792f03d4ce30ef09680cd78205533a1f3722589a00008e0e223c604dc7d0c287a0164c043a2243e2049a00043a21440adb9780556813000084d0a087,
  0x800291a8e81266a8d681012e001eb3d76ea851bb0a3140ddcd53ce02003de69ad35827452c2a12ea9dc23833246dc2a80a400b321848e4d71e5a38f667a4b119135180a64050002060b415acb204001ebc7d8eedd5bb04c000f59eb902016db57f8388d213023aed23e124f71430e21e46698579c03de69860ce7b5c20357066400516c2da4bd7d9302444918b00b000c6986949260001eb82d790f1e5e8f01e24bd1da3d1fc4bc0011f3dc7ce0393423e001eb3d70e250cc28cd79c0400780c79a47cc31300f4c09b703e06a4e49489813499a3108323e001eb3d706add1d021f376e7c4388801484d33301988c758694b272001eb3d70f82284302e2706fcf839572c4c0003d67af25e0402e5f6999e409078f1890103e23e0001502b3e0030003d67ae12c2513928247c33075286dbd8284005a02e0487f1266b10726101e258d500b000f59eb80c26002c07991358eee153ba016001eb3d799cdf0d5130,
  0x2f625c003d66dabb41c3aa0fc2d83f9a035a6dc0e88144c0b4200f01ee1582a9974c21407b8007ae7acf204e1f8000780560aa5e87b8007ae790f59e90d83c0003d67ae299b6aed0701682cbaa3d6c043f0b60fe0b4d02261022980004c12e14827c9933c1d8530007ae5555d9f30be194f497b0661a8f20970001cc2c87130a130003d62e8b841682a1208acb788d03a6b41e0007af0e95db7b74814827b7a74c678ce3a70ec2e24c80b000f59ebb75004dd80080600adf5bf83c19802c2245408ade1b6c51070130248465da40c460970540b4159f92e65b027019602004003d78a30fe2147a954dd1bacba06a859bb47712e001eb3d70984097689707c0d4158f680e47c202351d05e0d547579c04007c0a79a6b4d64af11c299e426654ef1d679df42b1144a1fa1eef899f0f00980007e0f7488d109e0f70007e4fb84e0aa7ec8f8007ac84d0a0961466a8079ac8542984a0d264f2387b0007acb2db702d,
  0xf59eb939050bb5b68df0ac1541f396880e54be141000198398a62fa5d82c139000f59eb8435dadb5d503816c1c02a8560b24e5341e30e4e78f2b9d07ce6cd513411e2403f9ac4cadb8130990b0c04218007aee44270a672056dc70202d64e4003d70560a0f08a6000f5cf20fc7220adc815b71c080b5870000144268700cc1cc2184c932914218007acf5c531e3960e79ceb9b3544d04789035809821b7d6fee01c0b827f02d83f47534a99417858102c0c2180027204cb583e08659c218007ae55497bba77aef09c8007acf5cd39e4170df4f1b7f0e4e00fcb2705a3dc508a012c9849a000428888408f7000f5dc7c2d0700e41bb8e786bb02b3aa7e22d92d265916298003d73c8e3e168380720ddc73c33d2914d416f46ae55cbb983ccfc4382654b4240380007acf5c031a72ac080d509011e6b0130172aaee8143bc14cef47b8970a2134979e40640e41e4b8064000330734929803f12f00025c33073,
  0x2ec514003d67aebb5b6aff0701642d1ee3c87adc039105adfdc837d71c5902d0007acf5db69456d2209714410805bc79b95730e5c798007acf5c2884d28ae3e1683971cf0d1aaec5c4be4168590a47aca28007ae78cf20710c84d0a088f1202d91aa4a080174fc945000f5e2096f878f9dcab972820002083d076f90f897100a2d9cac96086001eb3d70120c82083d0520edb68433402b64b4bb72ae74b7b9b064001eb07e1008805680028210c56839086001eb3d73545bc4188272a8824b4310fce14d6b8301c554a08007acf5dd139b03e081d0b9d358e7e5db9e7d82d8f18684401361617612518c2b05f2fe10c003d706410db494171f0b41c03906ee39e1a453505bc419a903a038ab032000f59eb9413c8b04f7391040e01c81aa6fee39be96b34e0ac1408f3d6554d6069706099c296770d0c41f3958805f0a08007acf5ca095b0406a8b5883104e39c83ee0e21903926177a254d6013578ef1dd141,
  0xf59eb8f31f2520269aa3c6e6dcf39d1f20005403806e084b794b000f59ebaed6daea81c07f2903e4d52d2736fadce82873cfb1128571329ac7c8007ac23d1a9ac080068b2148000f5de382a7923f1e50ab1f2001ebba4576da5d30f3753105ec0b957a2442d85c4ae158f48b70be3e45b8007acf5c4107b3552edcdb9d1e6001eb8f3736e765db9e16d104f33ea72ee54a285a2900e01c97201e051f5897050168003d73c6fb834c2c7207a1c038e05adfcb237d290001eb3d728a134f1b8f85a0e1c73c35c4be4168523d0514003d67aebfdb68520707a1f702b05ae40b9b8e00c590a28007acf5cd50f3070514a4441294bb57f85909e3f1f702b05ae41c71642d6018798007ae134f21e30cc1cc389346df0f0480403c02442b02f294001eb3d716c27c50235104ea990040428bb439875098240269854947e42e948000f5db4882882168a29ee3c8e01c8b7f720df5c70b92c83c0169450001cc2644f,
  0x482f90ab01c06e1162a0441a0665b6aed0b80e02b8562906a8108157d6649dd028778800039540f60b504964728e39c939000e001eb8070d00a84988e5a6895989a32111e66089446cd19190c0190a6c038007acf5c03ad211a8b86c9640346b24bc794648d09b807000f5c343c7054f24401a311af2de607f44a9b1b70998f2dc9a33472081a0003d777c121e007f1008953622e1291e51b3461922d4642a1100000a405a000f5db4abb06e5504107b0540ad059f39862344702f06e001eb0f97b06fc468b70b40e01b96f06e001eb2ff5da11c7c8007acf5c2d1aa11e6b00d16405a1002c8b72cef1c123c92f8f2c2e3cc4ae1fc23b0516e0007c86605e1642b11d31e05c2c8007ac7d0f99bf0bb3113a94d29876c7c800746014b7abd5761712b8479860a01f2649142dc003eb042054141f30cc1d4179920b2168003d67aee9dd48b806410c2d0052ac69c0e14b16e3e62094573c13dceaff736528d5032,
  0x8521200b9762aa5ec140553e60f0003d607811176838192164d681d1582dc5f0172aa0a0641ff66e139f199080c0f00041a080320600c80001402999c1920000bbf79141fdf1cb680cbd0640007acbec5585c0ae800c80627c6ce46000099d341f1b376721005f0007ac6342984e0ae7e9621f94d015409c1a08098561cb606a1fdfbb6e16e001eb048814634cbafb09c7e962064026b0c6a14d29876d8a922158001eb08d4d015cce18d0ba141f1b376721002c80006eda42c9540540ac340062ea90456037000f5a002ba5da118340007acdbd7f84080012c25006366aecab45e16a1a0739ab0780744808f0b26b02c800042055f58ee0507cc5a80004a2f8d6868000f59ebc540882d9b6aed0701181b97534e5580d9a03622084202a354a9d058218320dc003d67ae28a5d410358100b238e0362e9c84487240a0ff81b000f5c0337d574dfc879541472e90a04080e47d6582806e001eb3d700a024ba9a7,
  0x810680f3ef808269cb16b6d887dca82807c2844e19a656540a7000842870d00281065ad9bc0493a544003d61ea3c49523b546a885e8f10010a85936e07d07567c382a0000031a060439c418a403cd64cd0ef0aed600f0007ae5282002d29631d810a48546dddd3bb29c001eb09513487c5089c4c29953404e6022905936e8500a01f1077b92b1550c718e0002415b2700a05221360421472a615a0154a580084b0882714a000f581001f48a56cd60400560a2154218ea520003d680e364d53f31206b0130c923a4202002d28b0293408d35a4b9b72c89141fdf1cb60c6984970000500fa1012b7b90a08512e0004b89592a5408ec8512b000f5c9b99d41f2d9f1a610c65140007e0ff1d49b8003f2cdc273e30d618a1191d000f59ebba42b6e981582807c0c88f84608810107c8a6721f9814458147e932a680aa26530ae912c4200002048a56c2002b05047c6c8007ac904ab1a70406a84808f3580981e2bb,
  0x358f34133cf1924748402d0805160526811a6b40719884e1fdb703e840ce49586b8507e885131280a80490007ac8d4500b613e208203d2358850134073387e42703c0010a55f9ee050154f6837000f5803a1206e1041e83b052db60004b088128031762aab5cb32bb1be05cd60928c623c2e9aa2fe080038007ac0dc1e0b61fcda4aa0820566a8101562b60181b8007acf5c2236d5da0e0230fe00cdf5bf92a2906a8500824283f8001481b2120a40007acf5e038d93548d45004081a7e5c939071c5ac1582823e4a8003d67ae558d382035423d1a8a0104240d6040415034d0026130324a7425724139c818d71c120b5817320555e03ba778ef8d1bc878e5407a8f42548fd230fe1fc001ebb3c6763f8a80007ae0a01f42b2aa7f5c3b8370a538003d67ae0f00337d800dfdb6aed070118a742957e7b8140553da0f0003d625c97024148355342123fe29c6b05f083142850a70007ae2560e0f129c5441302d,
  0xe000be0cd4ae11db799460a1003087f4c12d82c8007acdb47c8380b40f0003d64240f1209a711e240d60922ac06c120172aa0a01a05908812834176036001eb2356dabb47c8380d0164649ad03a2b05b8c012b0959b84e7c6640ce0630b20020d3597ee3ae4507f224f493c8950007cd5d8550905ec340007ad00176b6d06e0e04aaff0d02d88781b036000130c912a164d681d1582dc5f0950012e05b0407a5094ce04e12a001eb03d052555b6817800248003d67ae019bec006febb5b684607a0e01b83c5fe1a0412351401001a21423f01c1e0007ac0f04909f4b8122674d012a6b05f03c000256120f14c219076826148528158282700fa1414b136dcc8526583a254003d66dc8005204e602290000ed0560a09c03e43826db98408509956741d2143b4003d640056db704e148c045091303c26a10a1f05b0a04e1074d1391552a517a3b4003d66aad58768a100028441a1413e001eb3d712101df992e,
  0x8c0b45b58c603a6f44c09c43e254003d607800c3f09504805ce11551120d5343354e70684d895000f584ab3583426c2440a83102c4708944ecd9b99c20c82b1308946001ad6240f1e8d19a613c12a000560ea52e44888b5c1580014b35a2222b0003d7708e0c6a14c634c54910a0000f59ebc6747d064ef1bd42ee55cb09b000f59eb83e050dccaa88e7066f5343857901582bbc73f61742430059e2bc200e41c2760c9a01446ce9c389410ae288c38b9588bdc60950000f0340007acf5c1e2d16d600c2e8480b2c019a84083416996a1f8162227318e37af1de40030002687bc678167782b85a0000fa302cf0b2001eb01d04a6f4e1089078001eb3d7748090018172c6b65d30281122041932d66a6f5340407902c8c73c7006001eb020042bfcba87d118ea8c397654e06c003d67ae01dce3cd736f3cd53d103601404a4134e5d5f208f1205581e1ac0381100d3691046fc4685902e554141f305e1982b17a,
  0x3f6285800550ac44cfc19706a0659aac40d719c8800d000f5c2e05e090610cbbc803af1c06be507c0a0c985567414db4cc4636534a39cb2924693e80d001064200a90bc0f8141fc2aa05c068007ac27d782d10900d83105d00661c129b410222844a1f2669a04b09b006001eb3d7754e90068200041f1d3062266e9c4a80312d02c4409b0acdcc1f3354010685605a7c6c00018007ad39a141079c8aa9528bd158001eb05c04a6d040a6543d39a1410721539154aa65542ec4d8007acf5dd22fc308e99d53a70f84cc4a896816221308560ae670120256e60f99aa00834100313700b42ca141079c8aa9528bd0c40007ba1f12a0002e05e8166150fbaa1ee1f099836000f59eb81b5f82555db698521742405e0d05d9d50b60f8bfc998030fd065821bd4d0215e40560aef1cfa1f36741001b1d8036001eb05012a6042e84830c61c0e83c37a224e1026204bfc4a8007acea85b07c8a84cc4a9c36dc3943f03e,
  0x1650a20e90a0060001301314804c0009011e2dc600007ac0f81402b18058d689b40262056b013000f5c5988f12083c6000084a1385dbaa0f82cc5489f1760020ac1703a224451a415220c5d8007ac970ebabb7541fc3f408266db8d2c0a0501893411f2365248d28d074000412350fa40d20a126d20e9d502a05a0acac2054e60760a835000f58100217d6db4baaff3180d43e9037540a81698740a170068007ac00c3e88c2072e0413aa0540b415c4a6d28153986982ac0412803000f597f80312023c0687f114ea8c09840901782e97682ec005b84e7c610100803000f589980d4d02bc4d8481521005b85d30815dd519e0fc0958200d000ce5b83e316e000eb8560ae7ec578000b81bc371fb1360004688811203454c1a7ee122051811360340033766a0f8548000808683111b292a35460dd23434544b360aa26c0005a24872ce714d0c4000e31cf28e16800124246c681b0007ac0355d98119214c28024,
  0x2ec35c0002d0810683c83a0b23000d8900f018c142615a625a5b0d144e1f88d91910250944a8118c35e052860b2000390793f61e40005a61a490688006b2d61820ef18c001eb1c04d0076054152ec2ec003d67ae23c4807f114404171a2602e59e302672a7002c8007acf5c1abf33861fc171a237af1de403a000f59eb89111ae58deb9506a000430934c207c0015b07c0a015c4c01e100ae24504cfce2187e3866940db021cd02974c0b01e00047890888118c20c02021c8fd81b0007e6229f7036118c300f308190fd9ee09c03c0001b03e70d7f4350c81a4fd81b00007cc30371b207c003d612023c54b009ac03c131841920dc0d8000fa2304590381aea81502d056560ad81d01a7e4ff849026001eb3d7724e41c716c0405acc23cd7a4f3de89c204c61835c152ec034003d64825580d80d0060d41d2ff090ffa14cd033a2ec168401802544f8968162205ba610c804cc33aa0f8db98103e0501644d32f,
  0x81621c440f18501c88395b2b80f81413883ed049488110a995a126126a2ec003d60b24c9512a317a1c8003d6554a945e8590000812295b081008230007ac970078207e61186b8900b20b42007206eea83e07e26edb8d2c0a07c0a13408603a660283390c6cac6a85a24849ce728529a03c003735d032413086000f5c3907c1148401740b1770284d9450e4001eb36e07d10c3f40834b02868a682924688da8d0e40003902a0561650299d814164000dd308218548720a07b8390007acf5c3e086114820170284d02ed5f89b04c474430007acbf06b82d0800e86b8000b23746b88d05c70c3e0d70000ddd511f0f80a1b70dd0000a815b29266afd029580fe1420501d75461c2c80008c6102c9f91b22406e8720a07b8230007ac6119b8dd07c1e03186b03e61e11ad344c074130813802844691322ad646e8007acf8d800dd000f59f98d7308234449c4386098433000f018c35a5f1b2001eb1bd4d007605415,
  0x3a0004385a1b6730e514d01e001eb0030890002584a2ecda4033aa2acaec3e07b16a4cc0781d0fcdbc2046708cbf64b8830911a0f989b0509a8aa8bd02e1897180300003c1007e03acd41415502e3581c03e1ae26c2f26a5fa2f43101d001094fe8611ae001eb3d72ce04c128420bcc120c8834566f5e3bc81ac000212fd106c104da6a17a21c2d1283a471c67042000468a4a7d51651c5e8007ac2f510038114001eb80f0fce8dd204002719c70ba608ce9dd42fd92eeac480627581208dbad3e6eb81411a9884b4960f52aaad80b94d21ca380e8d63b6074001cb39c534438006b8d648b0560001583ab044d43adfbb5c22c1200005d984b00bd81708c001eb16704cb8d604630ba04c003d6746b5cd9838004254ab0871109a8668563e62f49c08110a9945600f000f59ebb6d07000c0337d026dfd7f80f80f0a42484808d341ff0bb17b0959a84e0f822a0bbaa0060001402b438254438bd0000b420095,
  0x4d918c234c467205d3a87a96442c0b8000b8179360bd98821c2280095689cf98660ea980bc8470e29b02302403405c22b722f408434983042000bb9590f442c230000480680bb72168450228007acf5db683808a40cdfbd8366bfc4408911a0b82387f08c1007ea6e3089b1e7015042fac7fbcd37289d5f9fe092618acc060f5208921272467700a8007ac0900d3011681a58d30a244338659d939a46c248007ae124b201a30c1743d184674dc9e73eb79a0a22dabf2083d1a8404200118003d67ae0b41502b01930c6696471c069c81592ee174c23ce042055e6c0e80c7f9c906c81a1f03db317b06fd7bc82250490e81dd292114003d67af150228440fa22c81b6d05a0ac1c1643ff035c7392720110002bb1a004c003d642400c2083d0520edb684a096112001766d2019d51665aeaec490ad0f81ed1593366a2380996704ac102e05e3deaf5360610322f53181d16851ca328b3947346c003000718e3928,
  0x7acf5cab36d0820a41da2045655446b83024e15c3431710781caca82b01fc533020d21b42d98b026001eb83807a5580b022040555dd028778afdde80300e676681910c6190381e9068024000072b40a8790770ed1381a07000e001eb0fc0ee1b53400533e2547389c00e0004708d370014003d709a3b8f2003000f59eb8018740c803ba800601404a41026f90ba8442acda40e01502e5996b84005a59c81bd837e2244402e0fe069828fd4dd25d71c6b27a4b51bb50212004003d6048095718c38c6068003d67ae0e00b82d0540acb24c33e6e380d0667205dcac85d0601f44608b1051c50507a4da2884c1c002e001eb0306deb60df87a1122352fa6d904490941dd3a0524180007acf5c819bf7b06cc4488811a0b83f8172c8dbc0d0472ee1743d26c674dc8330754c12089202179cfade682857f16e321044710108001700021ca49dd3b67706e0210001001082807cfacaa84502ec14bc81700011d370fd,
  0xc039c0e0580a8bdcc88850b6bd80c89a1309a40c8007ae699e1019782bcd0f89d0320017798810a098d801c000fcc0b81a038ea83f87e34a39c0d0007ac9582f86b0f0600c50260326ba1901c0005ed7a4150fcea80d0007ac19c2a25602e001eb3d70ca1d0041560820f41483b456880aabe73c02340939772a560530570d2bb8c005b012001eb816044080c89551dc1a9dd0293c8ef1c7c2d77ae39e1af734c6a04800800001c5b3aa02a0a4ab00801201c003d72aae0dc2b867112a00a80002c088101550120a41436e57e24cd6aef9741401a2c8012001eb2eb33f33873a56144024003d67ae024038082ac1041483b4408acaa88d706049c2b86862e20f03959505603f8a660415c3485b30001c003d702c088100082aa3b8148283e600dc7c2d71cf0cd31a9868020003d7026058110202aaee814828778afdde81500ee3e16b8e786698d4c3400e001eb3d733b3420a84f322155990633d21000a800,
  0x70d0c4fb9ed72a148ac0a6012000148282b6020003d700e064ab016044555dd028778ef5df80901004c038000121d03289732464401876072024003d6012554d79a16d62d841060780ea92a1873250be27033012001eb3d700a0685b3c075402523b6a5a6e904208274c9212a0270de61cc905b0ee13cf7009000f5c029b936c24049bc872af1e4b22a0fce70e1b9b0340002083d052f98aa81585a0485b3c3376b603f819000f5c0b0222aa3b8148283e6db82880309ae3e16b8e7866997d093026001eb80802c088aabba0520a1de36e57eef5df8133726bc498080002d9e00093422104124854e148c9013000f5c028935ee91cdc06e146c80048002ac0f41481302a2d8040007ae01c048b602ae11dd029706ef0ab3bd77e065e007401001c003d67ae0240c9560820f41483b456880aa88d11ce0c0938570d0c4f03952b0298378570d26012b85b012001eb3d702c088101557740a5de3bd034daccf85f,
  0x7ae0100d00e3f07b42904e0a67dcf104007c571228260200085b1b19740080042e704fe06f07e16c69531881020001eb0550c81992a253120e089b87e35a1b40800e330038003d73f65f87e04e71e655c701a000f5e22004028c98fc1ed0a4138298583ee948f10401280f8f4b1f2b82d801004000f58328544a6050003d67aee080902b0081f8fc1ed0a4160fbaee0807a5228737e6958020007acf5c3285402e23df9a5479ce6dcf3cd73a048003d7706049c2b86862e20fc1ed72b2a02904e0a62d8fb9e20800f8ae014032098030580f07a40b00200c000ca8020fd0ca171a04ca9844b0815d2018003d604601a008026509652d400128f0e16c2827ad0da48f8004001eb1945f21603c0161ee96510896128264df25814a064004327e69600b0007acf5c2083d076025c2b832aee540749616c2b51022b35a23809800
]

private def stream3 : List Nat :=
  List.flatten [stream3_0, stream3_1]

private def exports3 : List (Nat × (Nat × Nat)) := [
  (1253, 0xc68000000000000, 0x100000000006800000c01),
  (489, 0x1001b0400000, 0x0),
  (994, 0x9800990000000000, 0x81001800),
  (1014, 0x2008600860000000200, 0x48000000000400),
  (576, 0x10c, 0x40100000000),
  (193, 0x8000000080240000, 0x4040000000000000),
  (278, 0x60005000000078a, 0x8a000107080000),
  (287, 0x10800000000000005c20000018c, 0x4000000000000082000000000000),
  (210, 0x80000008800000089000000, 0x810000000000),
  (62, 0x40000010400000, 0x408000000000000),
  (279, 0xc62000000000000, 0x100000000006300000c01),
  (318, 0x80240000, 0x404000000000),
  (321, 0x4200400000004300, 0x100000000),
  (350, 0x2100000000000000000000000000000000020000, 0x1),
  (16, 0x1046000e, 0x80000000000000000000000000000000002080001),
  (314, 0x800004080001a, 0x1c00000000000000),
  (323, 0x801000000082e, 0x40100000000),
  (339, 0x40800000, 0x802000000000000),
  (351, 0x800006080000e, 0x800000000000000),
  (456, 0x1000000000000d0e00000, 0xa001080),
  (529, 0x206, 0x80100000000),
  (538, 0x800000080000e, 0x800000008040000),
  (196, 0x808110070c00400, 0x41000890a0c0101),
  (501, 0x100c0040100c00, 0x404000000000000),
  (697, 0x40000020c02, 0x140040000),
  (705, 0xc0060000c00, 0x804000000000000),
  (865, 0x7008980030000818, 0x400000140),
  (675, 0x80100000848000028600000, 0x6800002900),
  (696, 0x8041d2000000284, 0x2010400000000000),
  (225, 0x882000000220c, 0x4000000000000000000000000804000100000040),
  (249, 0x1c00000, 0x80000000000000000000802000000000000),
  (181, 0x206, 0x801000000000000),
  (367, 0x10c0010420402, 0x8000140040001),
  (432, 0x204000040000206, 0x800000000000001),
  (436, 0x1000010400000, 0xa08000000000000),
  (417, 0x1001000030400000, 0x4000000000000),
  (514, 0x200000003400000034000000, 0x40100001020),
  (256, 0x9800090010000000, 0x440001000800),
  (201, 0x3c00490c3c40009c, 0x94060103082961),
  (568, 0x1000070400600, 0xc000000000001),
  (580, 0x30020002, 0x880),
  (678, 0x4080010000000000, 0x800200000000),
  (623, 0x10c00000000, 0x40000000000050c0000),
  (734, 0xc80090024c20c02, 0xc000200000100),
  (552, 0x90064c20c02, 0x8204030a000080),
  (178, 0x600, 0xd000900000000),
  (229, 0xc000d0000000000, 0x4006020000000000),
  (173, 0x8000000000800080800000808, 0x4000000000000000000040000),
  (175, 0x1e04090000000e0c, 0x100000100),
  (209, 0x600000000000600, 0x900000000),
  (221, 0x4000000060106010, 0x80000000000000),
  (230, 0x204000000008284, 0x2000000000000),
  (237, 0x8210, 0x210000000000),
  (241, 0xc0100420402, 0x40040001),
  (267, 0x808080900400000, 0x210400000001),
  (169, 0xd10090008100, 0x2000000000800),
  (176, 0x800490060000000, 0x4000400008040),
  (228, 0xc000c0000000000, 0x200400600000000),
  (177, 0xc68000000000000, 0x100000000006900000801),
  (306, 0xc000c0000000000, 0x40040000),
  (309, 0x80208020, 0x400200000000),
  (222, 0x200520000, 0x200400000000),
  (402, 0x81088500000, 0x800000000),
  (195, 0x401800000000, 0x4000000000004084410),
  (455, 0x82808280800000000, 0x2800),
  (235, 0x2c082c0800000000, 0x4082800),
  (166, 0x2000200c20000000200, 0x4000002000000004400),
  (271, 0x2000600060000000200, 0x400004c000200000400),
  (471, 0x800000008500000, 0x2004000000000000),
  (470, 0xc0000010e, 0x100000000),
  (573, 0x8000b0000008200, 0x8400600000000),
  (602, 0x2000a000b0800000108, 0x4000008000600008400),
  (622, 0x400000004c00000, 0x8008000000000000),
  (624, 0x8000000000000003800000038, 0x30000000000000),
  (625, 0x800000000000048380000002e, 0x32000000000000),
  (626, 0x40024200000, 0x24000000000),
  (631, 0x800000000000008380000002e, 0x32000008040000),
  (212, 0x85000000000, 0x4000000000054000008040000),
  (211, 0x8000000000000011800000118, 0x1100000),
  (464, 0x60005000000078a, 0x8000107080000),
  (571, 0x90009000, 0x88000000000000),
  (334, 0x10420000, 0x402000000000),
  (375, 0x90000000, 0x408000000000000),
  (144, 0x10400000, 0x208000000000000),
  (206, 0xc000d400306, 0x400004000000000000000000000a000500000001),
  (270, 0x200000040000206, 0x4000000000000000000000000800000500000001),
  (187, 0x1000086000000d1100304, 0x80000000050000000002c40),
  (157, 0x10000010c, 0x84000000000000000000000000000000000000000),
  (261, 0x4000000000e, 0x100000000000000000000000000808080100000000),
  (292, 0x1000000000c0024e00000, 0x208402040000),
  (496, 0x800000000000900, 0x22000000),
  (313, 0x100100003000000030400000, 0x204000000000),
  (293, 0x9000868414404938, 0x8e08400a0c0000),
  (452, 0x602000000000000, 0x100000000000300000601),
  (557, 0x206000000000000, 0x100000000000700000201),
  (564, 0x30020000, 0x880000000000000),
  (372, 0x908, 0x20100000000),
  (621, 0x230020000, 0x88000000000),
  (448, 0x8000000008800068288500d0e, 0x8a0000060c1000),
  (628, 0x10800000000000000000000090c, 0x8040000),
  (43, 0x202061200000000, 0x4000000000000),
  (376, 0x8e008e0000000800, 0x2000400),
  (317, 0x280068430400000, 0x8000000000000),
  (365, 0x400100000000000060e00000, 0x2080),
  (223, 0x8000000000000080c0000080c, 0x804000000000000),
  (207, 0x800000908, 0x300000000),
  (38, 0x20004, 0x4000000000000000000000000000000002080001),
  (45, 0x1000060000000, 0x44000000000000),
  (46, 0x8204020400000104, 0x200000000000),
  (48, 0x920400008004, 0x20),
  (190, 0x201a0000, 0x100000000000900002013),
  (192, 0x50005300000000000000000000, 0x3000000000000),
  (226, 0x20400000204, 0x40000000000044000002400000),
  (217, 0x4004d300000000100400001004, 0x97000000000000),
  (250, 0xa201a0000, 0x10000000000),
  (185, 0x4000000000104, 0x800000000002030),
  (179, 0x2c, 0x4000000000006c000000000000),
  (231, 0x30000000, 0xa08000000000000),
  (258, 0x60000000, 0x804000000000000),
  (283, 0x4000040000104, 0x802000000000001),
  (285, 0x81000040e00000, 0x0),
  (288, 0x42100e000c604100, 0x0),
  (268, 0x200000070408204, 0x408000000000000),
  (269, 0x9000000010009100, 0x4000000),
  (117, 0x30000000, 0xa0000000000),
  (167, 0x4000100808004, 0x8000002200001),
  (183, 0x4000100000104, 0x800001),
  (184, 0x800000120880808, 0x12000001),
  (204, 0x2200a0000, 0x804000000000),
  (23, 0xc0a091a0c00, 0x10000000001),
  (170, 0x44010000000144, 0x200000000000),
  (203, 0x1200a0b04, 0x4000000008020000000000000000000000000009),
  (260, 0xc0a200a0d00, 0x501000001),
  (232, 0x4020200000304, 0x800080100000008),
  (296, 0xa0000201a0000, 0x4000000000000),
  (311, 0x4018000000080000, 0x4040000),
  (322, 0x820000000604, 0x280100000000),
  (11, 0x44200020000, 0x40040000),
  (303, 0x100000000000000014400000144, 0x44000000000000),
  (257, 0xc0020000c00, 0x804000000040000),
  (9, 0xe0d00642a0f04, 0xc0000060000000b),
  (245, 0xe0000603a0704, 0x800000300000008),
  (286, 0x80868380000, 0x600000000),
  (10, 0x9200a438a, 0x80000000001),
  (75, 0x284, 0x290000000000),
  (239, 0x200170200000, 0x0),
  (251, 0x200160200000, 0x200000000),
  (150, 0x3240a021a, 0x10000000000),
  (302, 0x8010800100000000, 0x8210000000000),
  (246, 0x20080000600a0000, 0x20000000000000),
  (307, 0xc0831202a0104, 0x80000000040001),
  (165, 0x401100000000, 0x4040000),
  (312, 0x300000606, 0x210004040000),
  (172, 0x9080000, 0x201000000000000),
  (66, 0x100080906, 0x22000001),
  (320, 0x800081101800980, 0x1),
  (242, 0x4000100800104, 0x802000000000001),
  (248, 0x804010000000904, 0x100000000),
  (127, 0x8086040064aa0000, 0x1000000000000000000000000000818001f00002281),
  (189, 0x98000f0000000682, 0x803001800),
  (200, 0x10000004180, 0x800200000000),
  (199, 0x9a048f0024a04354, 0x88000c0b001c00),
  (310, 0x60000000000, 0x9000000000009),
  (329, 0x88e0008284600, 0x1000000201000000),
  (330, 0x8188c00600a6602, 0x1000000f00040000),
  (198, 0x8088d0070a84500, 0x1280000b0b042801),
  (29, 0x2000204970000001386, 0x1080000400004009),
  (240, 0x8180000200a0000, 0x100000000000300000809),
  (333, 0x80018800080a000a, 0x105040001),
  (335, 0x100002041000020400000, 0x2040),
  (54, 0x402200a0602, 0x500040000),
  (158, 0x80000200a0000, 0x8080000000000000),
  (160, 0x1004800490000000000, 0x4800),
  (163, 0x250024204500, 0x1000000200000000),
  (59, 0x80000000000180, 0x400000000a400),
  (103, 0x80000000000180, 0x400000000a400),
  (159, 0x15800000148, 0x48000001100001),
  (148, 0x20080000602a0000, 0x0),
  (171, 0xc78000060200000, 0x680a002c01),
  (53, 0x14000000140, 0x200000000000000000003400000),
  (89, 0x204000000000000000000000286, 0x82000000000000),
  (97, 0x400000000000000000000038e, 0x8a000003000000),
  (168, 0x8c008c0008000000, 0x1000000),
  (154, 0x60080000, 0x804000000000),
  (174, 0x86008010e, 0x4100000000),
  (182, 0x9800990010000000, 0x1000800),
  (191, 0x800990010000000, 0x88000001000800),
  (12, 0x400000000000000000400101040c208706, 0x2100002001),
  (26, 0x800090870180184, 0x88040101000800),
  (30, 0x800881000000000, 0x40c000000000000),
  (52, 0x80000010000180, 0x208000000000001),
  (57, 0x80000070000780, 0xc000000000001),
  (197, 0x200c200c20000000200, 0x4000),
  (208, 0x4000000000000010400000386, 0x82000003000000),
  (120, 0x860080000, 0x848000000000),
  (216, 0x880090c20280786, 0xc042000002800),
  (133, 0x9000010090008180, 0x200000800),
  (88, 0x84000000850000000000000, 0x200000000000000000000000),
  (113, 0x80000000858000000000000, 0x200000000000004800000000),
  (186, 0x8088900202a0402, 0x4000b0b040809),
  (71, 0x8e000e0000000200, 0x400000821040a000400),
  (85, 0x80008a008a0000000000, 0xa000000),
  (134, 0x10400000000000000000000018c, 0x88000000000000),
  (137, 0x8080000280a0000, 0x4000006040000),
  (188, 0x4c200000000, 0x40000000000c6000004040000),
  (65, 0xe000e822008938e, 0xe000016040000),
  (214, 0x8c0088300000, 0x10001000000),
  (14, 0x40000000000000000000003ae, 0x8a000000000000),
  (28, 0x6000000000000000000001206, 0x12000000),
  (67, 0x40020080908, 0x4000302040001),
  (72, 0x400001020000895e, 0x6c002009141600),
  (68, 0x60006020000018c, 0x4e800807040000),
  (32, 0x1000000000000000000000019cc, 0xcc000000000000),
  (47, 0x80006960800194c, 0x6100013000000),
  (0, 0xa0104, 0x4000000000000000000000000000000002000001),
  (2, 0x120208210, 0x10200000000),
  (4, 0x10000000008210, 0x48000000000000),
  (20, 0x10001001a000a, 0x1),
  (22, 0x1004010000000000, 0x41000000000),
  (6, 0x40001000a060e, 0x8000000000000000000000000000000002040101),
  (7, 0x22402, 0x140000),
  (8, 0x9085a0402, 0x100000000000000000000000000040001),
  (18, 0x40009001a0606, 0x22040009),
  (21, 0x49004000006c0, 0x8000000000000),
  (24, 0x8048838610a0ee0, 0x400000000000),
  (5, 0x40009601a2606, 0x10000000000000000000000006000119),
  (17, 0x4000100000600, 0x8041000000001),
  (19, 0xc000800000000, 0x41000000000),
  (25, 0x240960082402, 0x1),
  (13, 0x4040800000604, 0x10000000000000000000201000000009),
  (15, 0xc2060106696, 0x10000000000000000008000000000000),
  (1, 0x40009601a2616, 0x10000000000000000000000006040909)
]

private def stream4_0 : List Nat := [
  0x580a57915e980ee1ca8560a72c5cba287300e50251d44c0d13309d948adc003c997e96dd585d9629957a80079409c14cc02bc15829b954c6e5e3d0a87312c4dcaf240807e4f0349cebc8003c97954918fa5aa56ca0f72b70580a66015c0ac14dcab978f4e6258a244502681cd1d44c9c60709d4b4001e4bca3f93e02905771b0bc1cb8c7788a57aaf3150adc003c9794add2d02907078a8e8564b6995d5cb14b4001e53ed7072c4411a93672f8493c573807de21c273cf01cabbf72ef7db6000792f2a94ab74b40a41c1e2a3a1712db1f000f28ae3dd72ae5d2d000792f2a915242c20aa93d2d27b14dfe5293ee7b5b60560a415c2e1f632878d2d04401a1084c31f4529865889d1507089e800a500a8fb9ed0ac15c2e19401e03692bfc000f25e552aa567dcf6b6c0ac1482b9f632c650f184477603c068422c4ee8ae19d034efc2d871a58f052d99fa1d4b9e109a7f84f49d13c54c4f4003c91ce3a1a452e,
  0x30a6283881a4dcfec46ae156e001e4bca3ec7dc220572c5448073ea6661099e094870711e04d177e98c002636d8adc5d00f01ac7c5d00056e7d8fb89212e1102ba705fc16c38cb531306806ab7000bc8fe0526d800034c1f3341c58f80079465cfcb8c71abc8001f63ee110290572c49b2892695fc22c122d05c22155b800793428bfabc0e29b9fdcda11b111708242c45e02203a0e07e1318007942e8290574c665cfcb8c71a2e8003c9794164c29897761c5dd26e7f67e26d08d5c2112220242c498c001fb3f80e4210598c6bf85d4da4e01c439189174001e4bca7f020834bfa3529b9fdcba124b8538b740494326710d21c1112d1f882a4c0a12444762e89cb62174000738eb252d55221424b4001e4bca750eaa90b7e700e05c113d042055b62f54b4ecc138267687b9dabb756ebca9482c052579cab978f4e6258a62450158298394c679d1303413b2909e8007953e0f603a0f87a979000792f295bb6f,
  0x4eed70578ba000f29318bf6e47f0460520ae7e5c6839070e320b98501e2fc003c97f01a45f80f01afa8c3c380e29ba1dbfb9b4234402e1388f7cfd039085084fc4152605087724417e001e4844666dc41c842034cf0c225a7be001e52b73f60e4214637bef01df8bf84c4dd1ca371842fc003ca98c7e1b841517ef51ce39d17e001e4bea83e1c53708d124b85ba02417e2fc000e725290d221377f000213415284968003ca0d2166900670cb1d4028048d858a1b0030881185fa5a781055df930284f551d93517e001e48bf3f0110b100e83e6103881a4dcdcc46bdf000f25e53df78a039e218a2c41c82226e7f70ee00cda11a248d52e1a18ff938a2e4b4434873e382af4d1d1302802fc9acde6c53749c8bf000f25e54387d507dfd3744dcfee1d88d354b84e23df8d858a8604421a4392d4152845011db62272f7c0009197c0982102403518cddbd2298f3c909174fef7c003d261645de90007921482b989,
  0x196dbc47080454eadfd9890c032c003c9794098ad3fc9deb5297044452238468855fc9c1f7a40484304658c954832c000420733be8708b5a93c044ad4001461fe0000552b9b781f101029d5bdf000f29fbcb9700eadbf40a2b407c134f36df1a5318007934885d26308b27c144a217e105028810988a4303ab054624af00d95e2e8003c92c256c154e34cb4602604d4c709d31800792110b100e83efc64f3df4c68a599d2e0d22384689f8569c13502482c1493180007345e872fe1172b5ef800792cce9722914f0ac46824830624069a737e2244ca694c6001e50ba74b09dfbcb909a131d3b80752df9d595b2b41164f828944105c208f40ae18300ee3120aa5915e6df1780e88a0a482d7e891174001e520c714229c41aa98b2ac200ee0002fcb08ba0542e8000450827e85f80079338cb095b17412a298bf2f0af0f697701c1a438bea4dd0edfdcda11a248402e1048dc0223df6664b4964116c441887276,
  0x260001e48262b42bc98369a147b4f717f0d21c5374da12220e2201f38946581b0b28e2bc003ca4980e4214635fc07c9b9f63f0148fe2737f0c7e0abc0260509dfa3b7aa4d4980004ec148fe1f74e64ddfc1370007e5398573eefe09ba76000b0dba069128be5398003eedcd8f8690306552d000792f28fd9fa0ae14822170312615ddbba7f49b846892a3c9b04c3332804187cc26498001e4bca75616e2226e03e235f53332804187ca40484504b8000792d41a7941280001e48e71d0931a794120c0002545315e419319fb7d415c0718a15e001e483908441a31bfa7f69b8468926e81f5b99f73f8fe09bade3f14320a90e1c2500a136520c001e542626e5091c937000f260518901c07c2bd110a8dc1370441222366727320c001e49783dc5dcf680e0e21a5f543b4de98e6d08d1240e4210806e81f5b981a048610b825a8224b49636220c4393b2776b82bc57800792cc9998444c60002604d84e98defce3,
  0x1ca9d457000824d921312c248000360703226100c110000f253b40a7f4fed374da1222344951e1006a4e227745e7f1b9824a18364708de0d81c0fc4cca1e4809227f51052c6f000314dc6120443f0378b70342b47d9fc42382a4406f000794379c638e720e49c9a806aad508812d55ae506f0001d6401563945000003e87c6e8c0a53277000f24bb9ee0e29cd3708d124dcc3e07d2f0dd253276000090bc06c0e05ec0c1853081d9398004c67ec3e24c000f25e53c503ef11b8469088b389b9762ee7b8070715769b83806c0f82368f4cc322dcd818185e8c28a3137000f25e527326e508fe0724dcfec46d1e45f2d84c4b872ce54c886c498dc4071370000e25c4b74e6001e4bca26e509609fca2a1c9373fb11b47917cb61312e1b8b96034e5670b15248460e39d928e33d4024c000f2580189124fe937142000f242bb00312249fd26e26e001e4bca574dbc450808d3479d581f4dd02a88bfa0dae34c2b8c,
  0x2a0845584593e0a05f84196213102bab31218055800792f28658ab0540a4161fa0722b8fc04a1ca24047cb17fa83dc838e7185bc0f8b00e01b488bea8769be8f08a352710430ab000f250c3288ea219399c57e027137911000f25b832703efa8580af7f41c1fda6e8762344951e2102f8454240ec6a4e20de8d0395399f22224a08ca81a1e48072800794395f623c6aa4b8804056ac45488928232a06879201ca00080d0c1b2385572af22a454001db62e480a6284222000a514ba1e9fc90110000cee06908000f2a120e54764e49736480ad59b31111ca0008013f8163940012d1d6d506f000604dd2530be0005de050b0000f243e06e4ee9bc490af00081d5d3fa7be2b8003c979538d328af2601289bbea4980e46f469284dc03ed11a2a112089fc7f69b8c3c24122234491246e6441b881a2dc612080ae6ae409ac13f6c62ac580e56c4d74968be4788e4971085602ac001f2844d5c8135827ed8c558ae,
  0x700df8ad0266de25c419b33688505026ea22c000fd0316c001e4c8084d4387c8e54dd445f785b326bf98050b1509c45b09b1ec4c899a9c16c001e4aa99083d8003c904c10a0ac8718aa9862800792fd68b29d16c2d8000a11406cc72800792bb0c48604dc2804e09144e32c003c9664110160ae19616e640574dc8a4510ba6002e8003c9794cd05d42b4c6185f8a08738e7465800792f280fc9d66629df509f979200590ba71ae30dd1afa162e80050e84c281f78ba000f2514a066669b81c09f14089c59000795028c4bc50c415de220815c001e4bca08b27c1404104e570ad205962e55bf06072ee00c4993732fdc2dc80734d01059322663d94e0ae03e2c8cf82a790dbc4da33077179f7138722e41c738c2dcf10203c6478dd1e38b37aa30c5413652c114003c99a48a4530a5110a5d19a9a3443fc1d0b24942c8003c9a38b22570ab080cd2694ab4102a45329a344871662cb25e0381d3da15c001d48ba,
  0x3e2a8000921226cc5f0007f22a8bf8ba3f07e9b805203e67e4f1930d219cfe0be98625c550000582d40fc0a33f27a641933f81a45d000792bf84b9b360024688a6e16a001e48390700e9994789a20b2728aa00109c2604d08a2a870cb116b2402203a174114001a19672fa5701f1c2001e542716c0a814cae40e5780fb95814e5e40399735424530a33622e8004b3a1c2985b000794fddc037e2b4099b78973672401a03308901100beb72007dc716e7182d4003ca1740e45b0cb6e007ccfbf193d080c98520d22a9fbbf97002f9bf0972b4dbc130aa000f25e548044c3e5373ef4764e0971354884d07fcfb484305248aa3662f84f0aa000f25e550b362a994a09e1e43014d8856e64068634c5470706c8e121ae5882aae72a6fc5516e49042c5ab61154001e51120520982123882a32863ab25622b05541d6d13708f0aa000f281502948a8f6048341fe0007289c4312f87c800792f282202c1962d9fbbf9,
  0x720e39c60b378a3e1e223a166001e541f2dcf21e204078d055ba3c716630dea8a826ca58598007932cd9a0a614a2217f9a26862a00737433e101ed12f1d0001e4bca708044cbb8677c114154b3668298528885fe6885401335edd0cf89c77a102178bc2564a9ef1295323c073800795259a01382664c91d2435322f05e0002563a075a4b1c2001e50607d6dbcaf00372ae5dccb9a87a82dc408a1367fd090400752c0b71a2026114003ca02a084228bf1552c47f9fa0727e08284aa143842949014c295fea0f720271c738c2173d8fb15a0540a6570590ce579ecc0ca12214759291ce929a2138042000130342de5b80f90b000f252d8be20a2c0c49775d807c2a09558097807086344414003c97941c036c3b4df2ccd9bea12c0a814cc9738e74828000880b2484b31fe001e4a6517c9b85504a1f22c0c481fa22dc0160aa000f25e506d7f4e341cb8c664614165111f2001e50aa0dafe9c6839070e320b996,
  0x7e26c64f26310e1099d33c088114003c9794e94d9cbe4cabb1d38a8a16f140751c4528aa784b67885881c842142f4c221ff4069b9642260b305429487168329ea2ca6623d880d0c18ed246c90e21a8ec9a3d11e42ec600b3564114568ac55c1140014f2a0538ee0b3001079b394408a001e54b10822fc7f9613f40a81ccb314c8596820f10a104003ca09909c268412c256c1537e966e02483f70742d8208000500ac20a050c02cc5e0e7022294530c31d00e82d85a08abfc208002b8568068bc000f25e5384022e18cb845054cd0440a834404e0f8bc13a2450848042e101c54967c6e21a1bce08a0003043d598e20069ff7b6100708bc178001e4a5f0c2fc52f00f10c568d58131d0001761a196616c4402a5fa5780e8e7000f24528a6968ccd19bf113803cda8c3000f25e51890b61687395a326571bf395700e5dfbb99900e6905b401dad205983a4242944dc6f166001e50e80552b900b6f7dc4e1c8a4a,
  0xf25b60714dc2f84900d01e668d8b1f0a87d8fba690881484d1624d809042ae1074001e504c7ee136138450346865e4291580e82250e44c8904289a4266c5e23c5034001e4bca6fb100b1214a44039f89b16662685204241a2b0003c9794069c68390700e9c616201cfc599c2913c6f0dd0a013482c0d0007934385026e0c02b02216201cfc60f81a034001e4c1b450dc1120428412704d1ff90f0547b2957eca50638b84882b0003c9794114560442c4039f8c1f93c069c6839718ccd14c2913d0acde26a3740902909a148b293486908a001e4bcaa1c281370ad9001682dc26594068121975fd0a599842832cf0520a869440920c8118e3d80d000793438c4a5f01b0a44f1c24d46fc12052148265652690d22b4003c97953fa203704480e42149c44d43a0d89c1349ba889ff67508243c151ecfd87d0c618e8ed212441e42ec608c01728dd4daa716707a6e14828c458ea8ac000bb0d0cbc9010a42280f,
  0x620c1d749b04c0a8f84e392e6da39c6b4e40e12b887036cdd169c01162359b0730754664c0e91f8c25ac0598c07d41c0006a6d48a183a000f241c4974aebe93906b10edc91689a0700026b84b4ae9c8c18870d68b5b908b070001e4bca2ecad825bac0620c0c747c75c19835c9b3185e81501902eaecaf868050084d69b28f6084003c975338dd59c036cf2c4188211b1b57027266cb641051b0b64864c31060833466285042001e4bca9b3470038060031009ebf29582ac10d2208327cad9616fc0a9c001a4ca2b01c0831046a42281a000f25e503a122255375111665fdb605a4be6240680f83461d8f9f63ee9a42248d9a28541c04220d0989d13c5280e00006d0e2bc8598003420e97646f2fe25db61b30b203cfb1b193c1113448d0740005683a6d82d43880d33a0e8003c93dc1c4bea6e01a2f85680079212a29b7d5d697c00bea12603c0725e2f06282a0ac000f2682afe0747b838a6e2fa2f806845,
  0x1041042c44b9fa10a1c9690240acd93e0126b58208007928751a88612713cd915e02c160003c979460c2e4fd3c48d4160291265c8d9016082001e48580d4bac1c000792f2a6c48f94e114f9838042dd5bb0411706b45c821000f25e504f7580c4183ae9a126c150260500ae459f09a21ad2bce45b0dc24c84b3040240c8179346c9e614d3be2e4003ca7522e1d6031060eba4d82a04c0a0159f0082104000b96d609a459ed0d62e05c00089459207c65172001e548f0500acb4ac02ca10a4c84b708609c300902405dc449a157255e63cb3be7796f0d50147745c0008550f4490ab000638c184b08a001e506b91610668c734ae1144088f12083241a6b1301040037098c9ac258853048b19b0191301f9b8845000f24db081120eacdb982012104003c9794105d6030070eb8d6c9b04c7c022aeb31c12c1c00079325c3347b364064c118c096114000413dc098f84df0b260c208002c90d41b041000f25e53ac,
  0x18c001e50c16eadd9bb9f08981dc379f53cae361783b718ef0f62ea0b830c003c92b61600a4fd360170498944c23040015a2ca6501600b2cc300003c9794da968c400b8dd4f137607adde62458176001e4bca042ea2699ad9d0eb9d60411763015f1ed708dddc33767130ddbac8572b100418820b13f61c856032b00d902b126f80d8021000f29c3b86708568b2b756ecdddbc8bc057134b22bd8bb15c2cc66180001e4cdf3dcbac2c8bc000f25e53857660d9c23b4176ed5db98e316ee0330831046311a8191266c85d8001725915ec550ba2ec003ca04e2e0298561727a4160b90007d0f987b170001e5038082e15d9b8476862dda8b82c8af62a85d082001e50270d41e05c1ee0f73e83a89463ccbc410b8000f28b48322cef89c638e172001e50510a6158f21e90640b0b48b8000f25e536d5d60c82e05d3d87941638f2cee39c606a0000d81316406c001e4bca3daaf9bbb846ece19bac3788147dca883,
  0xf2154fa0c7000f25e50821229464906073c949ce09436030c003c97942ec6186318edddbb3752b547dc2083104e1a1bb950b00aa7e8520ae158f18c6084f80ad96a3613fe7009332c6c811058000f28f80630be7bdcb3bf89ee55e0d007849552a25613618c003c9794da968c40756dd62437689edde624588b431c003c9794e1dc33842b4595bab766eede461b6a5a31382cc5b8bb198618007940ac1616618202c049af7790bcb40c303631c30062336792458c3000f24cc2ed6e81982cc566da31c003ca1861883aaed3d817861800792f28f49e40bd22d758c3000f25e509212e250d8402738225cf255924e7c2f88265e304003c97941941c0643c62ec630c3182568b2b75058dd8b31e26ee02c0485e3e06157586f176001e4bca70878dc338986f215ca883104305bab766ee7c02f87b3deefc1ec4f7821fde121d646958210a31528d060800794301c23867130de42b95106208618c300010c15969,
  0x73af11ce3c6360f1c498943640d40c8ed05c0bd0ac7380620916b3566e268150600c4154790cd92a6597a2706e00880b09d8c20fe5e81b06a001e48553334117581b0441657f855000124258cd3083c8003c97943b568c492b0dd5bb46589c3b4003c91ce3c0248488cedb476ac707e0fa6a8ed000058639650583c0003c905410863c880a419c76860a0867537c3b03acd8d789d1da0019bb3c6e82081f3c8a10678058ed000334f982a18e658ca874096189308e7000f2433067a02bac518860b296466800044058b30c7000611300620fe0001a8349aa1fe3382f3e60d81a80079485639a23104cd41307f000f25e54d37513a0d6bae754eb02c3857660d86538476809dda86a76e0e1dc0b91062090eb350fe17e27cc35f47c5f40770673e02c00079430c6386519a8751ad00128bc53406a0f739c378333ca1a8000971069486680079311d689b2064064b18ca000f245c8278854010e88312eead292eb,
  0x3a494b4748c3c48680079402cb33849b6e19a13881e2e299f105000f28150424150a8313886e8e19c21662b402c7e80079526dd73ac880dd4793761e4001e5385766329c23b404e098f9a090a919c308694c228e47086672dc81988303683d013a1770415d03b6138e78d2b9c2dc30a4b0e6194001a38fc48e3f47529b530308610007953524b3456843f08280079432a4dbac75c328003c91242504b8fa3606c85e8b406c32813b3046a7cc34c676722985e80012b11d1a82a804224548ed8ce3e8003c97946c80c813168594ad375014dd8790f00560b2011661123b633848092bae1a0594143d4410a65ff2323812b2544a521a9d68e2f45e8009a83e9a28fb1f0a6c7a8f5000f28978ec47e3e800299536f947c00089c59224c711e4001e4bca4ae20908b9672a700532580d73ac76800794eb1d749b760ec44133565e0c41503046c22476a5725e4a5a6a3f1f62d1208b4000d15a30fb1da001e4bca,
  0x9119db68e79928d41402914c87a720c00000a8214501ce001e48c01271ec4b0950c48d59ba6005410825a366da27c54c8b4d8300003c9364064739053603c0099652b40b01580a18059a011af13a2148684909119e1a36d5d68282c8621eadd0410a6084dc80dc709183a494a4f4a03e0648c0000f25e5322104845cb3953802999186b9d6434003dc3e07f860057180001e53ac75cec1d88831049c91a862062cdc8280079439dd63ae760ec44188266a0a81803145acdc4d0600c48282bb223e03364ad010d69ac4283a1d23ed209437a60a0159f26e01f8738001e039dee1f032c148ff02a058b1c73800792414739f319a04c151962cc568b284b0160ad752eb30a1ac3119741406c3f1f54a739218127230c293d9461ce001e484909119ccb2eb6da28c430520b2414418825fe8740d842912cdc30105000f29d0bbe1fa82563ba00560b1cf3727385ba17bbd35e414ad38421ae19a13881e2e299f105,
  0x916208c23ab17a000340696e2c041f08f98c398003c93e039c2436d194001e48958f63019b0620c270c0e98a09616dd5a70102308003c917a2546022c38622c4c0223782f400090112c8a338c00002f57c8b47b87c0ff1960a42f400069168bfc47cc65fc0fc1f4d7168001e482218e70c170894382f4003c909119d7c08f1201a4e1aff0442d0003c97946b41ab8576609813b84768324f99b2090126338196dabac190b473a0d1ce48e3600d4003ca0908242a0bd3282d04a08614687841ba141eec5d03b073ceb9ce3ac2dc5a0b381b05866d0b05a13a808614962522d0003c93600281015b20a25c5a0b4000f245e8ca20a6c0b38c00582f40009512ccd464800792f2a55c021526c80c9680360828147035e274d28c066b35041b41180000420a69183a4950e649e9414c8c9180001e4bca180e741ab9c7b87c0d80488ce24c430a36da6c8738f50560f90f835000b09638161ea001e48c017a2504b9f0,
  0x10220a33b37080108faad807c11c003c9794454310610d211cdf3c0036efc5a0c705e0b99e02e000f244888c66e1002104767738d6c03e08e001e4af84e522c411847564540010d232f1c313c81022088ab37084434003c92324902448b0d64800b9c1a36244463226e421888919000f24c33ab0962057d1240001224584f0d6139e198432a12dd580531820c410811e44352ba6a6e00a84283f458dc84d120000f25e501b38346c46891118cd88f0489161ad2ba6b10c4562b3370c047ddd919774464004e1308c4825b156e047c8f80030c6642d91e000f282448b0d6c88431152221099b83a1e63a47e23b232001e4ad95b00f88a80079326415ad8222001e4bca21b44c4109105c0f8e09692caf01ca842708efe3d0ab70ce20868004e418830b376e20bc2103e2d2434003ca1142004720c1cc001e48958f61899b82f084101b69690900fa4b8c2000f25e509212e250df3c002e06ddf8bd1843997c272,
  0xf287e0fb1d2909200ec24e9113d8b7288ad05b8007924982130e3aadb4a30794f67d492915000f28180315bcdd01583a1f63a47e24021a001e54e31020ad063b1714ec1c43ae70ceb1c2165184001e4ba00c4e844088266ecd82103118cdb56d3e091602804b0030a1785e800792f284689038119de0017036efc23a0a740189d0882644cdc428420626ecde96a04611c003c908c11c4132210a6f4050b45f49aa458470001f82f178168001e53ab87a849c4046060e19c21662b4076498856421803718508c001e484702620a3146e06022cb30f003abfd7f06b0fcdb5378420e4dd023800644214dd8c70600c63f3374d52803f0470007cd04c67740205d083f000f25e539d788e71e302e1927cc240498ce490480810c2f217dbc738608963cf307e0b8000ca0543985e8c221a064173c708e49245848308655d584b18e05811081104bd1b802f6442141fb3797a1800d91f4e00b8003c979018830869,
  0xf25e504d04c0aa010e611a240e03c077e8c5088421049c86006266e0fc003ca07e24c4a0ca054398238c217b19d05020418ec5c508b760e210b3ae70c0add63842ca080000826448b0458790324540a0209cc0c22c95a012080003c916e4540d814040706731bd9c20c08c965600be839879a32c54939da3b033c6b8d64fc1e40004c0fc178c418a9161ce8cb1661434c929464fa464003ca748df086b7b0fc178c43010d6454003c95f4dc03582b6e44340004b0b2dc1b902b1f6001e4bca0262dde001b77e3ec782fe378bfc3f05e0d6db4213370e728137c069c2a1d3e14716e00018031198cdc39ca04e01f87d800792700660b72ca3c0de2fe860bfe7085e2301adb6b0c0844859bb140e62dc003ca10ceb018031010eb99bbaf0e60ea4c5191d23ece91d3482348661434f4f4c2582b6e0330003c90406f486ce12ca56878166056bfa1807e0bc4605b8ec084455b6b140cc180c28b7000dd01d0ec,
  0x54328498941cc05c480c202e001e4bca8ce064469c078006c0bbbf08e20a3146e08c0c045a0a1fa4343aad86e40ac0b800794df1d2a576f6e9c42ba87526f40e9730848b59b88b0c43ec9218491611c003ca03220a3120c7140c045b8842ce1815b842ca064003c9794c899b22c11611c9248b0d6065359150367028d91116e1785a184012eedec3ba8ac33d9b83a032001e50b78c8bf9ddbba19ed486b0237b01099b83a16e001e4b009cc3b03994322444c213665b45040497e1ac001e50e91f83cd1d8cf000c1989147180000180315c0dc59b8230743a63042517a001e4ce130816d8951962a51c6ab064f84846b2da3b402c5b800032654c20c709616c66270032001e48690c21899b831084319b6ad85b4dc8330470369ac0c8f0380bfa7085e30a02c3c91822e78023800606c28a3079000c0805823168bf823800792f29ce39e0400fcf9a0919319c240611202057dc0276204c163b02caeb9d6020,
  0x614544690d35120d4002b78587ec2102e000f255e1ed6d21a4388854df0ec491c4040035802dc0fa1099a021000301e914a28ec0c100006dd0ec48d113846240681700005c2684a01013e562ef3045d8733700330e41595b0600c4b148602606d62b6e160074413ff010001e486d0e10ed379c485a236392db03a06c004bb612064003c9794e1e7eb890fb214f183108456c15a287b620e21817000f242784a09b2b255176318dc21c82b2b60c64325fa401c0ff008000f25e50080080181085809a3c82603575205dc282604ee10f9c67090124408909c73cdb6bab0520b019207402180372fc046088c51940ce018003c979405cdb081120eacdb8190540b0f9848092b1c111880c249104b9c73a05c003ca1cd38d0602b050e280c8ca710e19c21652d60c40e96d032001e49f36de120248236da81c21860590064003c97940b8100173e632504c67090124308815f6ec5d83ae7583c163cf305605c0003f,
  0x8a81d8003c97ef09c26433852149b71fe0ce97c7dc800b22801fa6fa221100700f6e2c00929553b4110003c979507c10858088689b883e24b0f98e2392a83bc9b131a1ea74220000ec0f82233c150110003c979411a1f2391de4c54f0760010f21434a208110003c97954803481004802c06b7d008cd0f61fc66709c540490880f8cec3e08ca7d1cbd7020001e4926084ccd9a03e24a11c5443e08ca615a9450b00018e1a22a8216879ae08e000813d308c0018db192a80fc00117230c681700079304d800310842a04ba29042001e500875adf9d6380042e1e1bcfd702ea0f6b950fa1482b1e3330dc02100f057498040007921342504f958dc229a650562b0731bb02e0840700f3145e21a5113f69b82142d042001e53a474afa8ae82174ee101fba870cf0006bbf8687ecfe1f70840b9c40ab042001e69c2118245b91aa3888b0388350a47ecfb8697a4531e792122e9fc1f80010e218c20760d29b26650f,
  0x9b06c97dba90c249104b9c73a358003c9794004039592c00a81315d70805408b860112c4220b7958fc9c40d609a12874bad7587d815ce34b62b0040007952aa4417687235cff1f70e11fc18c3b8e7170d49c4956e71ce8e9000f28748b7758eb45b8007946586b3ad7583a5c40d733af0006bbf3df0d0ff1f7098358003ca7148304808896685c530915a0864140e9000f285bb881ae675e03bf3fa0ae798d69663580006d0dc7f86b8002b7240180d6000f29c520c120222599a014c245682190502dc0038790ae24220000101105bb8786f3f5ca8d20ac600bf87b010000ce9960dc348003c97d32b1b82fe32c0ac170e62b60c0189628e604d328b716e0021384c0600c5f88526dcb14cfc9e58d1400e8696e4b245003f14c090e111a8e6748e30b716e000d61a028c2dc003ca75adf9d6380088e1e7eb813da15829196088001e4be9958dc17f1960560b8730440ec9944b0b54be0368519d6d816822000,
  0x3ec7b42b111000f25e5006a02bea338e60a012cf99f05bb29c2686c056eb4c43ac01c7ba0f8692040002704f5883f4003c91ac0166b4a76dc7ce338a59c66c80b0222d83580002b0503586b000792f28160291ac5c8b03956eae5dbb0f31f612a5384d09ebadd680d6daea5d60fd5f4b742808e1f83cc003c9794204480fc0a07d83618801c5d0923c4790f19e39c30125bc1d8fd3882290d20b6f4e69bc3993e43f4003c9794294532149a210d332c80fa3f4003c9312db83ea665f93440483b2de3f0002c458e1407d800730f75bbcf27500e0798007920146b1b66e03a42485094e7cc6b000792f29d7ba875d3a1d60f03642584989546a3a4003c979435874cd3750eba741ad759400781b212c2950e8d6000f2653c8f3e6db8244d8092294423b140e18074816364bedd4861756490c480a1d2001e4bca2ca5add63ae7606b657ba9038eacc48e9000f25e54b12bae100b3860892b26b4946dcae452848,
  0x75819820d001721a975bab1062090e841000f28353756ecddcfa1f30ee1a8004b1343229dc0c30d40001c0410d41040006607010435066000f245cc425f4ee0358661068093542f778198003c979435a718f39c85807eb6d5d60c82504b6de3ed624ca9ac130cebad230035d61b39da25e7a097000f2402cd694e6b5b71f3122256710489b06c81a2eb044825628610b69bc798008ce35802cd694e7cc6b000792f287e9605f5405d18b80a12a65384d74eeb5d4bac3dc1d6789240faf15053c41ac001e48f31acea27400a00a3a4d680a000f25e51742c0e700537573cdda4939f6ee7a4813e172cefe27b9578339224084784c88141b343abd85407746cc8c5200a000f283705b0e6790c2bba776408003c91ac5807eb6d204446722eb094dbc7dac405723c8c21a1366c8071b12e93541f0d6000f25e50a51082990a1b207c038ba118000f28730909c6205b7a0c05610e5384d715145d6b84758e19c41f7,
  0x2cc56a2880b6ea109bb36d6ef37e5f8bb182c8cd98a60c6001e53870892c5bab766ee7b4318bb0c60001406a0d4001e4bca89e1a84bb86708598ad00b8a22f8211c08e8e54d9c7a1042e4003ca70e110f0882106dba2185f7f425c003ca056318b2b8470ce1cf1cfd3c21cc35000792f2802cd335aeb9d60c736424c4ac02360db85489f73913dcf39f7c27a43685b4b8198003c9794565bab760823c9d42d28826b441041000f2802bad89ceb020800792f280538576609dc23b408225c160290cc1a802ca791e6b5b71f39a336024c678bc0ce41404760e41d738e758e30b380a000f247d8fd5d612835000792f29d48662c03f47d9726db29c2504d01a0c9d696f758e31c706a6e0b742808e1f81980008112023dfe8fc720140fc06a000f2402ca791edb8f98489b012633b6d40e210480320c0ead009890a408d7e066000f29daba89d0eddd504100aeb5bf160758e01bacec6ec104003c979534cd6bae,
  0x1ac243230cc001e4bca00adf9c00971462e41cb6d158bac24866085145c23861762f0fe1f70b20e4003c90b6148ce9960300496d9b21522f0003c9104294d900e0246c0cb0940a50a8fbb881760005e1ed172000244df146001e4bca7e52c659b690cc575b68a501ae10211b270c04e189b0128198003c979485d902181353d42404914c6c5b6a5b78a0381c84a7886c91b42b072001fb84c430db853097000f25f94ac967225758a60b416d0c1fc7ee198003c9794dfdd60306fd23dd71ad6dd24668ce205018c003ca7513a03306375adf9d6380702e084bcab0033b1bb37559b2c453383430004003c97940ac140b96ea005bb3776407b5f6838a5696051c023602a4071b2002001e4bca89e2ec15cec810dd9ba95d708e19c3c3712e7b5ca8520ae158e01e34c81084ea2912e001e4bca172b61ba8426ed145bbb843dae19c38bb000f28aed23708e185c800792f2a69bae35aeb05c86a0c72adc3384,
  0x8a20e45480e02467e099b032c188068870967012e89c072001e49b28522797f2f34d612c048a058a7003f00d3eb04c0a03f22e495868a9000f256c2291122164988458a0380a1b26e50ac1f85e0fc45cfab0d24a178001737e20f8fa884000f25e53ad646eb0501c0780035dfac66433a41c8007933901c82b050012478c635a595b70ca1042944b9b2008001e4bca00adf8423807ee2a4210b9708e185e0ac5d612cfb0597102ac41083a0a8680209a126bfe1fce032c010003c9794010d8bc501cf10d92368560100004f09013a829f0156e205e000792db42784809d3aa770a9000f25e52171521342636e19429453084364e280738883f275c30697089645c848084db442000792f2990048092db52d9f60841285cb8470ce21c50846dc2f1330a9364048cb0760da6753780d1446cc548008a25745c8007920e4d6c8f6dc328410a514c198d936d08425cad451072001e4bca026e10d8386128e2215097
]

private def stream4_1 : List Nat := [
  0x1d22c278bc0d69ae2faff0729604e0140bc214e007401ab796341310e99ce1ca00e618c6f8da1c0a4007000792d6d499120c6001e48636e01362998801c04a0f9bb0ea2704f2593810f44280d1046253387d01c000318ab10418c003c96e00e42f0750e89662fafb6ba0486d9bb51c21458a8f0c6001e519f78a0380a3c422a8282f00079424047ce31020ad0638a08032804c8f758eb420000792f29c43867085745c96c08410005b6d9572fc278484b0100000ca098140fb009000f25e50630094063384f09d22d5c9f06dc1ac049ad8d6244411c08dce29e038877ee19c216c2ca2e41583e8ac8463a09a9261990b085008001e4bca00adf9c00090560a16c37008612e28b8470c2f01c9b201c04a0f9b05d41d04e25338021c06ade012001e509e852898ddbba7760e4003c93dcfdc1cc565b08a44200e01e6ca1489f8569ad7984b140024c496c9d21792a80900107c4206201202ccb185096210003c9,
  0xe2785373bf784f04070009f6990070000fa1cc2b97d010001e4bca9621105b80a958fc9c402b050010febad6fceb1c01f67ee17e13b6e1ce294532290102400200079538e598a65a08584400a0000ac141fd1ae012598a614a02018cc53fe634390040007d82f84d84e7f87385b15c3a00400075223c483ab1dc60802000792f28040410140a813001008398200508ceae5b70ca01c05cdb0918d6208e00308dce29e008b710efd0b3867082e4b61650840600e83e6db1d0de86610a004003ca00aeb5bf3ac70005c31cef11822ce12258dc0344288988a6e4ddc93096174092c531213c35cdf0fc7d43141f0280fc8b92561a05c003ca9f689cddbba77618c0008b1cce9002a2542e224429bb926049629880fc174003c90a01397d050000f25e53f71467b97d05d0f61d40bc1f0fcf15053c402e001e4bca0500ae632d86e010c25850172329b738470ce202f1b675a039d600e0002ac4105e000f2402b70,
  0x45211c2905732e1a42c99530a03c23800792f283a0315727b1f4ac56e465c248241400fc530675929b88b92524d4458e31d2a803ceb8472a6278d7047000f243587458adc8cb8241400fc33ac94dc45c92d116387216315401e75c670d12a66b84f1a208e8968638a1b23886e9445661d4003ca0d216505187788f143a0000a415d6319701e1a4ca86b000f25328ac122db1370690b21c43918930e03c33000792f29bf831060df8b14b509e0902ea650bcfa84139642ae561c06300013026ac533e148349970ba0015e4272ec16427800792f282243770f3f5ca8083c61081895b6fce01c09ed0ac148fb00e080280413264c89891481713cef04d1a859869e1781e0482a27c1750961dc8510c082a48c48d91ba16d3a017000d80838e351a12c003c91c442886292082001e51a16dc05c200833c2efde0bc25ef14c2e185a4a03c200007f416d7542f778100003c945299042817000f25e500e6e4209b7077,
  0x34ee0042bf7452104003c979405e563f208e1242084c09adb873c503fc0c4290572b665dbf07e700169fba6e4522884e26c02e001e48ae5d403c4f49d4be1f8003c94ca105b71a10cc7dcad8ac3ec1482b8b34dc2485f2694d803c4c09d362b6c4d0245be1f4710dc4f045083a8c082001b011420ea343e8000ead69b01070ea001e49131c4d79ac9070ea000188308e72d4b11b10482516da2d10a268de066000f244a8911049b86b8413046342d041000f25e504975a585d61f73ed4445605b166ba8c2c501ce03c06c1a4d219842a161348d0df83e9505882084b082001682cc350268258240825d433000794ae55e4270e27b4f7b7f72cdf9ca9762fa12824800792e2023b6e3421313284909e56c188309a058a5a9c40482516da2d10a268de047000f25e53ad7582b1b60b34dc2f80780d63e13c003ca09eeb5d60ad158124003c979418cadb7e70011e13ab94ca2b056847000f243304c09afdc3a842,
  0xdc0016dacd10a224de22d11628c003c979456c518911049ba1eb8a419445cb39534e22442c2a4d8108371fb0dc001e4bca74a6a5b73a7146ea13706da222cc3884a6e46144580f01a8b20d0854d828c003ca124234462e16e46f0120590d21c4b107e2f01c229879309465e2a3678828c0007e6dc03c069847a47102907028e7ee031cf3a07346a07e000b70211fb0a415cc287e000f25e50490829943f15b3ec7dc29057146244413ab30a03c06c1a34e9b13488511685820800792db8d48a34dc16c389856e403c0688b8349a45180012538c4608d5c28b1363720481c4b14cc07c8d85188411e4956e1c801e51ca31d41460022984a06a614078a3000494409c801e51ca31d411e0018895128ca28e4127108000931253b4204003ca6fe0c41837e96a588239c4048b344a2db45a2144d1bc0fc001e48911049b9d58d730411c003c97941302695d97839c654503fc046608310a415d799852b627006b7e,
  0x7483044d1b178a03c0f3c456c2b51b0570a81c0368855829791801d0b2128af8c623a494ee3142a43040031663854863000792db8de085130b6e9001d5fec7c2c80f30497c380c1000f25e53a87e52b1990e698c108de1aa10a2f1328b16fe0c1bf4d16dc8b05189804857db881d0e10b4c118d4dc16851800792f2826c2797813008c505fe271c40590d21d13705e30e1482bc9c78a6159d3c480e21da723d2762f0003c964e7d9c405e6dc8b0518980482c5370715fec04360b10010b44933a03a57c58ab80e4bfcc086c1620002a4b60c7384568700dac58929cd28e519431dc2442c40018d3041645680001e18c3806d6021f82c863000654c204a0c60000b8e67512b1f93a9082e20374279781305686302e001e4bca2ba56dbf3807eefcc568a99de22dfda25449444448854d8149628242c40f9e9901946a8d540ef15a0027d9bc15a0004608d4542a4003c9794e9532ba70dcea0188300c628cb1024,
  0x162dfc1837e9a22f1b70150001043738802a001e50072c00981515d70805408b8600805c1582814626dc38449fa784399e306210a91cfe0bedb808800792f29f94ac6641084db7f060df86884d099315b74d13406b24e08513c2713706058ccea3b0876e233833997136001e4a659a2db86898d0db33d3719017c0900e95f1a2001e48713fa3382c8ad12697c380d1000214acadb4580904c3712c41c01598215a634fe85a178001e48c109b09c264c56dce202f0d44492703a2c57142f0cb82413619db88d11400fd3712528a53c3031c58cce8ab0a8a183886e8d956626c000520ae1accbb3a596338438d40001d16299704819d808d1000f25e50c684e2f13709a0c03399d2c632e1496281d37e69de2c07112f111fd0c47af8c821091c43649c2ad178001e48590d2978670003786a8428bc1780005009c378318003c964e7d9c405e156685b70831829b83886d15a65c560c1000f25e50be124b499d22e,
  0xf804c2d80e7a0c44a395139a054004cca1e04d88b142a204c00121626760a58d850604c00117242c3007000792f280201586e111d438772b3f4041e3062109b6c8b01ce05c037e35a56c410286dc7842f804000f24ae9ed9d0158fb02b01c56c200824c49904d0985ac6c80980e000f25e53f2958db42101509b09c2636e8a0e200eaeb0b265c3385258a090d909e7f26b1d6bac852318de26e07e18090ac663005c0692505057c0a800792398ae8c64dc181630170560a26322ba20178d51bc5fe2244c0740b41a43598636e04c0e9c103a0000b95b0612d4b105d04805c0000f01a1ad62c9d63e091b92c907e48492b1802e001e4bca02a9957584a02e0ac140c16fe0c1bf0d102a0000b85930065db6052060b28b102402e001e4bca194125758176fe0c1bf4d02c4090c7cc13421980b8007922cdb69603ee9b8210520ae2444926c6542744c2db3640900b800792f29d48e64ca0541582898c6a8de085,
  0x12e11bfb866fc011773ea082124003c94cafa820b880802ad66b6e85820c0b81c388bee50c3804843887a2d5b626842a91460424220007947fcfe8090e6dfc1837e90663e1602403857c2080079207658ce39c92cdb48a514d240d90300488628217512e7fc1f01d000f2532bea02ae20202cd6dc05d7d824942b6c8708945b0a8419c403a26975d200b2d79af8e403a001e54ba03b29dd63ad03a001e505e104e5a15395870100003c96dcb34e201710ebec122db11a2153706da229b00e8000e01b03419502e001e4bca194054d92eb360090250942ea05dbf8306fd3410a98f8582082d81c59ab6cbe8850a4bcc0a8000947d8fb9ed07c16c2b8529a09c1364c113ab6c0b80079518dd48156fe0c1bf51408f29c4a2cd9748b56e51a5b60708b9490491c8afbd0504458a38d539c054003c90127b4fb8520ae05441047122eae2918507c070ba9c1048054003c959a71043a695b89b00e0855b6090e0afb,
  0x958fc86504c0620ac140093fe7f5bf8300e6df8af98f0300f0003c996a0c0adbfa01f0b5374b10140c4003c97940a9b6c8b7e50ddd43873c4e56741b2010790f1b9f062e79ce1717d4b581e4fc16814c0e800792f280201403b0ddd43873c4e56741b00105d4f1824062108d9093132b4d92b7e702e0002000792f2a563f26da1080ec2709813609c9d1cedba0fc9e038e20348400932c61538a418220540a234e074003c97941241402b0dc2784eb7f060df8af9ad04839962af399e124004294486e84c89d000f257d824942b148710f0a50813c9090dc001e4bca0922783737f6fc6b4731ba5e61484dac54dc69e610870cc1240008c11acf44d8008526e979899a16149628240cc67283cc23582a437000794199212381e2198003ca20241152a3926a198003c9088bec180242ea0f99d50b37c6c054849000f259e33b148284df044000f280e82b05011024cb17110f61538a1448300e800792f280315d,
  0x72a028003c90140a01585e156b35b74b11060c425059078fa8d92fb975318342db8be0628611e014001e4bca094165e281f788bfe631b21270084f8894600f0003ca31060c383ad3f0eb0188000941657f815000f24053ea0806c97dacd6dc39a7186c0d12e8e2186458b6c4d059030cf48f00a000f265a81f0600c4adb6e01e20848ac60149ba8880a000f28018153c70dcf139501000c003c97952b0653f2098995773ad75802415ce316c054003c9078fa8d90e67512b1d48ca7e41317d8700060541402b08200c003ca9c6055bf8306fcb3e8a4c794f2ea670877562096d8492584f9eb240206054003c9794e91d2bea7f47e4283a74dc05446c2d1242456d8492584fd1da421e8054003526a64102480079400c1402b0127fcfeb7f0601cdbf15f31e0600180079338c283a42c400c1815b7f4024fb9f94dc0f846c2d124244ba80d23d000963526a641001800794f15ce01f788e781e3e273e0f0003ca,
  0x160240900f12a208d93ab7520240000f59a03c000280567fcfe9f60e60c0c795f030048003c96da0296680f0500ac049ff3fa0c0398721ae57e3998f31a9a80e01f10b2fa864c68be024003c901a0117d1b203e24cd880f00039a5d22c5b622c11c2d4e016c2d33d01a001e4cd2962295d59b275202c003c912a11cd93a9014000b115b060010003c9794580150262bae11c3004776e30093ba71c0742100370ee22563f20140f21384d098db80681f83f04df8869038becc419c13c2942dac50160a015841006001e4bca016dfdbf1ad136398d39bf4d421e6106601600005c29a1c9a8504c234e6fc3308701600006cb116e034003c97940341402b082bec07c9d788f140680013d06d958300a457d628180820003406741480c2b80f000f24b10302b74385026e0c0b180680f3826f9f8c1f83626a0a18807d41e833f401a001e4bca4cb2c45bb8a9c08304803c000f25e500a09a131b73f90bc245cb1c1,
  0x1927cdb705236420a689927520d011bab41264cc1862014001e4bca04a324f9b6e364bec488829a2ea505c5e076eac4588a0a460d17b3843c184428864e20940006d0e217e2318d995178fb01f86534417825038094002d759a21a5f4c365222812800792f2805385064e10128c96dc6c97d891104ea4e0bab78060ddf8614248241a00a000f25e504c98f33412cca0169ba86892122f01dfa070786c8d989312c0711a95b05e094003c99b4230468835b68bc119b81313317d81d0e04715f83c00002805000090138f9812000f25e536d086028264821927cdb71fe7606c97dbae1cd38c30bac982f80c300a000f25e54c701602966b6e0246c84989646a6c5e23c5014001e48e6974ce16dafa45808c45b390e29b8494cc0240740f9233acc3c68012000764ed1d51a6074003c9794e90adb6f2c401c1782d46a784f7a041321382a2fb0e09b26591b238768090007920981515d1940582704c6da60d77042,
  0x2ba09c1901835abb8db88e0982415c9920a49a842a1e34622c048007940615cb6e19264a820820a50801617507c8524851313429134818000f242618f2f3328290578400b0ba81807c244414904dc060002db85cb34428894d8060003c9078029b70475dc0d01402b0860de6280a000f25e504c5dc11c1eacd752eae58883986ce25d02b5b6104053bb030eea65270a1a5741d80a000f244a882364eadd48470000f566ba901aeac190839952e9382db85a08c20800792f28d909312c6c11ab9c73a0f400043014028001830980941e000792f284688c9c63981e22f458ce16db391300617d8700766660003e05e588fbc6a4705047f2406a24fc1d8001d44b1a883c000f25e5077098f1403a165dcf1041882401000960ea6a20ec003c97946b5773a9098ae5b70257572c4404c1986b14ff02370a0c9c21930c09b9fd89c45e0d0003ca31018504986788f1412800792f280503d05881c12b85064e1265201,
  0x40419d7d89e94a0bd21516190400622502c40f802000794030ae81405a85cad8854d40be612424703c4060001fc40651aaa05e001e521b10a9aa5281407c588af8234848e0788140003f87bb4b046001e52090284d09b2a04704040a00079203012b6d44a16c2182f05a828342fb13c9aa528147a6f909b101540030003ca47e8f480ca30280002383d59adb9d4bab9622025d3389860ad9cbfb11732916032014001e4bca04c0a8210b9708e19c400a35abb9d48e6098ae5b70040500ac0c1880d019cc3bc5028f110505731208e3b9b798c9a8d2085008001d5859963306632c58be08e862c611a18138018000f26718045f40480f98830c1a0020009821656289b0469c163060024001e4bca014db8488950bc705dfbc0014001e484c6da60c0584759a03c1402b15620c050235b663c44885a209a82bc7956c0c0050007930b56e32d45621c4486d0b69a9388980d0bec050007920240936d01407812016,
  0xac7a406000792f2804baf070eb80600f7581e00b01e2b46c1d9894768ed529269962024003c936424c4a89646ab34154fd46c1f02e09f1125e21d00f000f2575b6d756172588821073f41e9a146a0880508712663c160650c80ac06000794025d780c75c0580f00a7585741602a05209d03cf9730145cba0172a0c8b8809000f24d909312a2591aacd6dc0aa5586f46c9a84f80c000f25e536d5d6eae58882106dba6180a07a024133872bae19c20090000880f175014001e503d9fa0982100f0b60a0f0809000f265380a6db2b00480402c0781215d04c09c1900c0987cdb750405abacc386940414962afc02823802000792165010520ceb157e02c052051038a814e238159ad962298440916e4b32848ea1d69392693805a0025333a05600261b3914c0500018f306165011f40a40300004809cae405000792f29b6804078164051ad5dcea4263ab3e6dba5888098330d9c2c5056ce44d812116fec06032,
  0xf24d683e000f28011ab7460ec003ca0046a9d1837000f28011a97460d0003ca0046a1d1833000f28011a77460c8003ca004699d1830000f28011a57460bc003ca004691d182d000f28011a37460b0003ca004689d182a000f28011a17460a4003ca004681d1828000f280118174609c003ca004601d1826000f280117f746090003ca0045f9d1822000f280117d74607c003ca0045f1d181e000f280117b746070003ca0045e9d1816000f2801179746050003ca0045e1d180f000f2801177746030003ca0045d9d1809000f280116174601c003ca786ee5cdb8b2ae014003c9794f99d14a974ce9c0d006002009f3811006014024d375cea1d53ac35b3a00480c02c0880f00a2b46c01502976609c49bb400e56e7bbb507003c61af0004001e4bca0f739c3d0333ca1bc369e74de14c5f2b803803c003b22e82e0038530ac67904c7d9ce01c003c97946c84989512c6c51ab6e73807c1507a0f6e78c0b9f,
  0xf291d892000f291d091000f291c890000f291c08e000f291b88d000f251a08c000f251988b000f251908a000f2518889000f2514888000f2514087000f2511086000f2510885000f2510083000f290b082000f290a880000f290a07c000f290987b000f290907a000f2908878000f2908077000f2907873000f2907072000f2906871000f2906070000f290586f000f28f606e000f28f586d000f28f506c000f28f4869000f28f4068000f28f3867000f28f3066000f28f2865000f28f2064000f28f1862000f28f1061000f28f0860000f28011d174617c003ca004741d185e000f28011cf746170003ca004739d185b000f28011cd746168003ca004731d1859000f28011cb74615c003ca004729d1856000f28011c9746150003ca004721d1853000f28011c7746148003ca004719d1851000f24e184e000f24e084d000f24e004c000f24df04a000f24db848000f24db043000f24d9042000f24d8041,
  0x6483cc003ca004c21d18f2000f28013077463c4003ca004c19d18ef000f28013057463b8003ca004c11d18eb000f28013037463a8003c95f83a0003c95f6390003c95f438c003c95f0388003c95ec380003c95dc37c003c95d6374003ca004ba5d18dc000f28012e874636c003ca004b9dd18da000f28012e6746364003ca004b95d18d8000f28012e4746358003ca004b8dd18d5000f28012e2746350003c95b434c003c95b2344003c95b0340003c95ac328003c95aa320003c95a6310003c95a230c003ca004ad9d18c1000f25558bc000f25548b9000f25540b8000f25530b7000f25510b6000f25508b1000f254f0ab000f25478a8000f25470a7000f25460a6000f25458a5000f25388a4000f25378a3000f25370a2000f25368a1000f25330a0000f253289f000f252f89e000f252f09d000f252d89c000f292109a000f2920899000f2920098000f291f896000f291f095000f291e894000f291e093,
  0x3ca67e410003ca67c40c003c9668404003c9666400003c96643f8003c965c3f0003c96583dc003c964c3d0003c9
]

private def stream4 : List Nat :=
  List.flatten [stream4_0, stream4_1]

private def exports4 : List (Nat × (Nat × Nat)) := [
  (1325, 0x8000001080000, 0x100000000000000000109),
  (756, 0xc000800008216, 0x8000000000000000000000000000200000000000),
  (753, 0x242820082400, 0x1),
  (798, 0x400000006c4, 0x201100000000),
  (875, 0x240860082400, 0x200000001),
  (190, 0x90800080000, 0x22000000),
  (610, 0x1800190001000000, 0x2000000),
  (261, 0x1000000051080000, 0x100000000500000000109),
  (319, 0x10000005000000051000000, 0x500000000000),
  (367, 0x8000d0071080600, 0x800000000000000000000000000c400400002109),
  (601, 0x4000442840180684, 0x200100000000),
  (587, 0x1800090841080000, 0x40002000000),
  (174, 0x1800090000008000, 0x8442001000800),
  (175, 0x20400008286, 0x0),
  (221, 0xc0000000c000000, 0x100000000040100000801),
  (263, 0x7000710020000000, 0x100),
  (271, 0x10c00000286, 0x400000000000ce000003000000),
  (173, 0x30441008204, 0xa00000001),
  (177, 0x808194071080000, 0x200000002000000),
  (202, 0x8040b0420288204, 0x800000000),
  (228, 0x4000000008204, 0x2040000000000000),
  (196, 0x101000000c0000020200000, 0x200000000000007005040000),
  (245, 0x140000018c0000000000000, 0x0),
  (180, 0x8040d0060088e04, 0x8000000000000),
  (185, 0x8040f0820088616, 0x8000208042000),
  (189, 0x4000000008204, 0x48000000000000),
  (248, 0x800090c20088004, 0x24002040001),
  (169, 0x804090820088616, 0x102042001),
  (254, 0x5000020000206, 0x80000000a040001),
  (266, 0x8200420, 0x10142000),
  (224, 0x9080000, 0x100000000000900000901),
  (171, 0x4010840180604, 0x8040100000008),
  (178, 0x40820082400, 0x24000000001),
  (25, 0x20004, 0x4000000000000000000000000000000002000001),
  (57, 0x2000000c2000000c2000000, 0xc00000000000),
  (68, 0x1080000090c, 0x100000000),
  (55, 0x4000000000104, 0x41000000000),
  (53, 0x8010c, 0x4100000),
  (126, 0x82040224000000a4, 0x800000000),
  (198, 0x40180008, 0x1400),
  (204, 0x1004000200000904, 0x80003100000000),
  (239, 0x180808, 0x41400),
  (84, 0x240404c000000184, 0x801200001200),
  (236, 0x4c6060200800904, 0x8001000000001),
  (247, 0x100200001046040000000c40, 0x500000000),
  (249, 0x4c4060002800904, 0x9008001100000001),
  (260, 0x8080060002800008, 0x8000900080001),
  (230, 0x21002100000, 0x205040000),
  (244, 0xc100c100800, 0x1000),
  (200, 0x60006000000, 0x1008000000000000),
  (229, 0x40100000, 0x404000000000000),
  (285, 0x180000001c4, 0x400000000000),
  (291, 0x18000000984, 0x8000000000000000000000000004000100000000),
  (179, 0x200001006, 0x480000000000),
  (193, 0x4000000040100808, 0x80c001900040001),
  (235, 0x2000000c2000000c2008000, 0x400000000000),
  (203, 0xc20006824290012c, 0xce4000040c1201),
  (268, 0x2800080000002900, 0x1000040000),
  (120, 0x4000000000000002600000026, 0x22000000000000),
  (188, 0xf200020062301000, 0x400004080601),
  (191, 0x4000000000000000c2000000c2, 0x82000000000000),
  (206, 0x20200000, 0x20000000000000000002221),
  (5, 0x2020004, 0x4000000000000000000000000000000000000201),
  (24, 0x8000000000800080c0000080c, 0x40000),
  (26, 0x14000100c2000680, 0x800000000000c022004080000),
  (31, 0xc6000004e6, 0xe6000004040000),
  (52, 0x1964000002a6, 0xd6200008040000),
  (32, 0x800880042008e80, 0x400000904000000),
  (45, 0xc0000000c00, 0x400000000000000000c040000),
  (62, 0x400000000000000260000002600, 0x2200000000000000),
  (69, 0x100000000000060900000, 0x100000000000000000005000),
  (87, 0x40001000010047100601822a6, 0x40000000000260000908c00c008),
  (15, 0x1000010045100e1180000, 0x40000940800d008),
  (117, 0x840180000, 0x102000000000),
  (209, 0xc0000000c60, 0x400000000000),
  (214, 0x1042100000, 0x6000000000),
  (232, 0x10610090c, 0x4000000000000000000000000008000000040401),
  (250, 0x4000e000e00, 0x100000000),
  (252, 0x6000600, 0x10100000000),
  (279, 0x4000026000704, 0xa00000008000008),
  (257, 0x8100808004, 0x404000000001),
  (105, 0x100180908, 0x24040001),
  (186, 0x40c08c0180d04, 0x100000000000000000a08000300000018),
  (150, 0x5000080100104, 0x8001100001011),
  (56, 0x808000048180c00, 0x1200000000000001),
  (79, 0x800000000000900, 0x20100000000),
  (0, 0x2020a04, 0x4000000000000000000000000000000000000001),
  (7, 0x442, 0xc00000000000),
  (74, 0x80009804880000000000, 0x8041800),
  (92, 0x420066a0, 0x1b00000000),
  (106, 0x60082002620, 0x401200000008),
  (115, 0x420042000204, 0x201000000001),
  (78, 0x804090860102604, 0x8021300000009),
  (116, 0x8c048d0400000000, 0x8c048100),
  (124, 0x80009804880000000000, 0x18040000),
  (128, 0x4000000000000000000009004, 0x400000000000000000094000000),
  (131, 0x4040000000000000c6000001426, 0x62000018000000),
  (142, 0x4000000000000000000001026, 0x4000000000000a2000094000008),
  (125, 0x860001cc42082626, 0x66000214040008),
  (168, 0x8000060080000, 0x44000000000000),
  (98, 0xb600018842083626, 0x66021314048008),
  (172, 0x280000202c, 0x1000000000),
  (197, 0x400000000002420, 0x240000000000000),
  (205, 0x84010000000000, 0x201000000000),
  (16, 0x2020206, 0x4000000000000000000000000000000000040901),
  (13, 0x10400000104, 0x400000000000000000005040000),
  (18, 0xd78000017e6, 0xfe00000d040000),
  (22, 0x4a0, 0x121000000000),
  (63, 0x80100480, 0x200000000000000000208000000000001),
  (67, 0x1000b000b00001c0, 0x0),
  (154, 0x600060000000, 0x44000000000000),
  (72, 0x2000000c2000000c2000000, 0xc000),
  (20, 0x2400000000002400, 0x1500000000),
  (48, 0x90c08201104, 0x20000000001),
  (2, 0x2020706, 0x4000000000000000000000000000000000040801),
  (10, 0x40001306, 0x4000000000000000000000000800000500000001),
  (12, 0xa000d00e2100200, 0xe020400000400),
  (28, 0x8004000000000000000000009224, 0x0),
  (36, 0x70406001104, 0x800000001),
  (59, 0x5040600110c, 0x100000001),
  (60, 0x204000006001104, 0x8000000000001),
  (70, 0x1104, 0x4000000000000000000000000208000500000000),
  (17, 0xc000e00e2000200, 0x204001e00000400),
  (23, 0x4000f00ca500206, 0x8000000000000000000000000204001e25000c00),
  (34, 0x440000004400000, 0x400000000000000000004440),
  (42, 0x9800990008000000, 0x1001800),
  (3, 0x202030e, 0x4000000000000000000000000000000100040c01),
  (9, 0x42800200, 0x1c00),
  (1, 0x100000000000000000000000000000000000000, 0x0),
  (4, 0x1, 0x0),
  (6, 0x24022400, 0x0),
  (8, 0xe0000000c, 0x0),
  (11, 0x20600000204, 0x0),
  (14, 0x100600001004, 0x0),
  (19, 0x1a00000018, 0x0),
  (21, 0x200a00002008, 0x0),
  (27, 0x5200000050, 0x0),
  (29, 0x21200000210, 0x0),
  (30, 0x44200000440, 0x0),
  (33, 0x104200001040, 0x0),
  (35, 0x60200000600, 0x0),
  (37, 0x240200002400, 0x0),
  (38, 0x300200003000, 0x0),
  (39, 0xe00000000000c, 0x0),
  (40, 0x206000000000204, 0x0),
  (41, 0x1006000000001004, 0x0),
  (43, 0x1a000000000018, 0x0),
  (44, 0x200a000000002008, 0x0),
  (46, 0x52000000000050, 0x0),
  (47, 0x212000000000210, 0x0),
  (49, 0x442000000000440, 0x0),
  (50, 0x1042000000001040, 0x0),
  (51, 0x602000000000600, 0x0),
  (54, 0x2402000000002400, 0x0),
  (58, 0x3002000000003000, 0x0),
  (61, 0xc00000000010c, 0x0),
  (64, 0x84000000000184, 0x0),
  (65, 0x1004000000001104, 0x0),
  (66, 0x808000000000908, 0x0),
  (71, 0x4008000000004108, 0x0),
  (73, 0xc00000000001c0, 0x0),
  (75, 0x840000000000940, 0x0),
  (76, 0x1040000000001140, 0x0),
  (77, 0x4080000000004180, 0x0),
  (80, 0xe00000000000000000000000c, 0x0),
  (81, 0x206000000000000000000000204, 0x0),
  (82, 0x1006000000000000000000001004, 0x0),
  (83, 0x1a000000000000000000000018, 0x0),
  (85, 0x200a000000000000000000002008, 0x0),
  (86, 0x52000000000000000000000050, 0x0),
  (88, 0x212000000000000000000000210, 0x0),
  (89, 0x442000000000000000000000440, 0x0),
  (90, 0x1042000000000000000000001040, 0x0),
  (91, 0x602000000000000000000000600, 0x0),
  (93, 0x2402000000000000000000002400, 0x0),
  (94, 0x3002000000000000000000003000, 0x0),
  (95, 0x5100500000, 0x0),
  (96, 0x401140100000, 0x0),
  (97, 0x801180100000, 0x0),
  (99, 0xa100a00000, 0x0),
  (100, 0x202120200000, 0x0),
  (101, 0x802180200000, 0x0),
  (102, 0xc100c00000, 0x0),
  (103, 0x104110400000, 0x0),
  (104, 0x408140800000, 0x0),
  (107, 0x300130000000, 0x0),
  (108, 0x900190000000, 0x0),
  (109, 0x600160000000, 0x0),
  (110, 0x51000000500000, 0x0),
  (111, 0x4011000040100000, 0x0),
  (112, 0x8011000080100000, 0x0),
  (113, 0xa1000000a00000, 0x0),
  (114, 0x2021000020200000, 0x0),
  (118, 0x8021000080200000, 0x0),
  (119, 0xc1000000c00000, 0x0),
  (121, 0x1041000010400000, 0x0),
  (122, 0x4081000040800000, 0x0),
  (123, 0x3001000030000000, 0x0),
  (127, 0x9001000090000000, 0x0),
  (129, 0x6001000060000000, 0x0),
  (130, 0xc0000010c0000, 0x0),
  (132, 0x84000001840000, 0x0),
  (133, 0x1004000011040000, 0x0),
  (134, 0x808000009080000, 0x0),
  (135, 0x4008000041080000, 0x0),
  (136, 0xc0000001c00000, 0x0),
  (137, 0x840000009400000, 0x0),
  (138, 0x1040000011400000, 0x0),
  (139, 0x4080000041800000, 0x0),
  (140, 0x5100000000000000500000, 0x0),
  (141, 0x401100000000000040100000, 0x0),
  (143, 0x801100000000000080100000, 0x0),
  (144, 0xa100000000000000a00000, 0x0),
  (145, 0x202100000000000020200000, 0x0),
  (146, 0x802100000000000080200000, 0x0),
  (147, 0xc100000000000000c00000, 0x0),
  (148, 0x104100000000000010400000, 0x0),
  (149, 0x408100000000000040800000, 0x0),
  (151, 0x300100000000000030000000, 0x0),
  (152, 0x900100000000000090000000, 0x0),
  (153, 0x600100000000000060000000, 0x0),
  (155, 0xc010c00000000, 0x0),
  (156, 0x84018400000000, 0x0),
  (157, 0x1004110400000000, 0x0),
  (158, 0x808090800000000, 0x0),
  (159, 0x4008410800000000, 0x0),
  (160, 0xc001c000000000, 0x0),
  (161, 0x840094000000000, 0x0),
  (162, 0x1040114000000000, 0x0),
  (163, 0x4080418000000000, 0x0),
  (164, 0x10c000c000000000000, 0x0),
  (165, 0x11041004000000000000, 0x0),
  (166, 0x9080808000000000000, 0x0),
  (167, 0x41084008000000000000, 0x0),
  (170, 0x110400001004000000000000, 0x0),
  (176, 0x90800000808000000000000, 0x0),
  (181, 0x410800004008000000000000, 0x0),
  (182, 0x1c0000000c0000000000000, 0x0),
  (183, 0x94000000840000000000000, 0x0),
  (184, 0x114000001040000000000000, 0x0),
  (187, 0x418000004080000000000000, 0x0),
  (192, 0xa000a0008, 0x0),
  (194, 0x4000001040104, 0x0),
  (195, 0x8000001080108, 0x0),
  (199, 0x40000001400140, 0x0),
  (201, 0x80000001800180, 0x0),
  (207, 0x800000009000900, 0x0),
  (208, 0x1000000011001100, 0x0),
  (210, 0x4000000041004100, 0x0),
  (211, 0x6000600000004, 0x0),
  (212, 0xa000a00000008, 0x0),
  (213, 0x12001200000010, 0x0),
  (215, 0x42004200000040, 0x0),
  (216, 0x202020200000200, 0x0),
  (217, 0x402040200000400, 0x0),
  (218, 0x1002100200001000, 0x0),
  (219, 0x2002200200002000, 0x0),
  (220, 0x4010400000104, 0x0),
  (222, 0x8010800000108, 0x0),
  (223, 0x40014000000140, 0x0),
  (225, 0x80018000000180, 0x0),
  (226, 0x800090000000900, 0x0),
  (227, 0x1000110000001100, 0x0),
  (231, 0x4000410000004100, 0x0),
  (233, 0x6000000000000000600000004, 0x0),
  (234, 0xa000000000000000a00000008, 0x0),
  (237, 0x12000000000000001200000010, 0x0),
  (238, 0x42000000000000004200000040, 0x0),
  (240, 0x402000000000000040200000400, 0x0),
  (241, 0x1002000000000000100200001000, 0x0),
  (242, 0x4010401040000, 0x0),
  (243, 0x8010801080000, 0x0),
  (246, 0x40014001400000, 0x0),
  (251, 0x80018001800000, 0x0),
  (253, 0x800090009000000, 0x0),
  (255, 0x1000110011000000, 0x0),
  (256, 0x4000410041000000, 0x0),
  (258, 0x1100000011000000100000, 0x0),
  (259, 0x2100000021000000200000, 0x0)
]

private def stream5_0 : List Nat := [
  0x2fe800363996fe59cbf90001c8284d7aa2001b1ccb7ecce6a80006c732df8b397e2001b1ccb7c6ce5f18006c732dedb397b6001f9bf3000d8e65bd0672f400054ca98002a654c000d8e65ba5672e940054ca98002a654f001532a600009212a6b54e001532a6000a9b5340054ca980026654ca98002a654d001532a600075aeb4003ada98002a504ca96001d6bad000d8e65b7c67352800363996eb59cbad000009bcb79000d8e65b69672da400363996da19cb68000d8dafd49000d8dadd48000d8da8547000d8da5546000d8e65b3d672ceaa28006c732d9e3396755100036366b50c00363663508003636575040036364b5000036363d4fc003626254f800363996c3d9cd3d000d898630c000d8985b0b000d898530a000d8984308000d8982304000d8981b03000d898153c000d8980b01000d897ad3b000d897a2f4000d8978af1000d8976d3a000d8d73539000d8d72ae5000d8d72538000d8d71ae3,
  0x9cf2fc004bd97a001b1ccb96cce65b00097a00a5e8009692d0004b49680025a002968001b1ccb95ece6578006c732e5733995c001b1ccb95ace6568009552a8003639972999cd5f000ee6af00093002e4c0006c732e49339924001b1ccb91ace6468000f016a67d5d0011d23a0006c732e393398e4001b1ccb8e2ce6388006c732e37b398de001b1ccb8d8ce63600072733aae0008d11a0003639971859cc61000d8e65c5b67316c003639971659cc59001146288006c732e26b3989a001b1ccb898ce6260006c732e24b39892001b1ccb890ce6ad80087f568003639970f99cc3e000d8e65c256735640036399708d9cd58000d8e65c22673088004758ea001b1ccb83cce60f0006c732e0e339aae001b1ccb834ce60d0006c732e0c339aac001b1ccb812ce6aa8006c732e04339aa80023ac750000bc18404aa6001b1ccb80ace6a90006c732e02339808001b1ccb804ce6010006c732e00b39802002663fa,
  0x7161fc4638e5347b446c1d63a3c1bc944582d540b3543007181e03c000d8c0229e62c07d3c02704d1963336c1e04e1020f0000d8ca21b86aa0f1aa4ba71a4701e0006c732e56b3922a6bc9d93a36e510003626c61941e027802d5407b544ece346f0e11babd47d8e88e8829611442804491da6c2420f0003639964588ab3935e4209d26e8e8002574ad802001b1ccc06cd64bca78008d6c04cac04ed70bdac2096124a211238e8fcdc117370001b18578e8e280fb2a2d8ca5f98006c732c422764670759c81b02d56d3c4c0212458d7ac1196b040008403a0395a29e4f01b919c1d9592b40b2c24ec5108923f37045dbc8006c73304207f05cd240080f026ad14f3480dc7ad19c1d95a456571af7464ec9d00e36ec740036361f5318eb48638d29f98046f20d418c01008001b1ccb636d099cb3a634d0e3ac8f94b2d25e806992d119db3d9ca62187b3e0f8c3c004a5993324004c9005324004c4ab1580004bf,
  0xa301a43744b7e67241e0006c60aa4203c66809812b3370470dbe82338b26834b8b75346443ba353406c0fc625680f0003626c60f0015288070348b38e1022342108b0f88c4ed06e10a5a4f181f0260bca938204e0f0001ed534214a202f70410811a9b38a06c34cd4084000a244b0d21b9f99c9288001b1801009351ad00c6b2a6c139d43a4194321695bcdf88290460c5100036238870c179161168c6258697e64580029a3da3c2258697e6458004d4a3006c0b41d74730084916a623c00003c1e00bdc10420467164d06975338a01c0da30a68463a389406c070503000f0003628663c045a318961a4373f33923c0004e281ae394d1ed1022344a0f0390b80208650dca6c0d80e3003c00036209c14df9a3145a448780f00000740fab70c92dcc0016224002664bb61ec5d4f06595e058c000e63209ce90f02184f5610f00012b15e2c22243c0001c43861382982f866fcd16a330782581e0006c6fce71233,
  0x78001b183c08e108a2324056c8e199b05322203d084a0737dc5d44896cfa274cf0d00f00036299822c47804462e28370230707269a076360001b1ccb908ee19ca9999eea44587c0d2cfaa218e0185c429c4b3900bc119c52880026602a004ee2421610845103486e36022c3e33ea88638061710a712ce402f04671421000998004c816b01c07c0637d358ad86493e128430da28f27603db51b00005c48b0530a020441d1a2d6001b14cc716009d4990a88cf83da3110e230f6a9a22c06c0f80e6fa6b18b2b60caf0ca227c04c0965d3825ba4709b0230a6714f9c4672c4b6589011a64dc7120a4d0408a20006c632c1604ea6a10411cba2384b49b1ff288002660c90025ac8610b01e6c0de13b1960015dd5b1963251d8c9001330b8a9b99e01029827390458004cc00270ce202505e14c274332e207c0600e74cdf517a2b62c214c8b170fe1b9c751983aaeead9171963251f0420000f18a4840f40ae17c33,
  0xd8dad36c6b23ae8551024e9d8001d44760080600e4d0fd81602f4d8eb2829d400008c139d14d800219cb045b3803f9eb872215340006c6e4cb835e0a6179ae9d8476001b136368e1ed16b848202584c2833968c4ea05c50809c1343f5ae0bc3fb6c9c23ac7c35aa3c985ac8b5a14750004cc0180380f80131c69e5d87f128798ea0006c4d8d132c8aa90cc4502368e0ac17acb3cc70ce284e0daca267b27044c94a8b23378001b1002626125132c88470cc4502305eb2d4d1c509c1b4114cf370001c40020780b4140240520b8e29b011e1f045944842d1e6733ea886d00695d8d20e4063b331c0f00036300463c063936bc075ae9929fe27c42bd73ba0ad9715665aca5959b4000a65e04201220e54d95d01c6c00003c01a088af02570408ce28420f8511a3a8399c1381e00011e22c3486ca3251000362534c4c4388a0d28c4210006c60f0013131161f047b4799ccfaa218f018e4cb835e0a6141ae9d8,
  0x678cf83e9460d2139189c48e12a80f946000d8872a2d0a712c3f9c946319e3800e28c001b1ccb0f823d9cb3e313510950006c4d8e65ccc0026219d33c67c1f51687f3f67b44708d1286680fa9e95635d811052009107280068a0f0a30280480a41682e1ca12824a82078001b1802592716aa08a112f59a3d170d41b4ea96116e0701115d1bcc901c82b646e14728006c670c6f39672f4644b2e225cdd12550a17837800363996a64d6b391082004e98d42a3946f00023a374708de4208368e8b716e001b1ae1254395240e50006f0dc04aa9c12401282055210a300d044fd8af1515060981280f0272a0e69460007500104e396a0c31ca94f00300701f5692584d0a110a430c71a73cb12017946510b1c8a9460008eda387b70848ead1e504e214a94bb0269e00002505e008ec36c9721793b0f8466a10c7041a0a1fc41bfc56f4793092316a2152c923000d8d8b81d70069d74a0612648c7c51e4c29645a923,
  0x142e5d19189044de5c0168506139190000d21b28cb8000025a7ecfe056270a89c37ac04c2acd76f2001b1363806208403d644ecd0f5cd63701a836b330568c8a909601e6551900004a0a2019d4aab36c50374000e20a30280480b4171c558211db52a699cba44784e045179cc146000d8836144442a644836a000755410695820000114638e08c139c558211d8e9605d21381128328c001b1ccb288b1d9cc0963a001534ce254ba4000690d94628ac706fa039638004f092a6b02209ca0d608006c41a4a20018128c63808c018038dc2dd3001413c0009acc4c9524a0000300701f01518a31969014001b13a34621a625a844880001282f004750a347308e0a8ae80e4211c28c4098064a95094600112cb81710dc1d8e4a100005181515d628038488903365180001c044578ea00028c00604c0311f36ca300028d358dc470a301a62586e7e6724a300001807e6a4d70dc6e0003626c732e6612a002ce989988,
  0x96ce34710000785187104709544c1e0006c48c80139d092c4d4102a05c655d63c3708b59c302304f204271e772ee59418969b74603f85c5083ec712ea1c4002aa0a09b6cfaa23c30013300e022004751fb2832a20980980f39b2a1d60006c541011a6c3ce1704b23170c001b18256e80bcea3846d8e08271cb506762548631f0179c332a046ca6828d0144261d600e03eeaccab1712827d2da5d24c6540027632c27041ce07580013b062484009b60411f1414680a21307a04d51831cff041d1e4c2e185a80e4b269c4a386000659b60e870cb9c9238600133000b16312340418d0000e59423ab484001b14ab33635c6851b484400680006c4eb21c9ea3d608c4d0947051b50f80c01c174d3a2173ce080038514426116bac000de66db85000d8a1c9ea3d6db013c811342502ad1881815d4231803e3ed3dd0f1d0e08000830fe66d1780eaa0de40036244d44d645546e808c139c54640b4172c146400001555,
  0x48426208995000d89b19bc44c0a017554114715a3a277ac1b66781c0445b4aeced6c2d75b035f28c001b13881c4519529c508e6541682e582388003626c66540e0223a8df4cbb5d11cd7cda360733115b0995000e00a229a12f554f99b40000a0129d49ce23c46b7d9b47ec07083334518003631c400823a3238a5181682e3601f0a208b11e5819f04ea886d00e0222ba5b5c9d2f6bad84060886bed80d38e200051801022084510b028309c5180036228c5bd8987677022c47a830566a40dc334885180002804a0bcea4332deee0151b02ba22c075184208c8000e238a8c81682e58238800195044108a24d6506139190006c451a9f389504abc1dc9a32a001b10690d85125e182ab003118ba328c001b102804a0be199d428ce2918ba3116030d8182076ee4711c61c4001b138962622cd4d1801912d42146000d89b1ccb0dcce51888774622c4642f71c030071b05341f66a1808c40aa5d19045a1416691c,
  0x24018835cd69a6ed191b24464002660017cd3d4158747ec5a4dc0132a44800004d0a33d4590006c544e990590b408c139b4a2ee5cf3cdb12c088de02d05c7e0518b22403d9262544a42b0560005d0be9778b2164001b19c905654679b2364cc94de00005e0c0e49b40003896494628c0019f34742665400363050094013743a86244c22509a18835965543359a785869c6f8a30006c54590e55468e3880007c6440f000362a975481e53e04609c7114654a11c1d54e092c4d4103b05ced8cab979ce070115505067442703a00009417b743a939c4c39e3d08b60809a3b0a0d1985e485044ca8006c489aaa37438a0e81682e5820e8003626c70d2ac00272e6245081c044750cbb5d6bed81b098473213836b804342582acfd3860e81d00068a008a339d09412589a820760ba423b632ae5cda06309d4b94182228c001b1ccb70c7459cd547ecd1c0723b3680001282f96075219a33896a100700c4fe57a76268,
  0xe41b55ba32000d8e65a836728c8311cb2cad39a7a320008b44b2339d8159192320009482ba3310e2684b4e944a08436a8462c1d41b2dc4a4001b1ccb3b0a0d9c8215081ca5ca339d8d69aca320c5270b2b4e69e948003633828b43fae010a890323160660da639d00460e29db6c2368c800363004b6c1b02a28c26112862938728b29cb66005036b2f2ce518001460ae8cc438969d28941006d62c518003626c600ce5a83952188110219a28b61ac1503a25840c1734cd65ad146000d89b1ccb328a8e6cb3901011ea237ca2c1e44121b67c89c2b9666b4d64ea82e812518500820001e44108005009680a1b000dc41b02a05d4004b19302c03ca8946000d8e65b4468cce59d33b67a6226c87c67cd1caf8ac000d8e65806692c700133a690c781d31f688d199db3d6433681e195aa851856232060095261d4542624268984360e80005a0b26d1260006c75681182772e2ca6da130380882c85a3780b8aec37,
  0x3ba0000d01b29eb80000560ae6d1608006c6008e382304e71560b133101a6a251867c232381dd0feb366a0215340b4171d53ba001b1b5a036d654d1d505cb34003621165111885749402262177040b04002824940b811275494001b107c0fb04989cda4a409417ac13a8020ccc4c11a8c67347003a084a7a52000d8a660025320a9482a30ae59918c70036068a7ac1000138299d445a3943fce73f6235518003687102aa90000d896b2db9b408c1382a38a70c34855462232381ee3e71283fa9a036086afcd488c726063bc12894800310104949a294668ec4c3d84ba2c518003626c600aab4cd0101168b4081122299f2277ad5102996a9bad540eb5446474412d534a40001a0372ba8c8003626c6d1c238020f61ea8b412a9612c22808a4c5181282f3a88c84c2250c45951234f10a24da749c3968cc368879ab3a4fc8160466754801d28c001b125206e09c191d746415d1988713425a749f95b889410881,
  0x6c623c4587c004d1eab4cd010cf822d4438e08c139c509ce0072a7504463c0d970726141af1d86ba3940002d05d084728a13ba0700ece41ca002660018d25740f839322eccee8003f0b4de00910560e56e8500de9fd3a01d1ca000eed5699a02022a4a06009417b745de4aa6d54467c1f54c82a1aaee28a96b11a07cfda7413220e59ba8388354000d5546ee4e49c4a2b2cc468d5001334b522d5463943f9b44ea142338d31aa001b12d788c34c80a3860c354698003a8bbc0036238e08c139c549413977b130d21b1b551505c236aaa1fa30140462dd4940009508f289178113985de001250690d8ba9b5515a300a8461ef3e6249250005d011ceeb745de774001c70467157524a626022620202ee1b4353a95de00034944aaa0b4171d55d4001254d609c9280054b08a12c043139880800a2529a6154311c638a0bd74000046090a7252000948011dd06009417ac1a311c045ae03115119f166042578a781d,
  0x280ae4828006c64d88e50e40c3a07800068e11d60d180fae2c46087534e388908d628328154d43da06c0b0f05372ec2a84103a9ca5bb7e62c41082b06194001b108c11602010b1253609c8900004ac527102a3daa402705345a3293902304e9c4e329b0ab2e93811c6dadb07d8ca000d8cb8b2a6530c46512235e04c892701940025da9e83b2b2569af00007c0d80b976a796141daae454651af210419200ca00133012a9000201d4d81f0372ea5da9e5844720e41d22adb0652c42703ec9126d244000e32710aa03d3817100023c4587c68f55a6680808acfa8c544897385702102e25c03606e7e6724728001ca0098984b38e08c139c50d21b1c59ddaad3340423809ca64c802e0555113ab3e67e0883d96ba3007c0d88c10e7b8f9cba88c2488e0cd1fcc59a03906826ce794f1198330003639961f5d9884672cf9925446466351c00068e11c3d87da30b6e093a310e0a94d2cd04270c1118297607cee800,
  0x660e399788331e1bc00363684575a181d1945e19f06fa880c813ce4a0e284378006c732e688cc99ace5980470ac59997978000d8d9f0450055127218f142d6a99b590467e0378910de001a38470ad35da292a244001b1b340660d199be2a04cc1d332f22c001b181c3a80cc133d38427899808e65f13cd380820a0001402905a0b812002a000ce7f88e0de0220c3ff6e215e621cf044050bb9730c4354004cc005278ae81c03a3319f12aa89390c78a110af5dc5add0561c0379562f0058378009a33342b371198001b1363004355a28cc060094179d48663958984b195062668082165a9aab547148c61787d320a6415105194001b106909c109189c83922304382304e9125d01f1e0530858006c4d8cb535501ed514794a4e0e28e308502c195188f011821d7b9fb1d03e04690b53645813bb83a51888281d584a7a5610c20a0007d80b03f2e92ea9e04e42ce91053644248413a4dc42c0010c8e842c0010b,
  0x9a0d680d80f6b25794d3330fecd49f86c62c0d8e987266f2ad9c0d71ac90d811001ac001b1ccb6228bd9c8237f07489f8006c6009c01100fb0214cce2a300a81b86e2444f8ba96362ed544a35471c20c3fad159c1408800003ae840d01f9d84f8001ee3da20c91000220074a415d52c8c81503611cfae7e110000d8e658d5866ce59d345a30d1c374cdaac5a98bb3e01e2159e18d220001b1ccb9b55559cb3a6794619f06e9a2354003630f822c478021aa414d78087061bc8b02f2200d81b9e13c50844fb3071ccbc4198f0de001b1ccb0045759d33303acd4914cd67c4a99e4339c93868c0856b4d66109de3b2ce19203866ec8cab0161901a427283220000641ce3ba1d834173190001b1ccb27c42886a06672440a09b537431c628c827e8fd203180ee320004f0372818001b947c314dc800576ae4881dd000d89b1ccb244d1c140256728c5a2c03312488004c4aac6bc0036322c0083783606e78a1088e,
  0x116c34e529926f189de0790004f41715d038074620c4000d88011d427e075bea3252c574af08e06ca6e8101b03e4f9e8999a46af48391335c6c89e93d000d886202a06c0dc80403244b5811934124234f9b8e1064fc003160d87456807f71ca6a0f88112806e5d29e2384d416366a22ddc978ef2689f09a0006c61f4480913c4440004e29b5210800006c4d8e65b0f0045e14cb3a1201f59f33c9c936c44a385ac09c620006c60bc140255de4004808d6fa7ea7138e03a0a81b0374364883f883536440b551823821c9fb6c25a1b1441364083106125c184001792f81de5a8002bb57250ca18001ae8b517b1708e1c90e93f000d8e658690dc8b517b392c6c5c2385010a874880006c40088808c1ac1f6aa4e25320a81b836244e8d8b06c1aea780e81f034a58ccd237a2af48391335c6c89e9000002144a38e12e8b51784799b450280d7000d89b1ccb85ece59d4da33266e04b3c03ecfa68ccd0dc11c2acd4,
  0x1241b0003626c6c58cc86c5a0449d195283f3b119d2c6b41b82b8646b25de0a41760cc1c6e06c00006810cec53425c890006c431046ce6228448d323302c1a4371751880002129a5a02648a000a7c312974e70581b20ba2d7353903fa9a04244a0fa338181ba688c4000bbc80ce7228074af29604307c808001880b20bce42444d08a00005e09577901188074af29604307c810006c62354b38e1328b43486ca3060846112746d68a896a6b2471bbb91202001b1ccb53cc5a5fce7672e2c4306c0dc15cc7975514058620001840a0169cf3aa1a461000ab030819825220b6c6100099530da2b470fab6cfd02f11d06d4dd1804221d4d0c2000d89b18c20043119a033068ccc8837d358a667111611c2001502e7427b96b2dd12808cf987f5352e80d822238f465331688c4d47f1010f28140f8fa57abec8391322840934879000d8e6604b092c3c1182753cc5a71ae440a4082002c0d81e5012943a34585d92f,
  0x7c223c4587c004ce9a634a6901bc1502e1b9539be33e6784048112a9c2d15ad3476b28ecec81a10a6483780008c0880e1d42955401282601e04ce6ca7204001b13630f8009890231ed39cd4cc46b48edac81a3b26484290100133013822038750013f6506094e884e1ec001b13639960223d33967539cd4cc46b4581aca3b67c7640d33c10a6486e0006c4d8d410080f20880e0144a41bc1402905a73cea85c0d4a10c317a0bad84328626a6c4a978c232e239b04c86be2844035d188329732e31ead9495a4841a3d8378002343850420924c32800363996d3815b1767351c0d3523183100008a110b6c610000df1ea6528339e0ac130390d5082192330de001b1ccb988ce66096008a1e40036205e094ebaef0bc6a6622e02e01bc003626c62b00155228c32837b130961e404312830ffc118271840a81b02e84108c81101668ccc36022028544360006c63103608d9cd11c8a3a39d48cdad0160d2d65889ec,
  0x4333166312f000c4d182330fc201a3a174764b800037083480720006c4d8c0119f2a2a0c4388a46615c350702e0581168451301fe9f16f35208dcd4810bad680d02f04a5b5ac99229e3b0428368a8ded2ad1c252391022f01544c5090aa0003b070b771d8000110142a2448003626c6008811122280bc12c0668e75c3d05e0ba4bc4388612d3a56e22d3e40842ab2a0465ed94b12a12d3cce84569cf149a1cb126bac970f41f097081000a52adc40934000d89198560aeb7141885042a1013a8c6240c8fa89f456adc3109845e4bc004c199c1148a0006c732c613429d2ce5a18212244509582b059210eaadb0b92f8b81120010ce17adb0f44ac003639964519c82c0650cd422db0b81ea8c34708a5808a0006c4d8e659d56721714217004ed1cfb408228001b136351808c13b97508170eab30058cbe584ec224001b10223a867c128c2204001b10280520b4171d5504170042849ca0846119f202001b1ccb,
  0x5e5cc003626c615c350520941158db4261ee95899cc634d0e5386f6bce44b9b5d90944898a016600b197a6806cc59df1381e2980ba8006c4d8c2900278661d523f412c2603fa3154ea39c083706cd79c89cc6baefa890f12704c68f9730000880e2ef2a20941301301e7365393f000d88ca0e476d2129f3450463d89f8aa28ce2cb523312c8b427446952ef25c8aa000d89b1ccb9982803f002674abd9f3816780767196a00022843a3328c0002e002154a100d93e2de18dcd02580c4bd1689627e0002ab470ae1ec9788710d2e6233bc27c001b13639c13b04c22d822e587d9fc25c698c288124eb750182525e001b18ef6bc80dae92e001330150aa154001b1008004651a29021c80aa421121540854205e0b84b84309625e5811d902000d8da38212a41ed1693527ad680b35933a0493f82582618a9f12f046a48978009aa6082293d00018c369cb26a0026602100504ca90620aa18cc101633a04a96081,
  0x952ad0434e02f6cf0ec33e67e49c668b5016001b1b3404accd6e9a71025ec000f81f6ff286261a3c2d45a8006c67f28912724e001b14d9a88cf99f8fe06e104131ea3d220c3f82f326db0740fb1f09747f000a9ced8bd8fe45a3f8003630c61aa548cd56864c4d3556a8e587d9773f8614d3927103448f98252f6001b1ccb0fcf0c50801674cf9a2b3c68f38d1d81f2f4001b13639972100133a9b2f0d9e3f467ccfc78837082099cf1ea3d228c3f82f33664db60e81f63e12e8f1000d8ea73b650807c788fe45e64c40b55966d516802505e5d4788001301fc7f057a2ae042e977a28ef8408365bb0e4178943d63f80012e1f65dc003634f6db0740fb4005d4004a9a6a33411b9a0ba094ec0fe000d89b18630d52a4669936aad51cb0f11f67f09718524f44812add146205310f1000d884c07f5af1195b31619a3fa4b340218455a0cef19a000a8a8302603c350572d85ce423d95572c9fa0982ea0ddc314f,
  0x4852d42b1539eca4040a16561e596c7c7180ac1d0000120e83786caa402c058006c732da2346672ce99db3d9b33683e33e68f494378006c4d8c25049004c4c3790120552dcea820542a8058f104448dfa231134258b9993248059fb05e94cd78ec35d01600043c8445a13a235353972a5de4b92e6001b1ccb003364c9b3a678d540b00f67cd513b926248a111681f09cad2549240015501b9e73d00bc930006c61294201f248615af1776bae59672d1102490000640cac5d5b02c73c9f81b1240005e9e1c84246001419510a604c0793f1e34604d09633a3c4003c37b23c4003620b84fcb98f12f4fd005a844760dc208260ac15cf51e93b072c1785d24e9d87f26824602c003639b21fcc9b551d0d51739fe2483f80036203607c7f00b06e104130b53d47a43549c10e0bceb1279c0a347c0fb0fe20c42bfc4b29749300b000ed8058b545a0d84c316702ef8bb80b0009a1c302f16a001b1ccb0c61a805b3a,
  0x6270cd9c87e68a2281602f3b4d1ccfc1365058193a3b64a06d91950154001b1282626020cf1940fcd144534733e45010079000d8e6588b11e1f1f0b39674d31a53480741e404282a965a01533e6782a891cdb5672101d0000d8061f2b5809c4d4e5ca97523702e0aa62aace4ac848dc07d8b94c92c508db4ee20c2a8000a18742aa8ab170820980fbd53ac44c78ba49c0d5c4899615400078b9c2043e48d20b22600093bef1f31f8810006c4d8dad2766b246976a0b1d63c4003630580bdd514964ec8d928dc000d8d89a8411607d8b82f058525d532364ec94550006c732c553396480a815b235041e4102834a4538138dc2c134c2a9d00c41b696bba0f20002984e08af0a19a843a0b821c0dc000d8e658dc672ceaa5cd65054b69f33e90209c11b3c15536c45488154001b136399623c364d655cce40c4812965f431c9505f464a605c5080780d9a68ae41c899b358c5145500074a5440806c000d8c1402e,
  0x134104135358c049c450f9154921238ae1783ad2a4e01461f800097138659d5a49154001b182e72a07c063170580bca832364ac9d943aa73e7984e09a000d8e65d2da7cce59d07e04e08e40b3e6781e5a2b4796ab15631450f2001b1ccb14136e953390d80340c3f630b398beb616c0d7daea422344608ca4b0f2001b1ccb0741e480b390542a804113a955386e3b1aa861d8aab304a0bc788fb134258c9b5501e059aa19c3067a0930950b80d94229e03e0e8005180b83ee4e2772fa03c7d8006c43ed1d81f0363f81b83622926c079a012a8854f05d1294507d800952761d1064228001b139e51a8842e863a285f44a00f5163f8000560aef7db61d80c83ec1b8411fd4147d8006c4e89420361f607c7f1ea046e58ba8fb000e94a880f226001b106c030f94c984e26a2603f9cb3b14d51085004e08defa8472c49c7d8f1000d8e65b3e002ce99e187908d1559b471128ecc581f1b8001b1363996390cf194,
  0x23c3e28206e0da103e25660b2190ae0006be3bd4b040050a88aa000d8e658280520b417024672c54553e214202019d4b776554ef00f1005c8a9c5e03ef00c88330006be3bbff39f208310aa000d8e658794e6ce59d0080500bc5538308e57d9f33c15cc91a7323a8e5c83445e6a6ea619b52896680b82e00f20000089a0fce9c0c01631e2b8003639960066b28267cce81533c1341f9d381802d384550003886d25489a0005293a80f74e1f8005565d11dc3c8006c60e837b1f692c71a431e074001b18490955498983a00cd258e54aa9ca09a431e05c0a9c40792261f98aab304b25417c8473c268e5a7709c03cbe83a00026a6d8aa08318282b8209c4d4ec0d00a0268000aa0a61394237901d0e4f5bf580e2a8003623b01402e8d05094556bbdf046e09d5b96154000068180029fdfb3f59285f432d1503e1398bbdf92d2624ca42046268003639962803f0a1246cf800b3a01a0619e1852fa138e5ca9,
  0x2e40943e89018ed4dc03528bb0bc0fb6a50c154628006c65d1aab5439c740328c70001e4008c504a0bc63900a8900d59c841201f448b3e33457c0fcd11aa1b82a8d69a93400d8112bc3140036311623ca20250025d1aa80f6a85440c01630663e0dc0306e0d8d542018e0018aa85aa80dc1b0c5201562a24cd67c3140008f7c4fb4160c50000b81828515c0013982804a0bc3c97d0d2510c19005c100e372b39081e4003636aa03ca535402ce28c1879000d8e65b13672ce84588f0f81e419b2469c0a815b23a8e5c9a98aa6a40205711670657423c5e6673399ab3e678631ad3598147781c33811c3419bc333b0c54d1c9009c14c0d941574428869b137431c62a40066000183152ab0b40b141574428871ba1a0001b1d568eeffc2a8623a05d1aa355154001b1ccb0662a99cb3a010e0c8b0ae08e5806833e8bccf24218e6b4d6610cfa3bc0d842b382ba6459981f66a5c19b8773b00cc001cb4eee9c078d0,
  0x18a11caf813648d381502b64751cb9068002a643eb5367cd499e18d002001b1ccb11eea4a208b0f8d4e2f0016741b8ba33e6a4d559e18c6a8d680b38a6b245a1095d3bc3419988e6700a19ab3786668c0d0c4190359bb8ef1da924008002384748c2111de3b5278e741c2d05f25b1ac0026600862a284454338d6eec148773a2340003621a00a01282f1aa40201d44920cf83ea991ac03c09bde7cae9cd207f71d4d4f689304e08d1094c06d2458b011026000009512e4a3c340d621e0dca901b354500d91bd210358003631ac42c429746aa0580c354354d9cb5b8a280e380fac358824d4f1171ac001b145e11e2344921f9667ec281b4106878270d6000d8e65ccc11623c3e144002ce99f17467803ca881802c63c6a8006c732e660014e6c559d55467ccf0684da9c4401d98291a0000479441425d0079728bc340190292a05440b0d000133000bb32a46440f8d0000d8c570c5648d381502b64751d42b14,
  0x640d0349443064000606805e86d59c6e9080d00036362b554404039086b1aeb5e0d0001b197d6aa03daa15138a058179837140d000363997115c4b139acce59d33e068cf26dc8468aacda38a10660c8e382706400006d5030a0d01289a2bc1380c17d068000e19c74d81941384e970a10e4b270180b2a01506460d000362a7cabaaa02704604c23d2a1120cde01c50652f0a200d9c46b040013000d8c4488a0f60a0179e3066001b1ccb99cc4d9cb3a67c22d9e18e9c606a349520240c8003639962b99c813065024804848062019a1ac66604c0008f288714be82f4370ce4fcdb0540400c151064001b1ccb71335989bb6672ce99f08b67804d91b25944c9c453289f604c0036276e544a900c01c60cc71a98c52100c52a936b04e495005804c003639960059cb3a552c42aa082112229a2b472bf5599f3d867803cc597231407da9b526a0d38a90320520d0a8d5302c540008006c732c19b396750a425808,
  0x11e22c0f83204a5740700d068104a22315821080f8004360ce6d841000d8941047420ba518c33068000e389a62a08dc795565aca6a0832000d8c180242aa2698ab2971ecad9681f000d8e658136720d0413b808f1cc1948418a6414c8681900941784118c0300701f354d9cd615e10c7b58b86e92603c0c1791921949e27c19604c003620848c4460d018c001b1c4b7145b1aa355084000348427174604388c3dae38680930180380fb1718c104e404e99e060d24920cb0769813b2746dc208006c72e95991c25a4da8732a046ca4e45346d61dc2710c22a8e51e23d18c318003a356a1043bc523ac34000363aab00c404846686b1998c8000d89b188f116ea43489a4420bc19c8471512cd532a018ca4bf0c5000714e3823134001b1363997549a4b1c0089bd89cce672ce9a431e68423c4583c0f8c81a1a2167c02e4233c065380064692e0d783b8506ba7601900005a0c017029048554adb7301e208000ae,
  0x180600008205d0dcae842000d8c7131505009417832054eba2f8620ce740beb546aa0c800363996e499c81344a259ab098748624e301001a1d433827290578aec410310fa3017e6d925c0611f49eab098832000d8e6584e0d6ce6671680b004c003b47cc2c835cd6020001b13639975499c80100cd26a5b48026b228b0270470200802a05607c140254360cc1a15d140034c4801000d89b19c550a55423b29438cac44b2d71807c0001003e32080010000d88500a103e03c1282f0820ccf42ca01a8704b15e0ac11c0c5192fb578080006c4268e180f0590cd6521c0aa03c0000f114b2e7d86a6509f593b73a80c8c078006c40104d21c0c60c8063732ae04007d2e01e001b13632a09f59185764a89d93baa73e270190006c7330168ae0600b98d95510470cad9c563418c2a3732de0400f8006c604d9202a056c8c0fa991220c81a31504a574073c433404c005558660d00002d0600a4ada9b0180c800362
]

private def stream5_1 : List Nat := [
  0x30001b1c34ab2fb82283284f4f8c0b5e046171aeb663a2b69438f51def804608e4be0c8003626c60e9e131552e860240230853991035e0bcd756d1fb1060e80036211a238f99995b41fc0a2d92a11d86f8e91e5444210006c70d1f742708a0ca9f35e046d75b73666ee2f477d0b2a655dbc03a000d8e65ce6672234471895b408221832000d8e3e14d9ce09c4788d120f727305e6bc7316d35d1191fc0c0006c732c1d3396740059db3d158d11a34da00cd258e34863cc841e195aa80c80c32469c0a815b23a8e109a885404a9329284f0a4700008006c7410119e72aa259949a06560319646138c1500036305a090183492aa56da4329018cae30b2c38c108000420301501282f498e4a92852030001b136399728cf49e56726241382301aed05943b42b3584a06b32e4802a0006c732c18024084ce59d39701acecc4842000d8e65d32a26ce4138230b2169265173cee5c4b98901a108de4f90300b0aba93,
  0x9da1e0472df8ec37c748f2a221a0003639961099c96190e174ec042000d8e6581402e01403803840ce59d149522cec3f892784ffc242d971d3356c07811c1096f85c0bcb50e1489084001b13639960c8a6c7c67205413bc05b00b82a3c2350c5443c875b21500008a9110cd6cbb63980b2ae870394150003630f823c45b4d698d29a447c9d8d680a8196b20c8ec82805e0cc42ae0a073903f88334a14c0014b29a08c190006c60601402505e0c9a434a698d343e87c5b00d81b8537851090c1220a8238419fb030001b11e4900b681508d1281d42e05e332b798b8170280809a8197e26a1f90540010d1f744584e114048180754f817ada046db04636617a30c56a4e0a6000280533b00e8003639971e99cce711e234483dc3f61742f0a4784860b0883090b695a827042538190006c4d8c0c348694d31a687d0f8b601b82e06c0e99802c65e0c98aa976c86a0240235b47ccf743012e178492d94401e04a2de,
  0xa8001b1ccb67c1159cb3a6785be9f18b0ba09cb695302414c000180a6150140250660be423c25b08605383706c4884b87010a0800b8a8540e380c88e9d6b6a4485e030001b136310621e402da1046a04685c0f0d696a3591500023e09704f4f8a7021138e396c9ed11a2384a55da46ad42e05e0ea8cd8bc580332b09e8a626a501174ee2744211f8a70008e92090814c001b10830fe21cd29a802a27000363996c3c3812267357442d2d104e384688e5b41703ac76782c5c798df19e3fc0cafd2ce4e09cbbd3fa4101b30e4cc298540a71b2c2d329281702c45797941499c690fc46c25c0008328cb682e0820007616c85e106b68380006c740cee07f0d0001b1363684151a1b4868ad29a634d0fa1ed6c3c252ec541b82e06c860118480dc4896c885aba1e01001402e108a9a916600b04932f540b79b201e0e2b6a430750a8001b18420d0d75af04200020c3f9f30dc0009102002805d8a9505221fc492d9,
  0x39815c3a946467344460198ec4f49a9746ab239aa0ad000d8e450550c4065171746c81fc493555b2d50e348c140001b136399666661b3911a241ee02e9cc861af4346bac55c702f1061fd168629384d4b14d5024054b19960e4b816d03712e0000a0172e85c831053000d89b1ccb0313a272b390662284487b68a67da382004214cb085d15254d91b2512e200503f046921c36c840480b8e7818000d8c500ad9087689ab28458c9c4b1cc460170500006c40901702d2af3080b1a912c2b42a0e023446e8e8e841a478e7c130c42b400328108c9d679cc14e3808d11b5d9474740ad0014ddb68e82584968e8a7000d8e6e897024cba430a73b40901702d2ae76594896656b31969cf0f08d44e8ac1c04688d91ea3a834740970014d8948e64902b0000e404c75c548006c6d1ca9b23024c94b68a79f60901715712e25c000846508659387539829c000541c04688dd1d1d08352b8a91cc9344b8006c6b85710e3,
  0x1f43e2d8170001b1ccb69ad1d9cb4c694d20589610ba75c13039840efd6c0b10000800ba522982b40c88b9d62c400363996f341987b6720e41c3473af0602eb4d698d29a403265205d95ccf79e118578006c4d8ccc82002e2805687c11625da69a878ed300c838694531a4097000d8d6c0910fad35a634a6900c81402529c75c1385e5b42b4004320f822c5083907075c4b89700155a3b8480a6280003626c61742f34d698d29a40322980a10d81929d379a935312e8869284512e001b108b09025c2097c2f340c1001e0ae69a2b911580afca389700042886abf12e001b13639960619cb3a6890de1233b328d2a4eb4805d1f26d88d9cce3999899148cd5dab366ec7003505743a060003626c732df63ff6720620c42e8ee1202989733c6503db4568e060001af12ed15a387d0f68616c41262a094178ad04e0dd6094e28c8cc10b8e3da230430931410d60ecac14c5015f4ee21025c00363244214501cb,
  0x4465398904808a5f4313589393500c81b298659d235715e001b1b240560a98a3239062e04885f7ee16da63456942bda43c412e0c0168322b60542d80085eb827589700016e738170b6002174d0aac2a82405f000d89b1bf7698d29a4032050094eb85e0ba1651194e6241202297d0c45f00dcd27ba15a73154070fad6f22b4542842d80004e08cab1546320782c8006c732c0c02a672ce99234e056c8ea3897852d45a243768d0919d98a694cf5a40b10fa1f2619fa04005c4708d4a4530a5819051378a735c04ed6dac8594e29d435d2a2ec1680c0000be16e7b05e4473d4359810b216a7c859000d89b1ccb12ece59d34468d0de1233b67ad44ca34a162d203e87c1707ea61c7811c05d0b22a0640e814097000d1d9f525162001b1363996ffd9c89733c6501988a866225a287b33e09014b47040085c641898255c22b292c2cac2eb2d3ae73c1c87879c25c003639962e241b3912ed1457b4778506058897,
  0x5b539c2f05c4683404a3b60751f5aeb5e1a4001b1ccb7dd3519cc420321d4b48d0000d8e65832672094178cf118239c7083a5063822819a7c530118cf00032c64ce709005d5997d7dc0e826adaa7c09c678006c6d3462b4c690d28628006c732c46890790ce67305d6bcd75c73a0148264240463485840b8cb000d8e73817064094178c51222304738e9fe20d984e065e314003639963259c84818aace01d280741169f027632b697008b31c314003639974a99c8455430d0630195c05a5540751920026a4eb0b822d110c60001224a97d6b04d4628195c0530cb3a46ae3140036204b26cc19cb0ad12c3152da7d00c13823632b68a608b142078d33e843515c8c11a1be46483a6a4d6504628006c4d8e65b149062e19c8911862bcccc2e8311dc0b8487d45d1428ae022189ac49c04a5526a3a4046d5cae1960362bc0036369a2bda63486942bc0007a767210148c3000d88cc8170640a01282f3ae1782e859,
  0x2214a159c3406c001b1ccb4e6b059c82505f3517035a02a065ac9742d25303aba4046f515a9967dcd5dac0bd000d8e658bd67231461aa21961ec3e3b209033c1b037076d90470194685a43883b000d8e6584800e0118a2da6721782e1666b40540cb593485a43f8755b34f8b6c760460edaf0e91bed75b703b00033c6b015106238191fb04a33c0036399633d9c8150320c8b482f298b8011d3e0eab686910c21aae0dd9061ac0015e53021234800363996d9e6a4eb5b2ce6ae86a02eaac1948b862430869bd19e001b1363186d358db42698c69a1b4a68ad21a38cf29a0c86581702a232679a90baf20658006c60bd0d89785ef304e0853c633c0036399609c11b9f9f8ce44286805e524a5b2302ac94b33270b87306580078411445488a7d204628006c732c658c567339c3e87c02e33c1b0371a4230474e6468d782f35d3987ec41d2831c1142335aa554f8beb5985008dcb36e24e2f45e8006c7330659ee,
  0x676cf61bb4a328d19a40b10fa1f01506005d2842947887a1dc2c2a1a5413857b5502ad50c74f41190c039801000d8e65aa42d93699cb565c001dd218e9e82321807315e001b1ccb9994a2a2b390b413d9f52a0f8134beb5502ad50c74f41190c039852000d8c2904f38013c0005a0c21382b97d3060542d0006c6704df0550c2001b185a09e7002d0006c730d8a1fa02f1e04708d0640a0df0580ee1d911860000d8d9234e0560aa61b143f4c8ea38178f023846b5106549c1406074e5ca7b84f054001b10600c2165152236241cc2c4f90c0001b1363996ffe1483667267a728890f60cda288a06ed1c2dc181c80b8f1c849f60b1940af54420201b34666ab42f1cc64e196a0169646064a8036000d8e65b3e08cce59d33c82737593819a80541918af000c524202405a554ad8150b6001b188a1121ec1582a3c6090169552b60541b8006c732c2d8af6720b81dc1885d1dc24036762d15a38360002f41b836,
  0x6a0c6800ce000d8848007332280658006c4d8d9202b64617c038186aa05daa19911af227305d6bcd74f8099a1209c1b0e05e6839ba8ee26610d440c500143a87d0d17e0d8003626c60601b03106b0850c4340c0cd012826666a5d8a9f89cc0f8243c9118234371574007fd114308f2664108bc17e1716e47b6302526906d17abf982aff14a060000ce1b0351322371fa2f4004190a288a158480c00002f05c3a6144003639960c99c8250860a90c4038840b8040484450c02f05c3a6b55ee33007acbce81648f60d80000885602000363832d91acb5a05c0026605e0ea1442e3143a6b556e23300c0200183d76a2184a19c3a1291553dc8f6020003c78640a80036278411822bff8694f95282707c02ce78322ae13818835042dc610856850a2a87d0e1f4060000250870ca1450fa1ae6c5f80b000d89b187d120d34ccb4c04005da53480645382182722001c003626c732c05801672ce8028070300da12344,
  0x3e0264558006c732c6e36f06cce6a08e01beca52820c41cbd8a60ab0863ba1e4e62662393ccf74a613890aa11560021b252042360003621650f1529760acde85e8006c4d8e14bff0300901802905a3586c0bd1b3099b8040690c48acb4a08a065a63ee198d340c0006c63646e334667398470803deb6c4a0485b90c06c8001b8314003626c6c90158c51b237191b340becce7308e11a200ccbc28241b80b84879288a184793fe8002e2dc8f62f05f894453348368bd5fcc157f8a517a0001b0e041cdd46e0006c633d0c33478411822b333ab4aa7305613cb706c8006c5084478353320c80b8d8000d88483d33320d40b8321ac001b10cb18a3380c4260810d18921808a060003626c63599a3339cc234cc81414005c0c018000d89b1ccb19ece61a44205cf086a41814017c241998562343ace62c60486b0006c418018c7c332f202e85e99f0ac240d400086022c27a7c09c1183619e001b107c11e22cccc7c,
  0x5c036400363997398ac280672fac0cbf850c8a832865000558aa27a0240643105f192121ee8d9000d8e65838628ce59d3ff86f0919db4a6901dc1e83f86cff5700762b13dd99b3666a1dc00363996dbd9cd41652530aa019666078c7335118cd98ccf70ee1dc004201ac10c1c0006c732c0c3390df01614bff0700901802905a73ceab150d5020558dc056dc0200357a8f9c0c0006c4d8d9a35d6675267336011ad84cc9860402ac003639960e19caa6aab1098ac26784094218ab04e2f8173ca3351541094e2b80c40f0602c60e0003626c61f4481990280802f94e69ad21a634a17c001b1ccb008441e502e4306699cb3a8aacec108ab0460f4ae06003d344558006c4d8e658363a0ce47006241cbb10616517e2d05f0144b6664490ab000d88478ce3320ac1002a0700d42183929c37013838000d8e65818696ce59d43768cd299db3d162d203e87c1b1100558300523700c0006c42ac1394e040664469f9,
  0x6661e04608e34c1e0003630ee1ee093c953a7fd000fa0f0001b1363996d1e7f339830cb9a6b4c694d222d14b65205d95ccf65a174e816d7b819cf11a91170a91a45c1001dc000c32200e43b0006c70ce75b6410f0bc4308b0fab703982504d4894e92b046f25e32001ea1cc003620e609e911f9a4810c46820a461cc0007307e10c6e0730001cc0202307a56a920200e60001b0e041c830998ee7b92183ac2b632b7c3c0215021cc003639973959c8180cc0be13370690d29a5b4c7ff09542818000d8e658586721bdc1d527ff4f98a28504ef4c218660000441203005a56caa8150b0001b13639961dd9cb3a04c09d89011676d2da333d6942c5a407d0f85358a0650861d0330580e73e0e0876022001b1c19118cc27032f0ca001b1a22454161a8861648d3991d470b0001b136308b0a5ffb140fa2444819902e365a4035062d2a10865698045a685f022000a68d90860f61086502217c648487ca189f4bdd,
  0xd88730271ce21c432a0a1208046a981cc001b11f43ee234738001cc21c432a062e0841031953e1c9e40e6000b48fac2111b420118361c0839062ee17e2d05d9304b4b70428e60013ac43886540c5c108202b4a7813bc86321c8718006c70be75b5a6b277e7f88d1be001b13639961e039b3933d0cc1987b1142241202905a67dc61dc02c2b8adc050322b80036368e084100c52aecd194816666cad969d039e1c42316daba19de70391b2248424ec12c8d10c08002c001b19d94522586c8006c732c39b396282103e891186d1d92418646d35a634a6911686ccce0320de7595b85e0b4398000500ccd18971b2001b102c088102133122b21ec2281968f3383c0006c732c3c33980a1cc120300523158ab346ba1ed99d4968f1a4b74476c2d80398006c4d8e65c330e6ab99cbc262ad68b0025086d65a3c210fa0ba15bca0ea1456e05f15421468b005fe40c398006c4d8c0c8730480c01482d18a5659a076,
  0x13220d9f22d3e066811821a7c53835b482c0f29a545569858da686b000d8a7308e11a6668102204e570398008e55500c0006c4d8c0c34468afb1ff8ae02c0b02204084cfec15b70a7c5643d8896900d422b476943326734d02a16da619d7b208410298124768120292ae058003626c732c39b3933cf66198330f6228448240520b5c63473173f60c54402ccfaa70370b6058003631d00b4120300521c5e1315a44332a90730fac50fc3c91182190029d62e3d5e3073000d8c39b4d698d29a414c02ad90ad8c56681d9998770e6001b13639970cc3d8896720a5a3b8c62f061a6b4c694d20a6329656cb4e7d520e20540b9ce7b86a43b4e41168d040071000d89b1ccb866ce5e10e862aa5c2455204e08caf8e90fa1f0f8b144301fc759a83f0cbd980e8000230432a053a084758006c4d8da6c2f6986a1a50156900c8748006c6094218df0541f4173141cccc018b2f29f3ac1008653cc5de40710e4f2de50e8,
  0x5aa4cd6e08510d14e750ea1d4000d6ab111c2357e3162641b4e70ed0002ec758009982ec110140041fe001ad3422516e13339c5b8270552ca3a0004cc79400d0c4da23011528394177059270bb000d89b1ccb85e009a3b3a830d3424b4c2c0d2822b3e6908c69f33c89609c1197006d081f22e06293787034f028bb1a71a9132768478000301ac0107d0f8c50c408011e12425c18a7c09c118368363808e119a308390608c17e94c4000011e009e52a60460f69f41908a66a2a8db2c71582888f000d884783604e2b8cc88d3f27c04c88f0000701115c15c001b136399638070802008a999d20e5d88317cb3b0fe2fc5a55223220ccc88d790248fc9334b609d4441911881c2e831466b04478006c40501001c3426ad500941060021a55203ab6e071980420684708d2bc570218270460d8700e141cbb1060fa0fe2d12dc00128b7099c8539c1d436adf100001b13630e60080e81c33223c468909b47818a544,
  0x463703180007e0b02002ba7c2002584504818c005540fab6c14800998090148023ab338e78560c504cb2cd102807673ce611a0900036207ec52a507d1222429f19904e08c0e0229fc73e7332e65b505949542acd76a4b606c2e64c214490a6680d03f000d89b186304ccd199ce611a238cc88f07e0e4e782d3aa1a8348ab0fb5516d83f000d8de99e25b75504780006a0e63d03900018c4002704631431800a7c2b825ce75d2242b02db1000001202918a18c0004305e0c012880866d144787d0f8c50750630974f81f0278360d8a338b1c020d8ba9e41c830469335aa0f80006307b06473063000d88318ae530234fc9f013218c0002706c38070a0e5d88305a0bb17e3a03f8eb4c28cc981d05b8a20350850c68a43180010c2314f25b1243ac0001c1d03a00036303a3ac1f0271d40da0d84b1c0e2d0720c5b84ccbf9d365ecc075000a422b846d231d6000138361c0385072ec4183ac740bf0fe3b410c1f,
  0x132260cfab20420f800506a1221c158000561e81f02307b4f85715aa4611425cce0374980181d9a21582a9464494244981b000d89b1ccb99800cae295672084408938d28902a8625b88b44307f13131de51a25ea3686892861200c000510360743185d5aa74c2b0575b8a284f82163206c003629b0a242b02128c67c318002b5484ae01b512c642e89f10274d0c8560360001b0e11c09710720c1680f85f8452374705991aa4cc401883f4b6bf04903e000204faad51364cd6e03f0014ac8d25510a2496e13307ca780e96d0ad460e9cb00620f80001c0445b67485628c0f80036268e00a17c1809333822d3e46208df20361c23822a20e0560001f0020520918a54aa7c1001382307ef4da287606ad1c1b41823438504824000d8c31802668d7413333a92091a28c268f0602496eab8d8410b609da090003626c73981f88d11c0b02002b33278a9f0390961141202400018c0134568f0602496008b4f820027,
  0x6c732c2202804a06021b396740599db4663ec866d03c03693027a1302c001b1ccb1c406d9cb3a048cecc48a2130b2d128130360000e0ae04e08db7954a82ca4120006c6ed40db3301ccd59b3763812800d8006c6a00ac32f662cc8df8646e4eb80d8006c552ea952a884c48138232200da8b0e1232376a72584ac8288c0b64969543f8953d739c4a01c32e058003639960599c8090df015ff8249cad140d8c20613a5a382283000824b3499cccc2296e2de17401000aa81e96d830000d8e6580268ecea0c04999c1159f53e2decf013823080175c383618a73dcc8e1234c503681d41e834422299ba30050d1c004001b1ccb0860c012844aa60099d01b6295283d0849094ad9254e646cfa6e33c036001b101b04e2ba90312a460c42284b2b40ae6709368e1e82a8750a349a6880303a06c003626c60f8012dc0ce1591596545051840b4f33e8626eb4e12cf15758f41f09702a8006c53304689f00c8ac3122f,
  0xdf62816d11c4ce059b4088001b1ccb04d1e19cb3a63f0dda3321676cf458cdaaa80f01255a04e10011b6f72f50673b2901a550120006c4d8e65844050ce425a264481243a0640486244c09344a7c00984d07a6d109c0f048001d73af760acdda38a58209cb844101c1900024c09e84c258006c4891130959ce034123ae882ed01384900011c2652a04c001b1363628059a20881081e9a2d52a96d1d8902708008c1328539e1259a35d0ecccea496d6c2d82768222defd436a2702c001b102804a0cc21aae85e0d9e9a311c23768b454414098003626c732c0b339096cd1ae82686eccea4d52a9665d42d2aa7cd802002339e18c2ab61aa879d64d4e0bc1396e8a3102ac26d0221306240b0006c6120c2c1b30075597b300c6001c40910fad85ccb8a288600cd00c0aa001b1ccb092ce59d3466775166d0b1ab41f013840046e5db7989a8203594954096001b1552a94a158902708008c1b0e11ba82424800,
  0xaac17e170a009086273c0311af701742b9cc1c8094d100a001b13639960219cb3007a0c5978050901190a2a58060b9114301a912ce83240c4c8cb2005000d88304190a30d11121885011589027046dfd8cb9b1742e410b654a64856e1d013c13a7328a8580200036300a1150c40305c0206a3236480140036288486e9531243009c11c2800ae6e732d501a1402e94f04208144805000d8c798ee4c6945018b001a001b19e0148105ed0060002744f04102eb70a6056032604028006c4d8e65802672019a4805638d218f016048d10250470990163231204e08c0680e134cd1aeb33a925b412ac91141ec0fbd66c3339b04bc9da088010006c61d80652d8d47fd000bc17e3041288e5bb1489b82d41a7e07b88653809400362358978458250002244507b628a71c63617ff135b000c35869c4580c0000d88ea0e6ea038003620660a012843a5a8981b3d31c23748ea0a5d88305a0bf0880347700e1d68411880d,
  0xa3055828cc464707fc085700db29e9d52281d90a2967307248cb704a014000d880a19911af727305e0ba0754494f04205000014040070a7ce681c0684688e88912c2f17f028001b10097d80a95702e794a98cd42b8aa0857014f4a4078e84e60c4235e91990280540011017c09c048006c4d8c04bec00a0541604084cdc1891596901140cb4a7dc331a634d00a001b181508a049f707d0f8c54175220908881382399b0c02885c53a350e803105ab81920629a4c8c0a8006c4d8e658126720c8a681602e09c241991ad334b0bc80ba048003626c6d2018b4a698d342f8a01986640908d9cc048003626c60c8a6b2902e08d9599939ecb446b2e3b60580036254ac4a2147709009c1180d1ac73c1915706a0c410c196e214435056560b705209e5beb542e815000d880b8153026642e057148a1d5802101a0001402f08632c15005
]

private def stream5 : List Nat :=
  List.flatten [stream5_0, stream5_1]

private def exports5 : List (Nat × (Nat × Nat)) := [
  (738, 0x4100000041000000400000, 0x0),
  (1335, 0x100100001001000010000000, 0x0),
  (740, 0x200100002001000020000000, 0x0),
  (1336, 0x800100008001000080000000, 0x0),
  (1337, 0x14000000040000001400000, 0x0),
  (752, 0x18000000080000001800000, 0x0),
  (755, 0x110000001000000011000000, 0x0),
  (1338, 0x410000004000000041000000, 0x0),
  (768, 0x1800080018000000000, 0x0),
  (1339, 0x9000800090000000000, 0x0),
  (770, 0x11001000110000000000, 0x0),
  (771, 0x41004000410000000000, 0x0),
  (775, 0x10401040004000000000000, 0x0),
  (777, 0x90009000800000000000000, 0x0),
  (779, 0x410041004000000000000000, 0x0),
  (1340, 0x2000200020000, 0x0),
  (1341, 0x10001000100, 0x0),
  (1342, 0x8000000000000000000000000080000, 0x4000000000000000000000000000000),
  (1344, 0x2000000000000000000000000000200000, 0x1000000000000000000000000000000000),
  (1345, 0x40000000000000000000000000000400000, 0x20000000000000000000000000000000000),
  (1346, 0x800000000000000000000000000000800000, 0x400000000000000000000000000000000000),
  (1347, 0x400000000000000000000000000000000000000, 0x2000100000000),
  (1348, 0x400000000000000000000000002000100000000, 0x0),
  (1349, 0x80000000000000000000000000000000000000008, 0x40000000000000000000000000000000000000000),
  (1350, 0x1000000000000000000000000000000000000000010, 0x800000000000000000000000000000000000000000),
  (1351, 0x400000000000000000000000000000000000000000040, 0x200000000000000000000000000000000000000000000),
  (1352, 0x8000000000000000000000000000000000000000000080, 0x4000000000000000000000000000000000000000000000),
  (871, 0x8490c00000000000000002ee0, 0x5000000),
  (872, 0x440000000000000000000000c40, 0x80000000000000000000000000),
  (1353, 0x40000000600, 0x10100000000),
  (1354, 0x600, 0x10100000000),
  (940, 0xe0000, 0x1),
  (1356, 0xe0000, 0x1),
  (1357, 0x200000600, 0x900000000),
  (1358, 0xe0000, 0x0),
  (932, 0x80042004e20, 0x900000000),
  (975, 0x808000000000000000a00000828, 0x22000000000000),
  (986, 0xc0289400d00, 0x10000004200),
  (994, 0x4008400a0000010c, 0x800004000000000),
  (1359, 0x60000000680, 0x800000000000),
  (1360, 0x40000002400, 0x808000000000),
  (1016, 0x8004d8800006688, 0x8e800004080000),
  (1017, 0x800000000ca004d2880004688, 0x8e120004080100),
  (1025, 0x8000040800018, 0x1c00000000000000),
  (1027, 0x800006080000c, 0x800000000000000),
  (1361, 0x204, 0x80100000000),
  (1362, 0x800000080000c, 0x800000008040000),
  (1363, 0x204, 0x801000000000000),
  (1364, 0x204000040000204, 0x800000000000001),
  (1365, 0xc0000010c, 0x100000000),
  (1049, 0x800000000000048380000002c, 0x32000000000000),
  (1053, 0x600050000000788, 0x8000107080000),
  (1057, 0xc000d400304, 0x400004000000000000000000000a000500000001),
  (1367, 0x200000040000204, 0x4000000000000000000000000800000500000001),
  (1368, 0x4000000000c, 0x100000000000000000000000000808080100000000),
  (1369, 0x9080000, 0x201000000000000),
  (1096, 0x400000000000000000000038c, 0x8a000003000000),
  (1099, 0x86008010c, 0x4100000000),
  (1104, 0x200c200c20000000200, 0x4000),
  (1112, 0x6000000000000000000001204, 0x12000000),
  (1114, 0x400001020000895c, 0x6c002009141600),
  (1127, 0x1800090000008000, 0x8442001000800),
  (1371, 0x20400008284, 0x0),
  (1131, 0x10c00000284, 0x400000000000ce000003000000),
  (1134, 0x8040f0820088614, 0x8000208042000),
  (1136, 0x804090820088614, 0x102042001),
  (1372, 0x200001004, 0x480000000000),
  (1164, 0x4000000000000000c2000000c0, 0x82000000000000),
  (1373, 0x840180000, 0x102000000000),
  (1374, 0x440, 0xc00000000000),
  (782, 0x20000, 0x40001),
  (3, 0x20000, 0x1),
  (1010, 0x842820080404, 0x424000000101),
  (1024, 0x40000000000000c6000001424, 0xe200009c000008),
  (323, 0x10000000000, 0x208022000000000),
  (431, 0x200000086000600, 0xc000000000008),
  (619, 0x882008000000, 0x1020000),
  (182, 0x400800000c600000, 0x100000000040100000909),
  (221, 0x100006009194a8e784680, 0x804402000001000),
  (297, 0x4000000001004, 0x208000300000000),
  (439, 0x40200000400, 0x20000008108),
  (467, 0x42800200, 0x1800),
  (527, 0xc60089204, 0x44000000000),
  (579, 0x8000900e2088200, 0x8002000000000),
  (9, 0x40860080604, 0x1100008109),
  (631, 0x40d00c8000604, 0x8022000000109),
  (710, 0x804090400000604, 0x8022000000008),
  (744, 0x4020400001204, 0x8000100000000),
  (796, 0x4090440000604, 0x8022000000009),
  (873, 0x4010406000600, 0x8022000000000),
  (883, 0x4000002000204, 0x800000008020801),
  (895, 0x1040010000000000, 0x22000000000),
  (900, 0x18040e2000001604, 0x4000000000000008),
  (577, 0x1000000008200c2b80200, 0xb000004008),
  (901, 0x808092008080000, 0x200000800020000),
  (962, 0x4000000001204, 0xa00000300000000),
  (59, 0x0, 0x10000000000000000208000000000000),
  (225, 0xc090800000204, 0x8000000000000000000000000000000000000000),
  (435, 0x600800080000, 0x8040000),
  (177, 0x180200000, 0x10200000000),
  (538, 0x0, 0x802000008020000),
  (561, 0x2000680, 0x80080000),
  (655, 0x400840180000, 0x408040000),
  (704, 0x800080000, 0x4408040000),
  (735, 0x60080008, 0x8040),
  (593, 0x84108, 0x220000),
  (745, 0x40d0008000204, 0x808022000040001),
  (750, 0x42800200, 0x1800),
  (210, 0x4c004da040000000, 0x40049a0),
  (567, 0x200000080000200, 0x40c000300000001),
  (228, 0x80008086008120c, 0x8000000000000000000000000208000100000001),
  (368, 0x2820380008, 0x400000100),
  (239, 0x60200000, 0x20000000000220100004020),
  (266, 0xa00090862080208, 0xc022300020100),
  (203, 0xa0c40200c, 0x100000000),
  (260, 0x1041000042000200, 0x2080000000a1801),
  (277, 0x1001000000000400, 0x8000000880001),
  (375, 0xa0c00240c, 0x100000001),
  (430, 0x80000110c, 0x4000000000000000000000000208000100000000),
  (440, 0x818000000000000082800004018, 0x2000000000000000000000000),
  (289, 0x2100000c2100000, 0x2000000000000),
  (214, 0x8c0009284280000c, 0x2058000100000000),
  (322, 0x4000000000000100c0000100c, 0x1008000000000000),
  (255, 0x202000040100604, 0x0),
  (271, 0x90000000, 0x408000000000000),
  (193, 0xc000c000000, 0x4004000000000000),
  (195, 0x2000000000000000000000000002042200000000010, 0x100148001),
  (201, 0x8380000, 0x100000000003900000801),
  (245, 0xe0042200600, 0x201021800),
  (298, 0xc006c000000, 0x44000000000000),
  (307, 0x1000900200009000, 0x80000000000000),
  (273, 0x42100200, 0x1c00),
  (235, 0x40e00000, 0x80000000000000000000881),
  (227, 0x8000000000108, 0x84000000),
  (308, 0x20042100000, 0x102000000000),
  (316, 0x104000001140, 0x100000000),
  (301, 0x400100000000000040000000, 0x800000000000000000008081),
  (302, 0xc488e00c0301740, 0x20000590002c801),
  (317, 0x4088f00c0301740, 0x8000000000000000000000000204005d0502c801),
  (325, 0x4000c4000000000, 0x4004000000000000),
  (361, 0x2400050000001700, 0xa00000b00000800),
  (318, 0x880042100600, 0xb00021900),
  (204, 0x1000008007f0040003604, 0x800000000000000000000000222000004064901),
  (374, 0x100000000000040000000, 0x80000000000000000000c081),
  (294, 0x400100000000000040900000, 0x9000000000),
  (378, 0xc40880080000440, 0x2000000820001),
  (180, 0xc080d2040080440, 0x204000804060000),
  (110, 0x10000020c, 0x4000000000000000000000000000000000000000),
  (107, 0x80042104e00, 0x900001000),
  (257, 0x100001046040040b00c40, 0xb700005000),
  (274, 0x80042104e00, 0x900000100),
  (253, 0xc0d0460182c08, 0x400001800000100),
  (125, 0x840184808, 0x200000100),
  (169, 0x8082400090c, 0x1100000001),
  (120, 0xd0800180e0c, 0x8020000060101),
  (198, 0xc2824800808, 0x1000000001),
  (212, 0x90842100a08, 0x208020300000100),
  (50, 0x0, 0x804000008060000),
  (153, 0x92808080000, 0x20000),
  (199, 0x200000040100604, 0x802000000000001),
  (64, 0x1000000000001004, 0x800000008060000),
  (51, 0x200000060000204, 0x800000000000001),
  (14, 0x30090908c8380800, 0x800000100060009),
  (30, 0x909082c280c00, 0x800000100000001),
  (15, 0x1a0300600, 0x10000000000),
  (18, 0x604, 0x412000000000),
  (57, 0x20042800000, 0x800200000000),
  (49, 0x8080928, 0x20000),
  (109, 0x800000088200000, 0x4002000000000000),
  (65, 0xa000206da700904, 0x1a080800001601),
  (103, 0x2001000060200000, 0x2000000000000),
  (111, 0x2004200c2800000, 0x2000800000000),
  (129, 0x6000e0082000000, 0x4006000800000000),
  (155, 0x800000000008900, 0x4006000000000200),
  (165, 0x4400000000000000c4200000000, 0x8020000),
  (167, 0xe00060092800908, 0x400e400900080001),
  (83, 0x100000031000000300000, 0x30),
  (168, 0x8068002000108, 0x80020000),
  (171, 0x100003011000000100000, 0x101000002010),
  (166, 0x100004029000080300000, 0x812800004030),
  (82, 0x80800000808, 0x10000001600),
  (159, 0x80000090c, 0x100001600),
  (172, 0x200060006004928, 0x8000900020001),
  (183, 0x60006000000, 0x9000000000000),
  (176, 0x7000000000004, 0x8400000000000000000000000000000000000000),
  (88, 0x8000800024800420, 0x1020000),
  (94, 0x82400091c, 0x100000001),
  (150, 0x801000060080908, 0x4000000008000),
  (194, 0x100000, 0x40c000000020000),
  (197, 0x8804060600000d40, 0x8000800000000),
  (200, 0x8004060460080d0c, 0x8000900000201),
  (207, 0x4064200000d04, 0x9800100000200),
  (209, 0x4000000000000800600008004, 0x80020000),
  (58, 0x60042100d0c, 0x8000904060201),
  (54, 0x8000c00, 0x804000000160200),
  (90, 0x4000c100c00, 0x4000000060200),
  (96, 0x400160100000, 0x400000000),
  (89, 0x40160900c00, 0x600000200),
  (78, 0x140800000, 0x80200000000),
  (81, 0x406040160900d04, 0x8000000000200),
  (174, 0x60680256008042c, 0x8010000000001),
  (0, 0x2000004, 0x4000000000000000000000000000000000060001),
  (6, 0x400004000090c, 0x408000902020601),
  (10, 0x20000000060000e0200000, 0x80800070a020201),
  (41, 0x30000900, 0x208000000000001),
  (45, 0xc00000004800908, 0x8008000000000001),
  (80, 0x40004c00000, 0x800800000000),
  (53, 0x21000000000000a0a00000, 0x0),
  (202, 0x400004000090c, 0x408000102020601),
  (205, 0x400000010090c, 0x208000002040400),
  (206, 0x2000000602060020800100, 0x100020601),
  (213, 0x400008800090c, 0x408000002020200),
  (188, 0x40801f0e0090c, 0x200000000),
  (215, 0x400010088010c, 0x8000002220401),
  (170, 0x5420000000304, 0x8000100800401),
  (55, 0x400008000090c, 0x408000002020200),
  (100, 0x402000004800400, 0x8008000000000001),
  (16, 0x4000064000d0c, 0x4000000000000000000000000008000002020201),
  (87, 0x4000024000d0c, 0x4000000000000000000000000008000002060201),
  (101, 0x4000024000d0c, 0x4000000000000000000000000008000002060001),
  (117, 0x80000000, 0x40c000000820000),
  (118, 0x84010600ac2009cc, 0x800000000000000000000000000c000103040201),
  (119, 0x20000000904, 0x8000000000000000000000000004000122042000),
  (216, 0x4011421000500000, 0x20000000000000),
  (222, 0x801000070800900, 0xc000000000001),
  (226, 0x8c00060070402940, 0xc000000020400),
  (230, 0x40000011c00000, 0x8000000000000),
  (232, 0x801000068000908, 0xc000900020201),
  (112, 0x6002c20210c, 0x800000000000000000000000080c000100020001),
  (23, 0x4000020000204, 0x80000000a040001),
  (114, 0x5000050800184, 0x8000000020800),
  (106, 0x8050c005480030c, 0x800010a020801),
  (130, 0x4200000060002300, 0x1c00),
  (173, 0x41800100, 0x1800),
  (127, 0x40c004d800304, 0x4000000000000000000000000008000100000801),
  (56, 0x40000008, 0x12801400),
  (142, 0x90000c009c000204, 0x8000000000000),
  (40, 0xc000c000204, 0x9000000000000),
  (62, 0x400040024c00000, 0x208000008002000000000000),
  (2, 0xc080e0865c00380, 0x100601000a000440),
  (42, 0x80000041c00000, 0x4000000000000),
  (61, 0x8108a0000000300, 0x3080010000000400),
  (47, 0xc000c000204, 0x5000000000000),
  (26, 0x80c0c0974880704, 0x8000000000000000000000000600000000020009),
  (84, 0x4050020280684, 0x10000000000000008000000000000000408002100000008),
  (98, 0x4802c200680, 0x500000001),
  (37, 0x4000000000104, 0x40100000000),
  (74, 0xe000940880000, 0x80008040000),
  (35, 0x4000004080704, 0x4000000008000000000000000000040002060009),
  (13, 0x20000000000000aca00000, 0x40100000000),
  (11, 0x40001042c200784, 0x800000000000000000000000000000080c00a100000001),
  (1, 0x2000000000000004000104, 0x4000000000000000000000000000000002060001),
  (5, 0x100000081000050800004, 0x800000008060080),
  (7, 0x604060074c00904, 0x200000000800090a020601),
  (12, 0x4090088000904, 0x800000c00000620),
  (21, 0x50c000c88090c, 0x8000100020201),
  (17, 0x506022c80090c, 0x8000102020601),
  (4, 0x404000480010c, 0x2000000008000102060601),
  (8, 0x400007400090c, 0x408000100020401),
  (20, 0x8040c0074880b0c, 0x800010a020401),
  (19, 0x2000e040f00f4a8030c, 0xa00040b040c00)
]

private def stream6_0 : List Nat := [
  0x692001d9970c30091b79fa6e2dcdbabe540a288a1800766b0e8ab9a048e64fd39772a5b9b7b716e6dd5f2a051442b4003b206211823e4cccc0cb06cafc9d51840ca93680885504909f4f2178f4cd13c2789b1c6c07a9f8aa000ec9d98025d16bc1403f7e22a826caa32e7f8569b143a0780e9b312cf61ce39b28660c2c8744a02a8000570a6c58fdd30286001d9091baad5ea9815a574f82cbdf64c7ee3e09827e50c88b4915a2b12e8ad00015429d2b3f63d2599361f8d32958007654eaea8026af0bc7a28467c2a88a636514cea541114b41659318313007aa90aa000ec9d9d398c70ab32af284d8d65ee3670aba617d469e1834c9e6830754809e0d000ece9ce6670b93840880a8d99c2484fa790bf3455263a0780e97204543d2a85a9c8b2430e66000244494f0aa6c980a82113110b340007654e9743577e20a01fe6709b2a92ad0f0457b4b901eaa4244d9d199be165efb263f71f04c13f28645da4e67,
  0x81f66c31c5c750001d9b1daa4e09bfb8173c001d989114583f0951aada87c10815030e6cb8972b6a0a00d39da9426dd435d74ee964107c0f51471e46b692001d9483cc96fc556536937ecfd39e64a2544a5530460540edc23631eae28aa000eca6439e12210ea9b5702b709cf000048097285fb0007eae15afa560a047b274415184dc893781c44c201c340bae28000921b031d40b84002ccdafb080a02db2732e182958009902445139eada0d5cf0007655480e9b3126250545c204a0b8fd21d4032a44b06a369320114c8000ecc420911242880120a34c69c2008f02a0840e9fa73c1b024863a80e78005d8b336bc1439e32e16c3740973c001cf5407be1652039e000ec9d98539b0bd0cd56a6bc2749fb9e0b2192fdd85bf9464a122805ce78003b27674e5c64636b4e15c734905a10c163572f78e424b7a5ccba5be5c5692001d93b315a50e3184972a0d41953c72f31100b99a8c169cd084a7f88cd8813,
  0xa7f88ce2a22c920540d82895a2a8003b201391f1a426a522051f6353760901f649cac22c48addb24084dd8007674e4ddb85064d25d404c12329f1b39eba54f6c90617bf0e927cbb87a4b0dd8000420540c39e73c0018ea220e6229933a8000245cf0730e4c999488a051925cf00096c7f9cf0007652f5796360ef4ff11e1f64c0680988a7fa719a48007674e45538569213253b1d0e6185931811122280a9be3777b4dd800122d26c9171042d240004c0514eda4d3d95b748308225845c80fb49000ec9d9d390420540c51970a5c80d3e638a87d934c31161cdae9f90f81ad94d210ee07ee6349000eca5eaf29c61dd2ab261142a8003b27674e4d7b8570c2a9cc387713829c8b97013885cacd41002071e8782e18601436f77cdc43c000764ecc2303199e1e28b39e7041cdc0b7f362245a4d5381f4643c0007674e4f355e70a17029ae473c001cf4cf122249a4d5382c0868c971050ea2410780bb3003c000,
  0xbe0d6c30cc80012d80f1720648884508b5c72ac003b21222496e35b0480a1efd6e5c420011482065321284d41132a970a5503f2ae7912c24356e4100085f3c47a4d4000660453260e81c0ff4c8000b612a81b01a1c038860330660003b2766f7c230282e57b50581e38c2004508b64d224371f90e8185285c99573c896121ab72080002102a0772780296ce781403f1222484045190413427caa06570f02be44aa7f8de3260b32ccc14ab26c3f0995c852ee780053a0050beeb3a804c0a4c29808a2f7c2c832652c98fde3611418ccbb1b0d714400482a33208003b35b422eab2226f4dee5b00012224a288022e413427caab86f912ab260b260a6fcee0372080053a85e00aeb3a804c614c03df0b2ca5934e311495628800092fc66c4ee67c3d1d4000766e4a5fdc34aa135cd060a78644c7b99092185cbce672b374b939e000eca57094050b7327b49000eca13529c8f8d179081c6b2f455077064c9b1b08a,
  0xb34c5c000f81f0001d90700c07ed932eb11218d24281000ec9af0f89a825c4e2814a0945758631f00007c00390425c4e2504a2f7c31ac9320169408006b7561ef81b4a0b84448f80000840a81d0045fa5b5550480a045e05955382770329901818b8a310f5259321f0b42768298031e124333f18f84447c2614ca2ac562811560007c0f45023e00035e9a8ca44b89c62f20640317000ecae1aeb0b5708fdcee0012aa8c8080045caaace36ab322700a310e8599309d0b5414c018f092199f8c7c22245d328f41f0a0670000652d7a414d49c0001ef8613347e4374c800025c4e4e062f208003b3a722228e07e70ae19b63926d770cd404d7114f1c539e0006eedf8aa692e7a4131d95608a640324452be5488aa2cc983a1bb000ece9ccc89dd459c2e35952241bd83e4aadea554e4aac6443081e0b4b26640005eed7827828b5f458004e30e89559308a9dc001d9d39b24d6dc28280c33917125512137c00093,
  0x6bb09ca222c1a03459a2eb000ece9c8951181fb12b85724db0165c36d6e6826b9972ee54dd8250540b940d6ac6cdd5af3730456c5b796e012602645c20a6fb8dd8003f27e8fd873502001d9d3998b2fdc29b8013230c0049b5f610144e364e6ec000951106fb121b8000ec9d9d39c1e0c41804670a6ed8bd54013231cf0ab3703e175d906aeb7019049cac28d4088512ec9b02a553528f8d4068850269ce251736cb98a944156001d90240500098e88a1174b9931ba064089651910b47f830cb35d63f024b335cb95042b315d60012aa81956c7511022064b29aa86163a0029d085146008d4b2603c16ae198031e18424990502001d953a37000aeb2810c01c01203e5d65f16e049a7eb940f6553700012a88aa5cc98190743fc6e0000f8956089af028b21958190f8000ec87c0286aeb7024897a7995d2805964c3e0003b2767759af0229a86e845e051f0dc01236f2fcd5d6e01e12e2732b9b81f00002784d,
  0x156001d907871ee42418ab15a6ed8b82505c0a98a809aa82383f9ba72408ae1978c6c05a6097b0c210cfcaeb0f0001d95bfcb17e9c91bab8608b1b19162a001d955411a2383fbe5374dcc115b12f0dbd75800764ecca188e0ff314dd20908608450a18b240d4dd8007674e6aa385013231cf325286001d93b3a726ed7582e70a094154a915a10c1635728613c2480930123329b9215a0025a3bf0fe0d62e943000ec9d9d39502e145680991994efd2017252a835dc330018024b5e5e8088568007674e6318ad70a130255bfb878d9af0222870b510225b2226c4508f64c8f839c293fc42835942669676bd8cf0c75f01ae18030058c0cf915a0032587f03e06b2217b2860019288d0ff314a18ad64c0a8190350c61de3163449e2b4003b27674e575b8505a10c1647e6af9596e84f09224410d920800d5e100991860329b925d6001d9cc564b0b4260510956fee1809c6b6472502405020140a205c08f841822,
  0x8d62b4003b3a722b455b856ba1325942d0f93028c32884e5104c29a45632861a9e156000638be19aa694d0004027e835b15000ece9c8ab70a130254b25c9864568001253670fb5a4022883032648c168558007674e43c38570c2adc7b90906d644607e110e4ae184d7342b41282e0540a58ad552fa02411c8cb714f0c838a7bee22511a8736e703c0002fa5d80b97d000ece1109588681c16375502dced8b6fa225dd8a8007674704456c6d80b1b5d6f98a28c56b9e36c02456800764ece9c88a906e65c2b9772a6e004b499196e0235af4a60a271b2715a001d91af1560941702a0522b421b57376024bd97602c2ac005b9c146ec003b27674e72138501382b2e48c502d67298951295a8d9b7503adccbadb16de2b4003b31572c705397013905cabbf156001d93b3a73971c2b5912a250409b31562b56364209812a5a2e498c2ac003b301393c0edbf0480a0ba9fa40edbdbab716e62b40004708d9080ee4d,
  0x10231c04c8cca631c003b27674e65cb8515a10f11a9a09812adfa46980ba235a370301831b3263f618e16ae0c338604c2ef3080d0a20c745632861a9e18e0006390453d5f4618c7000d69008a20c0c992305a534001d93b3a72e01d59b3416e15bfdb60699441cc1eaa4025d7c8c7630818adc234450c003b21566bdc7b90906c5ca187f98a239c9043075556e1b57b21470108490694f56e06186c2ac003b27674e455b8501382a46483ca6a69c8643bf4e4992dc398a13421dce5ba088558007646c4488923675bb28a9a000ecc55b8f72190e5cc835342005687f04810d92c2643c132dfa3e10770d9709076a895bd37b156001d95915c00901135d3901f2e9091ca20619496e0c40c8c72250ee2299432e000ece9cb9270b70dcd39972ee55dfcc5c94c964629a000ece9cccc8c7549c2e5c124246a9815043946b74ae1002b412043c462ae46652156001d98182dce5419397156e6455800764d5d6d849,
  0x75641013b7fb6d20c55b5918ec5ea887e214e4046009725556dc1a3b8608c309900f0001d9d3958d551c2c8cc558ac8500018e2046380071f3308200076520dace438866c41a04075e31dd8809b716bcc7043cb631c0064277e31c003b27674e455b8504a0b8639af71ee418bc832081fc3f554940026460ab000ece9cb9270a41004c8ca0b7e811555208001d93b3a73551c288d11d554108222f0dbc0bb712f610c822065d612a8f1fb0e70dcc70390d19184b1c61351be5e084208001d9d3918f90dc2b8f72120ca18800fec9616a259181282884c12022804a3e968b82c8b260e70a62798e2141a03bb342885330c18c0691a1948c7000ec9d9d39030059da9b970a60627cf9296cd4a20007674e5c9385b86135cd39972ee54a1809918600c79fabf4c54290617dc50c003b27674e5df9702dce167b18002d9104909038650c001fa6b4dcc46be5208001d93b3a73332a965c70a248489b302a084a1880,
  0xec9d9d3908c0a5c2b86287315c852eb0494c2704d7fc181acd1c1101f9b6392714dacc8b8801b528a1800764ece9ce4c9ad9717424a70ad6426bfe21403c0701eaa6b1c5305a43294e85943000ec9d9d528ecb04badbd5d15906ea1913028d283290b3370fd90327ea709a13e458428000a614eca46e8007674e463b857b4f82dfdaf9fe0fc140dd1578408512401cdbdb8b731be1fc3f080ca704aa704b03d864c85355be1e83488949c2ac001772ec07892000766f54bab6f6e2dcc6f87f0fc20329c1264f5382587bc32639f70550db4f085000766f95bad6840e28c6f800052118558ab0016e72f4ff6b225040895bf354eb504601cdd5409756e6dbed88dd000ece9cb8f70ae19c8b8734ce244062118e001d9d39bf2e15ace5e98ae3c2585009d232cddaf1560740781ebbab7df20ab000f3c014179d4f54c70809cf24e7654e3e8d7a7586601a48c9317a4e09d0920df1ba768558007661e013380,
  0xb736bc1f84315650dc814409c12cf858231d23c4761576360e233af0dc720c08230f0001d95facb07e96339231cec5d79c8046640373d9b06510003b27674e72f2e8362e15ac9fa58d96dd7bb1b8292add0620a6c9c538855e869811bf6aa650c003e03e02af21b5909663b302de43c50c4054e39386442b270f6155f753c0da2ac003b1004dd5d7b739db6c4bbb6f2860032e5526b2ebf2d0ab000ec9d9d3915650dc2b86050d5edcb6871ee45c3b89cbc69b10b599a6208a2082000ece9c94370ae19b438f722e1dc4e5e34d885ac88228971c1f84377c492d8b6f2860002382908d9672e944000ece9cdbfb72e16d783f08650c9236f6e2510a604eb047c046c8f6e6f94a1800cb0a046fb73298001d93b3a73971743856b2b18fd1446e76086fc8f288000ba92424800026dba0a65100701eaa6b1c530997ec16527144000ec9d9d39b7a5d4d8ac670adbdb8b731bf23d0ab2714e2157a1a6046272a9944,
  0x7c6de8c89c70405bd5e0105da19ac33390a63bc772666743acc6000318006c23e412022d6fa1f028081af2e20f73b24b35d046066914c32ac9dc9612139b574700e000138df19910405bcb92df02006444b5bbe01a57698c000ec9accae128204460286412465fda307c94def8719d050c003b2c982082584ea7650e821f312624429857a8c898418874842080003f05110ca18805d2f8ec250f0417b4b7abc0206327d53012250c003b3a725315cb8525448d361554f2488971cc318001833032aa530006371fa4dd1923318834550144000ece9cb8a70ae19c41a6c7e24eb7143000ecdac89595c25040828a00208f986e286dc01f36f41062a87decbdab0041000764ece9c8015747c540bdf3e67e5c30100e8608c9bd74a0e2a30b8841351c4d8234a65caebdd004050c003b3a736e830a0270ae19c50537107e4d303e95e208003b27674e730b850f0019cb0056cae55b3882700eac8202704cdfedb5bf,
  0x8b05d4bbc8b0244dcc99bd0c822683b337f64199aa3221c329a634e69a2d05a0000400716fad7114730003b2a7422c41ad4bac94d6ba2543e04038017052225659bd0406300035e65208034adf4a0224950007652bf265461c012e9dae9255110a8891b008982a8834841b4352001c0001d95a2aed2bd7487a0da80990855136948a880007e0a257df97e2ba6a34a93680816f9770204a848d8043a1544b3d84a006434d308024a8004fa9320d4195819261b4ca1234456010e85513736c758f14bc9988a12a000261ab2500aa48ca8cdb22e3c54512300048c953004dc558918006064a0ab55c2425453e151000ec9d9d39a7400657b59a8ce184acae128206434c97100a19020a040e296397fa861682c86d3fa1d129250136262b60e0000ec841001721314a184b09d4ec7050412824c489ac44d9584183e43a208003f107e0a2218e079e24c48a1d13a25a4b18c120229af2df040380003b276688929b7b,
  0x7644a8100c359e915748617be27921a531301812814300114b1bbfc18630c003b3a726d5af3850c18da3bb7b03ade8d092a000ec8b916f58ef708093b53162c608c3000ec9d98c7003232dc88272cd95cab677c0381ac84b1867cc3d07b640f3c0700f3242080002804800461cc521c419e789312203cd621d6bc20c3dcec63c30c003b2120f55aca5301c03eee90e0004a83dce3b08f9045adf6ba081ef2e220c001d9e4ca26419b636b186f3c4980f36830c003b248b3e83d0c3bd030c003b212024b1fa5310ef8eb62e9100418003b300282c402e9368f8c1000d01eb7cbb984332b644c25028815561103be430c8014e46230c0029f66a30c61800764ecc4acae12820414320ada7ce80da529a8b1170c41a251947b1c130380003b3104e541939795ee6709c791c050e4a84b0fd4ee54d4e1959272b08b12368e8007a104000140247e22d048a2211422d6fc96040d78650002541ecc635d398b8811819,
  0x6ccf7c2cb655947ed94053146d758f02391a6d8da800588c9c6835e1322981025058e5dc330105826d8dbdff8eaf71fe607188a8068000764ecc6198c132ffc5336c432dacda8a313f25ab62530fc611639772874c1219915dc03e3aada7ce610003b3a734e80099970cb1cbb94336a1f9c556a710272a59b5000ec9d9d3a7c4e8120b9fa1403c06dbd9fc940da8000406f8a2199000ec8950a743228c4fc96ad894c3f18458e16921a450c263000014040644cd85b7bed75653de308002b707e25403edec766524a80060fc98538003b2766d7994a0b040185ef87eb82b1cbb9fe4a0168082439902600cae11a0001d93b3b80928268c314c265ffad0432db1b59b68eaff0a709f4a73bc868d045830c001442def70620d11a0a80a700003c082deb5e2880002c85a5da9344f14300030c3f08cadd5b6b60a3186001d964ca8a50c5388543227d298c3486914308c30011486185ac6eff0839fb28543461800,
  0xea926afba1804610003b30a4925d0c023c8ff0a4148000ec99932d1fe4a8000280497a62e5430d8340003b2b7f6e52504db74139ac98435030c6857406768f1b0534a44a84c89c4a13c57b8f10416b16391c2281982ca605823bc618007654e912320bac2683086e3fa7e42d8255d21fa5f92a000ec8533200c2808298574a47e44d83e448340003b3186e589539514d5d061800764ecc61832c6c341af370040dbd639b564214d2919d36d1d44c89c49e1652307e81b1d0618007678d905da2aec1f83089a3fc9182d1b6000230531aeaec26cda80076600461d746e0231b79a535c20c61800764ece9c8a770a89aba0a310ad99063650fc694d40007660a012001308d9819365c6c340539b5132735639770206dcd41b602e2163aac0412f9c2d07eb00610000200286d8db99b046f7d651cd0006d5639cd0fd244da80039b516c08850c3600e68000b5148ff4b339a001d9db9095754a7020028610c899b,
  0x766e282a8244acdd8728916e67c1b33652462296f82003c6f4bd4943280001acfa368650100239b6b848d123246001fc2e903c2296f8e500030ed60e66eede061800764ecc620023014edcb39521cf8f083274a77843dcec1364192b091188001d91b68f5686ec9f00f6154193c844a26d2b35d2060666dbbaafd2b4728f122e344622a8188001b98536eadd8400c3a9c20e6db5d36c002625c100384c1282e05449231454bf2040d53cf6b32a64d5b30966f5c500f2fe538003b30800d49236f6e2208271f23e00a1b9e5f1be206e0ade43d419bb3791876b0733776f03ac000e51d6de061800764ecf299fa6e637df2b750508158f8a2104001d93b3a720c41814e08c09800b8610430dc3e0a71ee59b2b956ceda32ea4a3086da7d9cd9f95d0ed18030a1731636b6d80c4003b3a72148a4385492274951a73b4001d9d39050091c2e16bd2db0c2b6b39a001d90d06b350e7e2180a4520535e32546d80006c,
  0x1bae217b1a604622200a4e0cc650003cf8a8504000400720d092194c21854f735536d3ee6288d11c0b989dda7e569866941af0490003b236d7ea62a4b05cc54db000aff96c2cbb1626ebc529b236c001d9d3909b6e8274760027e9c31a38eeb11c50536b2b18fc0357101996382028864453b92720699fb0a57de650000cf002f3cf76100c849025cfa8442356f820b9d760d61c91084900035958d90c4ad81bde5102cac72480029d04d09c005fc4776b2b18fc0950cc511638cf000ec9d98c4328d6ac131f09d1d4140243f58dc92379202dbc61b716e637dbb2150640d500942af68ac678c1b18310003b2767704ca464c260941514e248dbdb8b733f47f02584e0f69052588e328001d984006a490a736f6e2dccfd1f009c650003e56ea28ab414e000ec9d98eb002539ad31f050092fca1e248d65b781009613a8365f6e2de4620c305c89654caf136c9cd607bb666529db9672b841b9b756ec310003b2,
  0xd6c11b5d05c8042a07e9227e4003b27674e83501d004b12a19a3b02c802a05a9aeb1d9409f7ad2391690b0a8001d9bcfbf2d64dea1e9274182584e64e82cf20803b5538e49f0106d981936544a62a9d8102462296f82095afea4914a19a4311a12300076836d813b4001fc53c0aa7900006a0dad6df23fa650feced00076701c482256f4decde8000720d4ca2154276084b04eb741363ac766b27eade9a30a6220fc3270ccfc853ac7a0e0806950b328001d93b30c941d298987ad14d153dda1a4fc690c9af00b9aecdb22246955aac158348003b319ef3f081ee0c86527d04bc874190f3f237a0816fca6112ded0e37a80e6500053ab9a00a82de212026c4535ea0efecde8006b390c4ad8164f96edf020029744ca00019e33c003b2b8200492464c266d81282e32850525b150f612c3d1fc48214e1a88d302286239ca2ec08c9200011c21aa31b6000ece9cd3a09b6e827476003269c31a38eee298aac6,
  0x47e98a86422e290540993555197b448028e4011d49724649cb395bf83c5f9123000ec80132006b7f1f911711ae41c91910403c4d4917000eca9d00234f514d32450463c45285a6bc29d7db5d7da45c003b2210401968f1000ece9c8c7002e1adc9ff18812c274ff6cc0d5b2c9095d4ecd638a710310003b27674e400b1f6b2b19c34ae8442504a84006a81cfd1f2945448303fe7e4d79c510871069aa38a513569c6693d5228c0858c4000ece9c8c4002e1b050c771ee45c3b8972cd97109a672ad9e47cd36d00fc1431242afd84d54705d1703606339a0b80057f0bc174fa5833e20baf137244b6c453b6f2ec5dc1194402866a7d02e000ece9cdbfb7200462386700eac13b7fb6c492d0b5a07e65091d8209d1d63b3fe09ac94fd0538ee375939f91323c43f390714e49c45050405dc08548354e59fb395188001d99fe7ec271b336535c040db8239b605e00aca2353f878b144ca45c78800365518429fe,
  0xb1f6d1cad1ab24284542260620002804909f8e11f0780000fc1463e05d0522e5e92ee1b23585f000ec9d9ae86ae6581f828c7c0bb1605b79a681d2ba606200231c8347d8ea5bbba7f8ee05e0d576ca5c191092045bc170007674e43c38501001c1882e0861041602a0bf1ea460c7c155cdb2b66054001d9db937631dcb57372a17c003b2b825dedfdb93fe3109182705522afc0a40bf470473596435d03d035b440a8003b3003758d3d45054e58073952f53f0f937a01a139ff05f6f94223b37db44df8205a42ea4e87f3c152417c000c404e0aa455f892023c200353e56e82735958c7ea8e5127a7795ba81d6e65d6d8b6f188001d9d3971ee15c339170ee2710977000ec9d992309613920cff11cd9925b650f61acc51fc6dedc091800764ecdacac62473fdb336524892d8a86b0b6dc0c536f2460004308ea8a490003b27674e42f8600056e8fc386714e20918250817e28e5e5149514073207b248c003b3,
  0xc2b24ca000764ece9c84006a5b1c2e182e13080c0160505c8d3e3b89e285739ab8f7548248906bceb1743ab970f71f5192000ec849cc43661001a8182dc424003b3a72efc2184170ae541b835b5f2bdcbcae73118dcc8499062b51f39a98c5fdc8392150001d9cc5c733182fccc9636d1cae3dc30f09b78286e2ef82f80076518f2e0782138e161a3e5d145414024cc6afb0c1780a60c81a822944bd02c864150b2c0f81a9b14c82f80076583c1804604d7a8d7e3406248c8485f062003175940bd8b0918000a39702604ab878c91f109000ec9d9d3906217dc2cb12ef6d040b951898bd742e40ec14882e30062001d9d390a4e800b38573e6aeaf8900eb300828000a415814024ac03f8003b3a738b1c285c5cf8b462000764ece31e5c71817dc7049c808fa35e3e1288282261214554b31135b50cc88285f000ec97435707e0a31f5979718cddd3fc7702f06abb652e0c8849022de17c003b20621e02fb98,
  0x15e659ea3ba048358658d4888a84760831235dc848007646cc79285b102c8760007644d42f8b215846e2228415e4714128b1062596eadc8662bc003b2b5a4cc5b3376944702f800a3554e2789115017ea942f02644c2211eaee5c44e887044709412841d804c000720994f454000764ecdb802407d7b9b7d77888884111b013617c000136b405a17bb586138c31074c047d0f886e026000b781303e069daad637c25809800764ece9c83170a6682f9af2494703fcc511ae3dc8555accefc218418c720f22b9206a5eea4816039228424592e85e1c0096804dfd6e3a202ae917898d8f60c4003b215017e62cc62138ecc919499831317ae882817c004639068f82484a328650003b30800d70c36f030dc6a98a1aa4eb1d5bbe8c664b2e1920000dc22170334001d93b35d0d5e8a82804865257032b2f28a5c05932ce01bf9b1144285941b30c8060ce994000ee1debba19c6580016e2d80600b4c2aa716a2785a,
  0x97b66c82905000ed44908702c06abb96f048680004e30ef8152ad33114d700d5420dc312bbd92122414000900487c430c2c4af32a36cf303f3c862000764ece9c81370ae183c177962e1c40db424631317b955e4b903b1050a58c0098007674e631e5c9ac125c287872a0ddcbc43732be2cb84c2fed51cd02b3298a52303210aed65f01a0e66243c000c4e180ca0007674e43c3855f165c2617fc4c215daa440341ccc4878000ece9c88195c255c28282e21e0c48779801682e9865f40703c0007674e40d541754e16abce49c6ea7133a7098e957d17903e1e0003b27674e409b8570d05a58b87b6848dcaaf2c7b33c3a8770d0788f04d108816e22246026001d9d39cb935b1c46384ce143c0130640dc8484c32929ccb3d47740906b0d4888649231131d818a278130004e07e1922262bcca00069ecf08e192000ec8d9818042478390730c4ca19488713eed5aeb1b0341ad5f98d0011b92b91e00175617913,
  0x34b757c81c0eed78098007674e65db8520a4a40b1d85fe700a79c2000ece9cd3a28c0acd01715f0e15c31aab5ee1dd35ed034e970dd44c939583b873114245af2e1c510ce79935a492d4a3000764ece9c82baaeee6d7a26b22e15c308a5ba24418387b2520c0c433a83014e013502530e921793bafa49286ba3e6a8000243612ec828160345bca300076e76c828007674e49112670abf07900020a0dc191470486c0cb4bb1f83c8949284d24883a0a84af0e43a0007650bd7914676a214ac81a4ae6483a062a7e1d00030c1e8d15a311c3240025e9460ee518000153546dc109c26bd2f42613832444c7a0f24c43c80008776ab480d0895c6708003b2cad9244888bb24b7410947000ece9c9b707e6c0cb3859763f07d92925051934a57244188c181a3b6edca30002ad0e448ab66b6518a3b3528c0030f8210c4478db80024319cd8000c3e0843091e354000d051920a2a2e942c9957b4115576ba22c82800,
  0xb720a2941f83dd361ff0f2000ec9d9d390e8e140336501cf39b3ae85860a03c5baa87853085ef0f0001d93b3a7333426be07b36f52a2c870a16c2d00d3571787c933264a483c0002dc5b00887400183c1864c062001d93b3a720240280770ae1818cb4aa804ccd35a5b61d012078208e3dc3923026001d9d398c720c261b070a5fc79178c30b55ca836064e5e154437328f9cd6190f1298a318da82ed4878604384e04b3290f852d954b50f00000e01b5c6634003b3a73505dab3470a1810e0966521c88f4be2210e59b4ba21eb8487800044b8c8f01a1505cc0a946000ec9d9946c326503c246700ed442b7f0387203c0000446348f096150b440a946000ece9c81802ce168f0a830355ddac4f11f0ad0e220aa62204489ba671bd1f35d9f00880fae19f21a180d312a76dd7f9dd4f8360790000958b882074000ec823026c6804e8e64771f18e41c2647c1d20884c1e45181b9c20646c3249aa8896bc4588a,
  0xecaf5dec4aa24287dedba9504299f14a2ae82cab94a00444b1b321200079109064658999361f8d21a61131e4001d93e3a32954d988fa1e244111b22e407c84800be92be8c8321e4001d90afb72f89791b36920757ae4d1002bc003b21e4d24878370652bd74d4685e424898af6ae2bc0003f236658579330befc5a40b815e001d9519367780498911290b0d901e2e408a87a550b57256486121e0031a59b84d518790370652b8848f2000eca8cd531222507917144c088439b41e4001d98283604265db7b2b0de9db9dc1e4001d9d39063705c29779181e021841b5e12427db9a7801ae3536725465c8036aa32bc3c000764ecf09cc514a2923265caa73190604006b5a44d87803a08cd88f200cd96dcb675d0d5c8782828c136f16100f0001d99a3b7b50dd89fc3f03e5d78657e4eb6c2c53756a4304637196518001322663e5490f9000f8309dd5c213344988fbc550c87800764ece9cd1935e5b4b8b85,
  0x7674e48d83f050e1484d3c36043c621aa3857aee4a55c0a240454f06b87c40f06e6b661c48ba6394e940b9965a64cc9acc36a18709283f00113d2bb5b95a248115ed9e1350b9558a6738c6206e1880003086225cd6cac091384001d9849bab2ec82ba6bdae96569964ae4cc9a92e6a172492a55c38554d50000c21896512e00166c879aa4e57252aa792aa43c0012224c4baad92600018830ce6594560d50004af2b449022bdb350b94e303c67c8780084c125f890fb8664030c4f4ae424848007674e69b88070a601c51940003c8a5d96b5e124a58007674e47902885f51acb3859ec125f890f94e64030c4f4ae424a580076452c87c4f1232942aa532b17b16506121e000115ed9a85c84801eaac560003b2212bcd2b8619bf2a0a58007654ea568497e200c04c8395d7b4d99c694a424003b395e24c47d4d74ae987900076554457d2909a13da4dc36ae0fc143f11e4424194af32c4cc9b34822844d9f8af,
  0x652bca382432c3f05704f09a4d9f8dc36984cc8d91322c52c2da55188554a9b436a24b01f80085e46c8991621243c24935a786c2cb1336a0ab8928b72682b92ae1c2a62b8003b3a7216c2d3853074ccc3c6f54e305578ae16698c318654a29d9ad95c29f67c570007652b44881b040718c3800764fc59d11221e62ca585b4aa31252955360d0c878004c865c7994b0004d087a570c264099aa955c2d487800764244492f395abc8308221e8cf8cc06011422d7098d03c67c878007674e40a82170a426e104926a9469e2e63604cc41b505ec4942de1c4aa54c84800764fc5795ac03a44884dc332e16d2a8c494a554d83432120009a109b9c4cd54aae16a424003b2a743d0848094ae7283108bc0a984e185b93c4240053a122248048029e2ea0302e64ab3dc848007674e68cb8507e13c26dafb92954621552a672d3912107e0013ca7b25a3100014bb666521791307e5c6c90221235df028879c74581f800,
  0x16b6bf27e562f81256e0973005708794b22c2cb02d890b43f089114164001d914b37452c00115238cfd435891585700010f22c2c879d8a2960002d060cae8fdae085036d787e0001642b1431124b49f4318854a2a284e0b2000ec87e935268a74750000486587e8fc16a4d424d8c2683a88e1156702d4003b221e9288b11bb124488a068a7c960750ea0014fd2c8f62280019fa5c22443c003b27e29289a29d16a2e05b913236ce8892aa26643c3125f31e3b85a8004c26447a10f000ec967355a5c090848fd268a749abf1182304003b27f8ee1dd0d319aa908690c2e4424003b21fa4d07e2a653a2d45c0b723644d9d1125542fc5f2311820019faac2242dc003b27674e41fdb95f0e145735709a090143f116770c37be372416c1908032e65aa74ac2664da4c01e9b74fc8d911264cfd5511407e001d9d394aa311c29552a6740e5921166001d9d395eb50df0c9570ae1847b8a6f6e21bd1ab15c0001f837,
  0x24a3040001d0462e05c000764ecdc600467ee385f912720306a649d01e70e990b910a2e04bb16c082e4003b393c12dd300672c0164ea5574ae56a727f0b465a578e83e84c89a34718200030bd94ce3b85f800764ba24f8be17f5488d913b0ea0c748be0002f9f8b3faa4038078ee25c99c5f8007642e6ea9afaa625c4e21613c28d2ace30b4d798b00f01b80c5c0be00007411d9d6116f45c05a188954ae8b90017563b2cb05136994b281462e0003b2a75471ff80235f54c071b1b7b35dec8dd1468645b8007c17e5390b509797241c1832003a73cea16a000595ec7c7664570b50003112a9551640009692c24357457800764ece9ce0ab7ee16418afa38e401fe00aa8c5c591bb310d5df8d9a0482d4191961fa4c89a29d1722e05b91b2264599d1125544ce98b092584a1a10be1ee6e8eb95407e002c52b12a82f8003b2a5c4247e932268a745c8b854c2dc8d913674449550bf17c8c45a80076430419002
]

private def stream6_1 : List Nat := [
  0x12023e5fb271721885f33a4ae15c73180361659c9cf39eee50e80ee2acac05a8006bb36c5f0002364699e0b9000ece71b273f07f0480920c81aece1900b22ddbdb7aaac07965b5c1702e0003b3a7427c5184006a1201e846086110b7abcb3679cfc1fc02f7f2ab3ac7578dddd1031700025300601000d0d32a6b920c4b61947f21e2bd786604fc8632f16e001d93b3a75780d9d371230b0d9062758078fc1fc7565bcb95fcc6eee8818b50010884a55307e001d93b3a724981804604ce15c303f00ce59b2b956ce2d5c78c770eda091d46494faf0ba497422720155399f8580706805135727830000ec9d9d39b736fdc2dafb360a0120af7e22d6c104d7fc1385bc3817d4b929ce3170c04c880f01af67049900a608df73082a82d40005a93e2e05c91bb58304620ee01f6ac970b8000f66deacaaad278620007643d41181d6116763b344676588608001703040781e6bcd70518b80011d983d9c2be579849d2,
  0x72a6aefe3a68aecadd28b5000ec85a98b1cc3a41f8fc06c0c854a553ea2402ca2043826c4b2e2367670115331121957198d03d474548001ea168cb90f0441aa56dd92296b26d8f7c329908a91651aa00548a900046c8891a51acfd400b0c329764b1140002e6d60f74c84548b33c21e002e49f04ab0644859c4408704b0fc000eca9d5d5a3208c0e80206c0c8cbdf91ea954fa8900b33890e2209b02584d9833902611fb289c21967999f93606c74800a74312fa035a32398003b209a2d6fc8c4172398748f54aa2427121c4401882b8964af658d98989eeb840f0b50002fb0cd46117814303277f27e0490648deb28c806604527965d5603c3a4003b203a0868c8329443987a8e94a6242710579ef658730000d61c6ec8f5000ec8ff1b1a8c6d10e327131864c6862a3a3a4003b2344bd0328620cd8663e3273f9518500b7c0a398003b312623e57b7b064dea8cd58188001d90350054641f8b5170e412ae05,
  0xc822d7999013a1650a8b7064484000d764a35c000e6b742bc8a0e44ab4b84d0324a3288320533214cc2c914000ec9d9d3aa381807a8af3f87e0322f3320c1dfb62c0b257db3036a66c25b2aca1c837a4f6033ae390003b203a08c014773466217a9ba3f8c9cfc0660a622f0cacb6106acaa163036740e992842a5b4ad8113a2450003b21ae3992abe4c0b4b84d1ba06c0c928a200452883212e3218082c817a66b265081e47ebc0428e60014ea8e0601ea7f0fc064321673160597ed4cc190b71cc001d901d047464dd03606422f02ca69441807a9fc344190330b765035c003b3a722a4013861cd7e057b88c323a5824a721e0fc7e2f50657109412922807aae8b24aa35c4815564e9e2df0a900016c2d06a17ccaaecca622954c48914000ec80e823391676791560b67786c8dc4f243c005ba934e28408e9000ec84008f4a63d45adf432e08c730007674e43039a04800add3863f8c9cfc399714256da388,
  0xc0024014afc59225951830452980f4ad36444c003b3a740adc65d5bfc0840a81d71c6f0e535db27500180911253c84c0f5848ca12a9130cb3cc760ec00138e8c83f4aa2410e22012d54c44b5c03c4b0311f13dc18c968004af3ca7992c000ec84c9afa382a4194a66b9290304a263418c4d25122800271d2e4aa2a4005371894641a899000ec9d9c7ab42090140a900ce59b2b956ce452fc619133842c15d33dc454c82f30b016666bcfa880782c00003a08de7d596bb1f04906b0a646c88b274381eeea0984b6b8c76a5d0cc164c71150014eadd04d09cf82134384288644409913154ea901d132001d90e8c21066c11ee12776204af30d6074fa3f80cc450003b27c0134270027fcfd90aa13bc826829a530c0c9cfc0645e607411c7c346d748d9110cc29f0ca7f5966ac740ed4fc224519b11d0001d94831536698bd51a384524d0b91ae486d6255c0b4b8dd0f7b144548b33c152001d90601ea7f0fc0be,
  0x42f4701b03294d0396e8220422c56e077059091ae1161e728d4406215895d43897058001653273f021432a57162001d953a16211c1b037044084040036af090b58680ee0b0fc02c000ec88b0f3510a24560b150e25d1328e2322c4003b20820d4195f9aea2410e3270ef214628fd36903a530c25bad7011cb02f8104003b27674e69d003044b6ebab855ba22c4d88735e94593a1c95e18ee14859440547e9832f92c062800764ecc44c7e5ba08c86adcb548a44b0c218c315510c2000ec9d9971a320881f8412266d24d89210eeb1133ab0820008a1133f87e0319130001de71a55114241ae4852184347ed7e228001d904007c88cbe4a67e02403bc85438d707ecb0226001d93b308288df850f1162424290d1fb6a9149403dd28820800764090140433613d43b914b2d864761af375470548b906529a121161e7628760007644b41a832bf23b089a553ea2410e22012c6cdad8890cad709601e1d80029d071,
  0x719781d638ea38e41d5df03598658f0be12446c8d5ca67a3dc208fd21aee82c000668d3ca5041000ec9d9802494ff82684e8ea0c01b03232d289c037f3476f63b06664efe600853046d75658ddc32282a65847d92388583000084d0a83012c26af25840a738cfc0648aefc820889432b3f0cbd6afd5e45e0cb52c0c000581a8a166d98831a4e29c5ad0047818208007672690adf811020d682191306c9d601e7565bddd6372060c0003b3a721e1c2b860600b2df977208e3f0538772c48cd339508771c16000766d681660a18ee59b2b956cec49b402c000ec82c0020a16e02484f00c6007602c082264d7a17a380c911ca681c269288633eb2882d05b4980b000027c0193e9b8410000097302c04f8001be4f1585c4115163694702082d07c189e282c00024843d77158001d953a0ee180310024ab13c452dc6b93d00f062000ec8a3e56446101f83c50c0188facf30c772e96a5129e5413a841000ec8209af,
  0x1a56cf033f7716160000300041601b0328872be4d1acc323142597f1d23b193a1c4402f02b896654d74380233ead6c348300002404958492c1a8fe0ec000ba6530e2122249939e403a079708e9000ec8e4c9603c7f0fc35c0a61992b0e2000bd4588c264e871100bc0af2584b35d0472b57082018a000480951240912ac960d4fe46100064e8724b0981780029d899a880800f078392f3e534ad8fa249940234e56791006d2a0360a7a713be38c588000b4164fa8990000800f49b0f0001d90580f0135f19f0a4a7ba04a531208810e32712c2666685548a188aa9534d8160003b2bacc7e9dd41050166f6a1ca886d044bd1a38ca08eb4067e3d84c800764f8aa18783e14966685348aaf68e390046bd6f8078000ec9d9d390de00aeb31f70ce22fc08f1016105a878000e28748800de001d904e097758f7418c214ec299f457a1982c06f4a6188aaa734d83642c0004f49e53b8e20c4001d984e79408c0118f,
  0x5d2246d02260aa2752106d0d48004f8007659272b08b122c859007a0f40024bbf1048020cb07b15e4c89b8fa6a42e89b353604ba45811255a331532b52a627c0028d5645583d8005f0c2cab858000ec9d9b1f6b4090140af060e59b2b956ce161f01ee3e106434ccd0a67d03307bbf18652b09112491593ce34a6188aa9534d80c0005d8812fe27180f3221ec003b20d200aeb5437c7762efa537c97e28e605120871100960e06041181d8f8b8ce51111e046ee7a5d0c4198348000b2d71943d123ad019f8f60e000025d13a7b4f1ad51c046076ec54e3938644935d64e1ec34800766f6d0ab124262582684eb741621c5f811020d0c8981786ca4b09f7587f0fc58475614e2bbf2c6eee85f50d7ba3246a91b22246956058000ecc4d002bc961029ce364e7e22bbf20c81a42c1ab74ce951413f454f58631ada1828c2c0001076cc42b5d71561811b8b0cd81869069000ec8440a76ba86522823146166a3a56,
  0x70b5d8d5ba574c3d80005393f53856083aee246800e9bbc164da4fd72140c78000764ece81501bacc7d28026130ee85d14d20e8b4748005c6b84118ba0002e80b85bbe36101f08f120800fedf84a419441ab94a15dc0a0971305c97082302e001d9d39004629c33a0020e7cb6ab93e205c11cfe0cc07ad009112568970a521d389440d47714e200b8001a433175547107408808fa2115e8748007c82b9f18d2000baa960cc0014e8258022fe2c05d0007674e42c00170c1342706f7c0be1f1388c4b10efc54706f2bed850e07cd94101722de0642c000766161cb3951c0be058418096090140af4e431a718ba01a03de7c07652160003b27661ea8237b122de9133b91920018285809627f06418160090140afbf231a718ba038080e396f2aa2400c9dd652496fb8580016113c95518c00271be33222e8003b201001e821f3126250488530af539130ac13a948580007644a41912806f2befcdf813e2b03d151,
  0xa9c12d7c5430aa2bd390c62522b97f8580014e858002159925001fd0da19528982136052bbdbe1229405d0980aa001d9d390b0005c300d09a13837be27117e047caf1e5611bd81d0c0de9fabd99cb40006800764ecc06b660640ddb2cafbf35384f8ac1d39247707a2a2ba448da044c1544da520da1a90000d0003ba2506d0d480077000767924c525174026dcfd77b46658488faa014087700009726ac12f5c922c1001fd0da15432a516bc9404d82012d5dc5d0981d20003505b4a368c418b00002bc00a7218c4a4941ce15c27c2589f000bd4352764a253c570008fa7240b80002e090143f115f7e5390c69c6f8ef619101a080b797257804011ab9bc01985739031f062f80b09ccce4068001dc3bda0b462b22c00000f01af3e03b29add0626c80d0002c0f98530ae05c748e002e001d92511e03a44889d44c3a4003b31ed402bbd02a02249dd0e929b779169915d441eebbe41743a4003b3a734e84d883,
  0xb42d80009e1348584f0007acb2ec690d16c001d93b36cc0c81bb6515c2da3a996774f51b80241a832c6b36f19347150c9a134271120ae000ec8d72e9134271120c9000ece91b8c616be18138e25347318d5aa8aba46482415e6587d134568acc5b0b60006a036860192186c02022a01ba0426d2b6324003b248a3744e5a3810324003b313f48d85af8253472ad45232cdc08fb6f39e2b8003b2766132eb47532cee9b80246df68436bd40b6350658d6b46808da861542c804e89f0007f5000610da00006801b741603689f0966029dd1319209057be30d4034002f8a863830709f000ec836802097060c053b302039e7b200482bdf186a0da001d9d430db4eeee0e0a2165ec25410d543dd30af930229d29f34015dc488baa02ee9f614d0da001d9deca837ac3558474c2bc4789074a802fc5250da38264ded0da0002aa51bb826cda57772022848d031741b4000c64e41a8003b36cc0c81b8016cb2befc97f,
  0x6309408013f6582d8003b25f0ffe8e2457b21844ea430494280782059e5bf05898020bb8538007674e4d4574a10809c280f8106944189d000ec85b57413abe20051c35140229061774808a693c0aecc94dafa21015c003b314d1d5dd2f593e80830d00a1229c4e85a07c335288c945a8ac8647f13a0006b0d4196a8466800596b24118c9001005f98231800004f3fcb08169eb2c959608c5380014c29c465007b21840ea02a8e1b82b8834a4298000af0480a0008c91811d484bba7f8ee31bd2e19c278668d11a62d8659a513629ac587859a4f09dacb7b82d8003b2616be28e3ff8a4ee9fe3b8c6e658668d11a632d52d8b19c3009e09b2c0ad56692b7b8c28600005a08648850b19c001d93b319213585af8a38ffe293ba7f8ee31b9961a633865b7b54b62dbd09e180686c6060200bdd86161192001d94757f8ee31bbba1a6338658b6a38ffd52a9913c3009ddf8b181e08035ca163240049a13d27ec20b6,
  0xb4d701001488a66c29b2d1fe4f54800e00016c2d028bb268e2b9463e8fdc298007640b4218300027fd0c06011c490d3cfc01cf64d1da2b0215dd88400b6169e40270a67f0fc2c87e43c4180002724f94929417a4eabc057000eac139fc9456d88bd3475ef44a211d230281a028c3883b429800766d981b037003689b2bd93520800a01e2e80c0003b301e0b421cff3fed981bb6524960c3885b0d6628fe36f6e003c003b298b84d20c6414a0d4f73130b203c003b20031e81812608c09806d827fc134270ae0ae29e3a853a38ffd74a457b21844e82405027a8510901e034003b29342d90c508040262c20600a63da802510c21b901053000271288534041846486610e14c003b3a5e279b7b70130001d98a3008859dd3fc19a51515b7b6f553043a50112260661c421203c43800764ecdb803e442dbc4b9c14a028c51800764090143bac6eee1fe09e1963205d8d51a6346c22955464255286010a2704bb5e,
  0x1ce15c300f7b58b9c146570f5882f2360fcb9c33a391126b51d07930a6000500f000ece9c806006e15c35bfc5ce1eca80f000ec80480500e6e4070007674e5b038c70ae19afb8ec620a81782b0260b00400d18f828bbb8771ee59b2dc1bf0e45cab676d00382384604d975f5de7c2e925d089c80551f0b1f1089348954fc290034003b242ec481202808785abfe2c0bc038005b9b7e03418dc101c03c0a02d9fe0da485f8c22034003b27674e6eb4c5c26e1449cc406a100f76109f57603218848b3340a0007674e4153e0b741382680170ce29f1388bf023c5280f98a82aed8360816c1b28740465b4b901401e001d982a05a10e579ff8180d820060b60d95e151201f6902d85a7244e89eb90bb608c0e9a42dadac080146da679b71423f08bc1390b8d8a4c078000054201055035a0768e3d9b0203c003b27674e40784e09a005c35ba714e22fc0a51480c2b7d6d98a4901b040a8e278075bd8ec9152a452,
  0x8d58cf387c026001d9d3901ee140982c00c00c15c8c01e001d9d39b72e15c33878ca204401ac058001d9d3901201403b8502600c1584c94e04c0062e7054eeb105e05600009b828cb05ab1081ac21ae0855e0260021304f0981429d81396811b1a02a8637e414013000ece9cb5947ce141182a06e0ac0580a772f98c10686541f2951ed054001d9d39bd5511c28680ee1ccf6a5789e1f21d0858d29397e88987a489709d6030384ea02b000ece9c82a340e16a21720d01dc3980c30493e27d41738225cdae13de0600906b3380a8003b3a734e80580a71b639c2be6304e30340633e900c3e02407cca32b091054001d9d39040e14d02469c61dcc354403408c0003206f0b8390733dac42a209101602ab8bb5aaf7501203b173210b99966ba4d42f938b5c39c8e33d040001d9d393d6e14393830e66240580aaaf50447b0f11689d91b840e3880f60377e8dc1b7c05244bfecf1301bc9bd350db026001d9d39,
  0x54002e08138cadfed9013000ece9c80f70ae1ad937f0600240280701c0a8018372cf8b9cc3870480a29db972cc175ca81802d0741fbbbaaf0511f88a01e0002604aa760dc003b3a720a816c1670ae1b1739870ee5dca8372caadc120280ba5920e8188280fecb82a000ecdafb616c4d8c18c4d6c8de91c17912209263837000ece9c880103041c2d973d019c361824768dc0508935a0c4003b3a730982784c0a0e169d82a3d60c439073c40200c1b0f016029f33b976a618c122764618c488716480dc221e82f2dc02136f651014989224d09a86d82a0012d02302a8637e41402a000ece9c9eba76e1439989016ed6ab98611eea987ba9116e9d91ba50e25e5920280620025a046c680a81500006000c09dbf060001d9d39b7204dc2b86c5c0b40235f70ed85b136305e8d972b640fce5a082e772a19cf42390d8224c2d4f0140c0003b3a72f3d1c3856c81f8401ac05e001d98720f8798168007665a267047,
  0x665418852062001d93b3a72129c2b8a1fc1582904d492e86011e93ca7a1c13660676c9b2b7f5d8010b43542ce1183f0083582704d224094001d9d3973020440385358018045b4864e542680076604c18b966cae55b3c0a6d2dbc2536a102202a704a000ece9c84a61ce140235f6c2d8db23cb80c1f833c023806b2079e81342720c1ef47a1ac25000a781b15c249804e84250007674eeca804730e5dcac0a062dbe249950c60c4000060074ec0980001f7a80980500e0a81805009814425597b2a2502208d98a11cf58720e69000780061a8dd1c0290e41f10204708d310220007678b816d95730e5dca8306bed85b13630848e05240b46e11c234cb0600003fb64084000b2ab70560902e85eb645920ab7f030eec180007674e401b8506f8b81597f5cb6c82e85e730dfeb2c1572e59c1e3bb72b464150007674e41538500723009813000ecedce2e05a04dafb616c4d8c152366c81fc150000580bed937f,
  0xa76e54270522ca0200383e07c001d9824050591b7b7177cdc9ba047ac1096350771028fc29000764ecdc507f1fc149078a21435c828b980a61340235f00a655b0db46ded89cac0a0a2001d9d706cc0d9b2d498f117ea29e306600c05b822f56c9bf851000ecc18b626c2d7c28b8a1fc14829a4901ce86011e37056c9bf9682ce11c230089a01a24e24806425a20d741ec0c40039809a01403db42cae54298007661442980eb2a01aa19840d811d24968742dfe01381abce082880076617033a393c2e75b639b6d76d4298007301281f00900a01eda3952ca138120285f0590408188b60fc1e051000ecc165b26fe5a02384607ce59b2b956ceda6f33d2a9c0f8005b472a13868543b2e1b03ac403e20f81f0007674e42e06770a608f7b6b6d8138003b300c022da395864090141646dedc5df3c76e4dd01e04370558212c14a336c83b8816fe8fcb43bb78622804d570940002500900a039cc5b472b0295bb6f,
  0x760d82b5f62d660c4481f035374e2bb512f3e045b5b6461ba904720ae000340773ee158003b300800dafdb85f0d840280701c2544a08107c1142582405081e2188306c11904a03836e11c1816b645d5bf853000ec9d9b6687e83eb93657080d901b83b64dfcbf00c2f306c1984b000ec9d9895c4a2202836c6d664e301be0d005aa21c534207e5fbaa078ea4bcba774a1140003e7981140600b2e25caa202807811c340773ee0f8003b276612e131c534350c4785a0b6ea8029f475211dd3c1b408841d28457085e5c1b7fb64114003b307ce700539ba894720d07748e0f8003b332718031ba03d0e7c1f0007674e5c2b8670ee241885107cb95cb00572a14dafb616c4d8d87042062002e0c65b64dfcb404708d84e32053000ecdcc03e00800daf8526c2e5db136372b0282136f32a18c3644946e2001f000766e5802b6572ad9db4bd2bcd538290007674e41f38572c015b2b9591ed9db536907c001d9b97,
  0x102115665530480623016602415c003b2c3e15e190240505900b1c576a23e4205e1021825e8470ee7c6e49f40dd8082b800764ece9c881c40c9191a118d689dc2b8647d45e8a52a0eefd28f08a70e3ec81424c04f12bd6372361b89e1498e4d2d14cf81e6f24b6860000eceb609141611992323a2908c7d85e00015c2e028048178230328a931c4885700017aa9c0b0bc001d905e06c80c2f9c511f2fd9103ca38178003b374c059d296698edfdc238170617c003b3a73758b5c2ac8ee141203c8ab7d82b37b306de80fbb59bb5b84b85e000ec9d9acc2ce5a5bf83606ae0501b83709959f437b116de8e285c000ece9c880102165c29690480a02b96baa6eee0589103f0bd071831e8258340770b4936788900ae0004008106c0d591059000ece9c824050e142b84708c0c85542f8e05acd80f40b31cc0d12925060d348772453c4c91590ae000110aa76a6c32447303f375db9563b2164003b27674e710385,
  0xaaa23045883c0a9442d85a0c6b2d2401e0373784bad80040000a821b85554460834a207c003b3004d60b45380d78770037f03c0cc143813061932b3830d01dc2d022708922a007e12ee718cdfd73626b00a51004001d9d390af6e1c28080cc0901406b08e11a384430f3390b21724aa23e1787503a7c40fdc2022074003b3a720ca384af70b0bc3a81d3071c40f81130570a211fb4a2224d83d86501952bc393a0bf4a9122bea1e4003b3a7215cb5c7070a07c0dcdd30f384455332a6c982dafec386c0a80da3bc07c004f00b42412a875000ece9cbbc70a074b581f30616a78255120074003b27674e40e8120426bdc2993b841a12898310607e44d0f0b69540e80098f15048871000ece9c9682d4e140f9830d015aa039b7381ac003b386563cb38610c0dfdac06470223c108222d25a81b0334075adc1b840cc001d92dd58a2302de050c80001904628e184000800b251dac0320c0001d900900e15d7c094,
  0x76613c2801833b18031b9c024e6de01f60194981e8007660cc10db98c064dd001802ce7ecc1a10cb22102022000ecdce00a7375102b021000ece9c853b2ebb1c28951282041f0450960a10904606d06d018160351ef111830781580d000764ecc10c8ab2b1ac115970af63cb388e98b895bfd775ba11db6381708dadc1c604060641e9690320004a8940480a2b705a0660fc2b83d0ae0029d01800f180b30120b40030f8220480a019c6a0ae0ec1f85647e08800203a3617ea9d5803c23c2b80008e11a6244347c0cc003b386563cb396906c1844737f4075ddc0b84706088003b201c00810e1e030be23008108a04966166048084000220500842342abf28f8108002ca5a42e059044001d9d390480a1c281d03c69e0982100023c4981dab05900b01d0008f84a8811181780f00076424c478808547181b05f4060740000600b6e40d8007674e69db8503ad54072ec310022a881f00411c230322d20a21096b,
  0x4260c218680e719233046000ece9c97070a0d22703e0185ecc33a574f012caae795c114005558d71401f0007674e40759170a064218315ce0a41e8007674e69d095c877e401b856220e43b876050624188007674e70cb5970a1201de3405060c340770e67a8f6c2e5e21b81109249c1d00c22087b0ea1f0e3b3c754a78290000280596c2e60c8140007674e611022064099c2ca601462570873858088003b3a734e801d3e2e6e14340670166241300084575b0c16c02c028e3c071148810e2e112c088003b3a72084f63853041dc319893d002c1a00f80f06eabdf9440b79da1552a65693581900049c9059e01e001d9d3905209807b8506212427850036066a180800604c110665cb7a801002000ece9c8280d6e142384603400acaae6bf32bc47a3c06572411000b8384e3201a000ecc0480703200dafb6103522acad971280881403d08e11a1a0190011a82803db315400580a34264c329eb40816c1e800,
  0x91814c2581591e15c1ec1f6aa054003b2ab26c447057001084258007674e418c706b4e141f04b5cc5a70c815395708490913f92147e90b7f56a4a48150000d01c9ee3e018c2980095cc941d84b3e07b83184b000ec81f04c01ed62cb6198e06c0ef4893913c8978dc1b32213d84b0007faa9212122120003b3a753a44988012482c1f000764c4aca834c33084dd0310000240383106ed695d83407aef00e2c611c0ee7a83e8ad506ea047b78070003b380f1ac1a207add59c4b047000ece9cbbc2d3139c2c110300f8bc01c89861a933a57556f1d3ba9be6ff40e000766e0210b7f07cef04703d000ece9c80370a0c60e2c66b41141dcf50ee6240500b04c619d2ba780965573df9062001d9d390980f5c284508d1ac188213d86083b8633127a005834be701e0fce9a3681c1d8964360c4003b3a720c5c2d976b22101daf10501ccc1831000ece9cd956aae144307d0680f806186809221d3ba52fa0ec1300a,
  0x1028451f88a00a0022fd9500c001d9d3904a056f4b8570ceb9c3bb000202402807b2ae61cbb95c30aecb836f02cdc6055566e41744808f6e87962e4250ec10c40a1147e22802000766004020036bed85b136300d655cc39772b028b736f002001d93b372c149caa363d0f402106c42f50c1dc1400c001d93b3a72019c281ca8c6c400810b2a0d01c8802c9051b79886e21b1ba425002001d93b372c006eb052005519ca83c41a16db603a072dac684cb30a19c00800a740070b414086620b55dc0b6001d9d390a6c48f838591f1903183a3dc0f0003b27660702dcce72c1491d39511a2250ba394260ec1e0630ce7ec0e0000216541ce4382965c2d8007674e429b85020e58293956247c24788ec2f12c0e0007674e5c03abb2ae15bfdb695ce6173baea9ce5c33ce972b4f808164020001d9806011656a939872ee56191646dedc5b91e58b81dc21d3f2d5374030007674e42484f0a006c0e385a8602001813,
  0x780562b186911012de3a708ae942317d0765ce7a80a0ee60c038007674e5b8024068e15b78457780de62c58b760e831b7b0647e1bd1f6a54054003b27674e40e03901ee141283495c0f01f35902a0317c2db0980ec0c8320506c0219830ee1ccf51ed97d0b83709287408a1e220b3c7580c0e329e754060008d621822c500760302380c0017e40abbc06e0957c08498a15c1d45608e0540000307a0ddad03c000ece9cbc6576e140b04c0267a2a08639107bcc139b7380e4000250692b81f23e04a001d9d3978caedc2b6f02c131b88133d101d73b73102dd503825000ec9d9d396e1008122db2e02b5c2b6f72a0d2da44e83f7e5ccc5000a6fc22ba2964e922c01c00000c25805000ec9d9d3975ce15c33b070e01400824020019cb3954315ceb808e00200000de900200201024742135d1bb17488d408000764ecc0480500e019cc39772a5c15de180483f9b78166e3028e1b720ba138478906e917212843,
  0xb2a03a45007000011ad2c69140dacbc43008001d93b3a721301bb850080d81a859a36d64bb1ec12a0600b20738d4a84d09b646010003b3a7310dc2b59b2f22b0cc2ab220ec0383205010c119b0008098c18220ee1cc089ea3db2fa1c9c00dd678eb14f1b10ecea804000ece9cb233d8159c2d2aa7e02c038007674e419028086e141318304004839ca689eb8402000764ece9cb70049644b848a70adbd728040060ab0f2cc32a5a43184007149e5e03f47823c01800b2f10c4a04006c0e23505658c80d20072008001d9b8075609dbfdb60080042485009e06c03d4301000c098370120900505307a03e3803102a0040000c07d10d92d966b06c30c9de3a4bd86e0d91b52213d8150017042bc1f018001d99f0b8418dce1ee736028003b25990c81a0050c8b741940e012001d93b3a7202403b85019656aa3551082181a1c8
]

private def stream6 : List Nat :=
  List.flatten [stream6_0, stream6_1]

private def exports6 : List (Nat × (Nat × Nat)) := [
  (1322, 0x884409000800410c, 0x20000),
  (1473, 0x210, 0x12100000000),
  (840, 0x50800100, 0x408000000020800),
  (1104, 0x9e000e00b420439c, 0x400010b000c00),
  (1235, 0x8e008e0000000000, 0xa008400),
  (1194, 0x480000064804108, 0x4000002000801),
  (1301, 0x8200800000008300, 0x100020000),
  (247, 0x8c088e007480130c, 0x400010a020c01),
  (796, 0xc488e00f480130c, 0x8004000102000c01),
  (439, 0x801000060080918, 0x40c000000000000),
  (640, 0x4202ca00000, 0x0),
  (746, 0x80000a8200908, 0x4002100000401),
  (380, 0xc600c00, 0x4000),
  (788, 0xc000c600000, 0x400000000000),
  (172, 0x60009000900, 0x9000100000000),
  (222, 0x10000a0a00000, 0x4000000000000000000000000000000000),
  (220, 0x900090000000, 0x4400000000000000),
  (265, 0x80c0f00f4a80784, 0x2000000400000a00000000),
  (170, 0x900ac280784, 0x8000000000000008000000000000000008000100820009),
  (331, 0x10000000000000005800000058, 0x48000000000000),
  (459, 0x400000024400400, 0x400000000c100),
  (179, 0x2009e000908f4e00608, 0x604010a000100),
  (201, 0x8e00090874c00608, 0xe04030b020100),
  (223, 0x10870880000, 0x408000000020109),
  (261, 0x9c000900f4a80400, 0x4040000000108),
  (269, 0xc00090c64880604, 0x8008000000000008),
  (322, 0x8100a0000000210, 0x2000200400000000),
  (323, 0x8000060080000600, 0x2900),
  (395, 0x18080f00f4a80604, 0x400000a00000109),
  (408, 0x8810060080000610, 0x2100),
  (129, 0xd002ca00204, 0x2000000000000000000008000100020000),
  (234, 0x9002c800604, 0x8000112020101),
  (194, 0x10000000000000000000800090000000000, 0x8000000000000000000000000000000921),
  (228, 0x600028424000604, 0x40000100000800),
  (333, 0x1000020a00000, 0x4000000000000000000800000000000000),
  (320, 0x1000090400680, 0x8000000000000),
  (437, 0x200000000000204, 0x4800000000000000),
  (206, 0x800ac100684, 0x8000900000100),
  (444, 0xc0000000c000480, 0x8008000000000001),
  (483, 0x20400000684, 0x800100000000),
  (473, 0x100009c000904bc000000, 0x862000000800),
  (83, 0x10000180c15003c600600, 0x6800001900),
  (509, 0x204000000000284, 0x8000000000000000),
  (240, 0x8000001080000, 0x800000000000000000008108),
  (291, 0x800000000000c, 0x4800000000000000),
  (45, 0x6020000f0b0090c, 0x10a020601),
  (253, 0x100000000, 0x10201020000),
  (405, 0x1000000000000f0f00000, 0x0),
  (409, 0x8000908, 0x84000000),
  (167, 0x200001004, 0x88100000000),
  (285, 0x60006820000490c, 0xa000007080000),
  (431, 0x60200000000, 0x100000000000000000007020000),
  (438, 0x60006020000090c, 0xa800107081600),
  (326, 0x51c00100, 0xc000000000400),
  (260, 0x900000000000800000000000948, 0x8000000000000000000000000),
  (396, 0x6000000060000000, 0x8040),
  (115, 0x8380808, 0x1000),
  (248, 0xe000000000000, 0x100000000000700000009),
  (241, 0x2000010001000, 0x208000000000001),
  (343, 0xe808e0060080108, 0x800000a008c00),
  (301, 0x90009000, 0x8800000000),
  (178, 0x800000000000c000d400000010c, 0xc000005020000),
  (233, 0x808000000000000, 0x100000000010900000801),
  (174, 0x600, 0x100000000000000000007020000),
  (177, 0x800000000000c000d4000000000, 0x8000000000008000005000000),
  (190, 0x6000000060000000600, 0x8000000100800000800),
  (192, 0x100000001000000450000000700, 0x8000000000800001800),
  (62, 0x80101104, 0x408000000000000),
  (182, 0xc406000e8700000, 0x1004007100000c01),
  (183, 0xc000900e838110c, 0xc004117000c01),
  (184, 0x600060000000000, 0x1000000000007000000),
  (189, 0x1004800490040000000, 0x800),
  (195, 0x50100108, 0x208000002000401),
  (244, 0x80008000000, 0x404001020000),
  (251, 0xc000d08e838110c, 0x8000100000000),
  (180, 0x8410800a8100608, 0x8004901020801),
  (270, 0x10000000000400009000000010c, 0x8000000000008000400001800),
  (229, 0xc080d00e830010c, 0x204000907020c01),
  (227, 0x8080f00e8301704, 0x204004807020800),
  (214, 0xc080d00e8300108, 0x4000903021c01),
  (288, 0x1000c080900e8301104, 0x4004903020c01),
  (231, 0x8000900e8380704, 0x8000000000000000200000905020809),
  (276, 0x48001900e8100704, 0x8003005021800),
  (168, 0xc080c0060080000, 0x4800000000000),
  (171, 0x41800000, 0x800a000000000000),
  (64, 0x8000c008c00000088000000, 0x840000000000),
  (97, 0x14000000000000019c000000000, 0x0),
  (110, 0x600, 0x400000000000000000000000008000b00000000),
  (119, 0x204000000000204, 0x2000000002900),
  (152, 0x80008500000, 0x200400000000),
  (176, 0x100000000000e000d0ab870060c, 0xa020006080900),
  (187, 0xc800090088100000, 0x2000000200000000),
  (193, 0x48000d0008000000, 0x8008020201020000),
  (196, 0x100000000004e000d08f870060c, 0xa0000070a0900),
  (225, 0x66800900a8300600, 0x200000800),
  (235, 0x4800090088200000, 0x8008020200000000),
  (111, 0x3c001d0020000000, 0x1404000900),
  (104, 0x100000000000800190ae8380604, 0x8003107000909),
  (122, 0x600000006800600000000000000, 0x8000000000008000000000000),
  (121, 0x10051c00000, 0xc040000000000),
  (197, 0x900000000000800094000000000, 0x8000000000008000000000000),
  (209, 0x4000d0870280600, 0x200c000100000001),
  (185, 0x7000000070002000, 0x800),
  (245, 0x1400000011000400, 0x4020000000000000),
  (22, 0x600000000000680, 0x8000000000008000006080000),
  (175, 0xc000d0041000000, 0x2024400000000),
  (232, 0x8e000900f1c00600, 0x2000700000900),
  (84, 0xc000d0a71c00408, 0xa020400000900),
  (87, 0x800000000000800090a70800604, 0x80001060a0101),
  (105, 0x900000000000800094800000000, 0x8000000000000),
  (108, 0x14011c00000, 0x800000000),
  (158, 0x8080100f0d0000c, 0xd02000901),
  (157, 0x8000020280000, 0x240000000000000),
  (165, 0x8000d0041800604, 0x4400000a02000800),
  (191, 0x100000868f000f0000000, 0x480a000908),
  (200, 0x700070002000, 0x800),
  (204, 0xc20000000000000, 0x500000000000000000000000),
  (181, 0x100000c08090070980000, 0x20000080b020800),
  (19, 0x90868100604, 0x808000002000001),
  (12, 0x0, 0x60001),
  (13, 0x808000000000000, 0x201),
  (42, 0x94080000c, 0x800000000000000000000000080000000000),
  (43, 0x800600, 0x800000000000000000000008010000000000),
  (44, 0x140800000, 0x180000000000),
  (46, 0x2100600000680, 0x800000000000000008000000000000),
  (54, 0x80000000c, 0x80100000000),
  (41, 0x2000840840108, 0x800080000000401),
  (65, 0x0, 0x800000000000000804000000000000),
  (47, 0x2000940840108, 0x800080008020201),
  (67, 0x1006020600840000, 0x808080008000000),
  (18, 0xe00000000, 0x401),
  (76, 0x2000101040200, 0x9000000000001),
  (73, 0x80000000000000000000000000802000340840004, 0x8010000020401),
  (77, 0xa40080008, 0x50400000001),
  (80, 0x2080900840000, 0x400000000000000000000000800010200020001),
  (81, 0x2000900000400, 0x8000000000009),
  (85, 0x20082100000, 0x210000000000),
  (88, 0x60000000000, 0x9000010080000),
  (94, 0x1000040a40004, 0x8100000241),
  (93, 0xc2010200c0800000, 0x8000008000201),
  (95, 0x60041800300, 0xd000000080400),
  (96, 0x41800100, 0xc00000a080400),
  (99, 0xe0043004300, 0x4000400000000),
  (106, 0x20a8284020c, 0x10000000001),
  (112, 0x10000d0e00000, 0x8000000000000),
  (30, 0x8080c0000000308, 0x6010100001400),
  (26, 0x0, 0x10100000009),
  (29, 0x2020602c0800000, 0xc000008000201),
  (28, 0x800060042a4190c, 0x208000100000201),
  (50, 0x2060280000000, 0x80800000a000000),
  (89, 0x80800a40c0c, 0x100001200),
  (32, 0x60282000400, 0x10000000015),
  (25, 0x70000204, 0x800000000000001),
  (1, 0x800040000, 0x10008020001),
  (14, 0xa00000008, 0x800000000000000000008a0000),
  (37, 0xa08500818, 0x10000000004),
  (39, 0x8100808, 0x2002004),
  (40, 0xc00060ea8240d88, 0xa090043000205),
  (61, 0x90000180, 0x208000000000000),
  (71, 0x204000090040384, 0x8000000000000),
  (74, 0x90040004, 0x4400),
  (86, 0x80000000004184, 0x800000000000000),
  (5, 0xa000980000008, 0x10000000001),
  (15, 0x82000100040200, 0x10000000000000000000000000000000008000000220001),
  (4, 0x90040000, 0x4401),
  (56, 0x40ac82c0808, 0x10100000201),
  (9, 0x80808280200, 0x10100000001),
  (11, 0x90004384, 0x808000000000000),
  (20, 0x800000000000000e0298244384, 0x8000001020000),
  (0, 0x808040000, 0x10000820001),
  (2, 0x60ac8840908, 0x10000220201),
  (3, 0x60ac8a40d08, 0x80101000a0201),
  (6, 0x8000a40800008, 0x201)
]

private def stream7_0 : List Nat := [
  0x6aad59abb59bb68ed74ab7c18019b0d412e2d8034e1104d4768c887476001c0d073a877e2c352662162adb305e2d3d9788729f4641f611000e043240945ace9b3b6a67357f06000702d8ef03626c0ba40400384f8441360c74277d9fb42682ba400381c1156da7baf5d2e859fb41802d0b09344a830703e2e9000e05a03f404d8419fb6f6e0ff1b8d175d20cc1d8720e653cc180401854d7480000d852f0000bac132d95886b584dfa6106de8ed1d80070336c0480500ed57143636c4d82d515751acfc0d5d604d825a0c01576e5d98e120ae2384788c730cc119aba3fecbc44611bb6001c0cdb08612824e1c6ab781d700800783f05e19c2f86c1d0390774daedbae000e031602d06124a3561aa8119edbdab6554f01b5ee9c4083171ae27a512a4e1b000c969f4f40611ef0d950c4c0ea7c5abc2e00004807c658c315e310076bb05b2a8cf1ed19031061318f81e79ed85c304fa92c22af000087378119232,
  0x9c8595bc3726ecdd03280070336eccc666aaca62d44f27c4f30f16b0ca181660cc038e40871433ea194001c0384960660cc00152ea49118b4001c0c7baf382f0e9528b40aca81823d20d80c07389f39271372042dd1fb44f000e066d82d060d54fac39116ca62cb3a06cce4b216b038194b645d000e0401daec16a35950780fe204f9b455d316a0b9e98d454839cfb9c40857480070336da18606ab564b5b3f6d11adb396cc2b1680038105a0c0a81f389d20e354681232797480070339804003c178671602d06124a3554047c1e03f8818b47ce2733a76cce51f0007016ad952ca8f2bd845aff0e73881014e35d8b89e944a928f800325a7c8ea730080073d30c8308d53e044dab474001c080900f8cb030780fe204f9cf868b14d1d003c540930596182ecfda1b414740027c4e48f34757482d0600fadec5d06d0f11d23e0ca8e80046647c1cc2a1dba3a001c01643fc0b44423e0e6150edae9000e066dbae,
  0x2b199c7c0b916194003811988e9b0de06c1832730690e3162839d445cd4998d5b660d3d9794f07d4728c888198001c0cdba7cd55b1b626c0e859fb41684741a2072838ae83e23a000e04030080076229f3636c4d80a542767ed05d23976a40faad94f69e330003819b610c25049c388e9aaa3e01201c328cc5741f047d9912010a09d122be119a2b3f034d055db430dc7583280070336c01daeaf2d5705a32476a359504282e0c2334c60c13ccc681c92d3e8450cc000e066dae96aa19546daa08d82d9f81a030751a0ce40c0d0df096b019878b63980e61bedfc468ce1f03ddab708ca51faef0842115a065000e01c0cdb0cad555632ac161186602d0600fa495996538901b623c445b00a06f84911a45ab40ca001c0cdbc3c8ecec9db6aa5aeb606e0e01800e41170883c660426527a20d0371980026e009b32ac62d03627882c48b2b034b6d6b911198001c03818ce1fe2ed1168a1942115f98c0680c1ac,
  0x5141daab9709e171a90702d00dc20d5b988d3ca7b9c71e0243d17c9f35d8429de4661483280070336f10355c5e1941502c0c810c25049c383300400384e53b05d360640ba02593a780541016b2c81800c97b0c8001c0cdbac8d5404807bb14e8aba9605d82c2316501a0380c16ca7857c37c453b20ec6600070336d133556acd5eae8cc0c802403d3a2aed82af363c656cb09864000e040400384f4d8a702e808d3e9e351048e8da94cd3a4898003819b6331aa8646c782308362ab6d69b034f472ebda03f467edbdfe3706e289c390732e48991da3a29e598025d8350088320000720ee8dd2010a8ec000888cc0ee8da3a000e05d0b3f682d09a241c472001c0cdb64b4f9aa83205c132d9470c26bccf3b2aa3e190020954733a4ca0830c8001c03816c3781b0207a32818448cc000e066da3b6aad58138656af6206600900a01d1d53e00783db1b626c0554a5a8d67e0682bb418285b1cbde42a702652233,
  0x1e4a83a000700e066d94d6aa03c954816b4dfd620220e86619219a13e256a1ac10a81d0003819b62244454e6aa8a267be1a106169706b0acdd6701d30e8dd0210346e4594b002507c6c2bf0951d2399842217401d0003819b6bc102b556ad1f11d12a6b21e443b7f450160ea07425400277cf112a8e8003819b7371ad37faaed54b4e050c81d033a2ea5c2143a000700c90cd05812a8f4d50a14744a9833041d84a80030961c3b11d000700e066d80465ed559833146acce00e0d668cfd028792c26500789532489c003810560a06633f683005cbba4662105a9330ab6cbda794f198001c0a26008cbc66330198000a694c0228980038070336d98b5546accf06b344781e704db23286984a8974633bda6373692dc9a58cc000e0403008007562a2175054099b1b626c05299fb41685421a241c0f6196d33f50ae1601b83e2fa064118248d45440495d672ced9e1de08536a052b3708194003819b6d083e02b,
  0x7014fad935a478330cc000700e066d92a6aa0240397cab0af0150266c6d89b03a1472cfc0c01a0f81eda0c019ded082c057116dd5fab7407c0ddb920141456842c0a32a83c0a891a8e1b9621cf6f8de5bd92a000e04951986c609813b626c0754f09e20b04a8003819b64a9aab636c4d811c87c0f6650cc0007034f9ad0cca581402752d2553a43c8869dedcda4b72ab4d32975096f8d41bcb4fac24a80038070201197abda7ccc0283317d28d599b7301aec1b94ed80922c1b12a000e01c0d700f4cbd1ab306623300038070336db080566b851aab6066f5381302a19889ccc3506f21d1a7d616f8df91433f29a03c954816fed696202247d3aa9e9fb13e255172c10a81d0003811102243d4f23f531c1aa3e000e066dcdc682de5ceb556acd0ab0b57688fd5bf41c07d204a880f2548a00038144ccfda0b977480f9a914fab6d3ccc00070336da83796aad3eb0b7c6fc1d19fb41684e75a23f58380fa40951,
  0x33000044a3e9394b40680c07c0d63c9862b8088cc0007015bc258463a88d4024e625421e63d2d0681ac3b1dc254001c0cdb0e8d55f4cef99f344ed83e254001c0cdb6e6035aab7247c65558c8b06c1d00038070336daab566aed64328742540ac1419801201eac2bc2f809815363c136cb072286c502eadb6069e7362249dc34d244608d08058cd5c114520e04540899e9603280070336c3d87c44f5e514355a8383aad9cd816d3d97b30663004ea33f2bc6981b2580d142682d0a0c6100b600d019045fd3c74148d0489cd001370bed3551942cef3d49e314c3183e01383a77c117f482a3b8857948d049258000e05428570b014a0a1cd39a001c0b52c0f5e43255d3a400ccc479c1d42605a28000e066d9986aa89db1b5a8c2d8aadb6069e8a0131e23aa1582a96f80cd24cc0007028fda0b3f298cbd14330c12cc705333450001a141c6888fc00381008cbe1f330662cccea60a0c28a00007c0f73c513800,
  0x70336c2304b6aaba8ea171572f8d5e889a5af843587646276e1183e57a001c0a0568a255a1b4167e57cb083601e80cd688357a001c032a3be7351a8881134b5f086b45261abc4e5a7e7714c042068088af9dd9e406c092581066898389525ac21460001cc3b1f0258000e066d80f01ad54b0a980ed1c94b03673e04809d45a8e26d1480070336c22b5552c5c41b0673ba61c2980d9ce73400381254736b784b08c011151d44507cd0289c9388b81f06f3b24a80038168a015a1b4167e57cb083601f31d1d228000e01c0da64786600232f39acc0fda3568ae6da1ce668219d9f9872c203ce680093822044837a5b31e3cd419e41d806a9830c088e68007028999fb416876fe5c15129e044cc000700e066d92a6a1699aaa3c69e660e6c8246a7edf184512b39ac312a0012711f0881135a41f03545d4b4131513ba18e3c80f044610e6800700e066d80465ed54cc33046a7edcdb452e2d0c33b4130ecfc07961,
  0x7c26540600d2b915c11371000e042304b64a8aa733445e2fa44308910edcc0780d9e4dc84243c3eace84eb393488a80038070336d16d4e6ab4b03d07d7748d4ca0456e14b42a9876e6039b92af74a101da83e15b6cd850b715a000508a040480420370000e066d84408c12e732ea3a8d55a20790f4bc5f48866e603c0680e6e46554a0840811d5169e30c21bcee06da5c8c44e898348699b43b46ce394733074384b5168000ea1d8ed9dc080d100038070336c2335546a1e43d2b140a0d91d20301a210cab09000e066dc7901ed56679dc0687952c063308088ca88360e4b497a1c4469c8562f3000e043d0882a25354503e67e1da1dc2a85ad057480070336c298456aa8b55d0835b6001c03819b73a8fda356aaf8c4a845b0c5c560800700e066d8046aaaf54632ab4c7351a889a5b1e435ac199f394ee010084f24b303e518001c0cdb01e8a5aa961020cfd5db41136d0cf9b45582001c0b50518d3d46000,
  0xe066dd2d6aa2884b12a6e02844fa020808b8c128c32665806abd0000400d967518002c32935287c6d4836b0e7791700070336e78cef6aa27c06995254001c0cdb252d542247c008c255e929000e01c0cdbb4cbc1aa92a902661a837969f5851718c46a7ed60be313e25422ddf68b0eac3189686dfda0b7d67f3d4a68229e4285015530683b0eeb040c24a1232212522addda69252001c0cdb110225aad2d8741ad172db5e65a974a2e000e01c0804518e6db892a7748d4fd84d874115a28a212ca59a1d8606cd04eeca3994cfdf003ea605854a0fd1d885d82394254001c03819b61e83eb5546a650229cd52d0e81b0a19468041f39b000e01c0cdb518d543d07d46a650229cd8270e8510a1404a3000380702a321d0891448d4fd84512ca5a09bde3ec285a523a692a300004108187dcb800702bc5b809614427ec322e3041b0299873bcdcc1bb72766e3c003819b73704449c11359c32b5507c0de96cc7,
  0xa2e102332bd736000460a2a2ab6c002c16e2af5c7adb4028b17788a8214fc1bcac57a00263c9c06ee3c004f19de229b880008b10273201806228c14f0518b6c002bd612116201870a90341b9de5b6af40038070336cea3fe6ab5ec3519446f63d84800116240952f3000e066da016aa228c9810519048b39822b88b92c4371ca8890e12d5b6001c0cdb01a039aa9962ce0416080070336df084d6aa75022baa30461e0128c01a6595e80070336c2304b0895bdaa9d59ccae402026054d104508e4547c49486f0dc27d1a22d000e04201f6922d2a77b49454001c05693e2a50ed86e8a72c51b9ad7d20ded8129000e066dd4e6aa098151290560a0568448f801116a2a15a001c023c15ae5ca894f0222b40038070336c023556e22b5dd2353f61155e971a82e3df0ce46e60340737293a26c4e19602059c208403f02b4003819b6af5aabe109a144c39826e60340700f6e4cba4e89b13865a7928c1421055b2bd,
  0x69f262da5869df2f007abd0018130f834572001c03813f00fadfa2eb4cd0ccc341008cfd951612bebce4e00f06d45ceecca96a8de65bcb3f0001c03819b611825844adef6ab2bf5686d54b8804682cfcb095f01e0d9b8c0eb608dd1700070336c73355008cbd981f808c12c221db572764b888a0de1b83b234253198fc000654bce332bd3f0000a7951022398003807020a1168b164e788ea8450aa398208403f0802e323bbf42c4003811cc53da78106a33ade24f3040fe1b9b723d56e1a9b541cc001c0381008cbceabf8661101b980d01eb04ff3728cc274f52cdad839800381054098588410808a8fc5171322c4000b12a253c088b1000e040232f660e6c7337116331c43b3a06ece4fd3c7162001c0b7301eb05b93f3a26274499a4878ce59d0e6000e01b889040222a78245020a31f09672cc0d8ef4b530500c30ce6ad68dd1732e23e3947343798a871110b1162001c0cdb11c23daa9947380016daf3,
  0xe066db6166b5e513b9c6e33c5aab6066f815b9b4901e22abdb728892f28a3bf162010950425627e0000b245166609842009704fc0b2000e0594cf16e2108453733ecdc9140001216654f03408403c111dd52f2dcfc0007036d194b71084dce42372164000588b23c2754230b1000e066d82a04c7e1aab506f2d3eb0a2e164118258443a876cb887652914db8d99b680d1164ca164001c03819b677daa8b2008ca979d173e80d1144ca3ba8051bbff96b5ec2ac6f528cba1ba584444b5ca21c164001c0cdb2a2d5407b71b336d01a18c31ac92651dd98222abdd304b1398c4855b34dfd4a37d9ea2c9f00fda464b5ca21c164001c00e72409b5f40b2174884590007020f95c846096112b7a2e7eb5000234579a7d0485d27f40d83a4caa568b8003803beae40232a938bce8b8349948dce6ca3572001c0cdb572af5aa845736242da2ff3191bebdab9000ca6a0836946e6c003819b7371a8028b4cc91ce355,
  0x64f505aab442fb14e7788a1168ae3b885c30bf27907a07c100064d62d619aa39dc0361b5fb90b5a3524a1a2e000e01c0cdb11823847b276aa8aea0b442fb1922986f70e6497e4d607c7e0003800e8d80fc55e0f9665b1b64b2a0c4183663b257dd706e034b1c3a000a827e03da2b0f4ac41b0b19dee1c42cf2c4676d7e0763f0001c08b29de22845c773f20c0edafc0ec7e0003816e6061b915f89c0c45900011823847a2b0e81e958836162e1107a0b1221d0003816e6071b94f29162c4003810e87ce8a8980e8001c0b500e8d3dfd4efa252604883e06e8283a000702d8402b356c02b5ce33744e2c41602b04e2c8220460975bcea540008228fc090b327d0213452bed0d9fb4115a001c0b71254dcd58b72085450fc000703698591f8330242cc8043e8108afb4567ed0da08b200066278804114ca8951f8000e05a83793c2d3eb09f81648a01f090b336d100842af6a4c5900008a7e2ccdb40692d4ee9f8,
  0x3fc59daa34f6a6d455c8007033aacc0836753b99ca6d0000b209d9945e001c0b714513c6a0b296e6229b91f60620e0fc50e0088b8f0da605409826c5351c7e000381050100a79f504024e7922e00137302b252f8b2c455a3254064a53fb04c788fc00001201eac17c9875124ac97054098230743a88bc158283f08bacc8403b21bc374e2a568d00680c78e1d000381b54cfc0d0186828bda188f11d3bd1588b4da1e8fa34545e001c0cdba853e9aa8611148bcb5a2b106210064f245e001c0cdb0e8d5415ab957b5058607b4561e9588361633bdc20855673c81080cc465aced86646818c369840e8001c0d951653bc459f90620c0af9d90341baa130c000e066d87cb33655aa831060764af86e034aed5e80011e23aa0a2b4da1e8444f201b3bc45d121234401b8362be5966482d61ac30ed93957200158836162e1107a0b1229b4003800e80a0fc22eb32100ec86f0dd3891ba3401a031e3874000e01c0cdb,
  0x56514998db0d31cf38336da000470450540a702d503c31ed5c8ad3f0ae400028004c311515129f6001098d3266584381e788cb42ab0c000e00152b93c415697af572e0f6c2c9c618000fb02e5720011797c572a5946832063665178007020a000b0cb32101be88a728cbd984406da0c41c36e5720381319330e06c2ac563bd5ecb89f1b536859712086ee251121c25aae40008e11568caa4e602561a2b36e000e01c0d7952659994d8669e5eda8b6e024dfdb697904479ad23bd6a68ddaa30ca345701bb6d000e04a795169e085a8b7f0620e15cc0804d3aca501b028551ca000700e0445293b0c5edb70126da5e4f35a40c6d4e71354b4a7dc1b8873fcdfc003814029b62032f660df400380702114152b90640b8fb08a4dacbd98440a367f8183542ccd3da8b533d67bc2ab0c000e01c088f0647da8f2f5060d502a9663ded3da9b513ec001c03813c4fe02ab736e553cf508a4dacbc0700d660566204b8,
  0xc8d550912a13e5d542995060088a8991000e066d890320d551682a053534ea9d898e20c4382e064cea8ab396a8645a9c92ab60c1a79663200021cb0950a8b40222d000e01c0cdb0620bc1816645ed55a788a6a2ae695aec648bbd848260087583804f0dc188b616b2f80598480070336c30d84b38d55ff33a2dcce58480098e21c19d156a8d4ceb1d9b0cae4003819b6805aacc7106645b3b6845e001c0cdb3aad54135123a8d15a1b4167ee841422d0805f0fc309af6764edce60e12c4b603702c088ae22d000805944c7b0c0de4c1f8000e066d82c04e0adaad17a247e02134500857d9fb41686750eb82f060758b34cc0e013e7100d042055f996b3212d441990000a166f32405e0c2c7a88af6758eb84f3f0001c0cdb08a118fc3551208bc022b905809eccd1208505da2b43682cfca55950611aca629303f618c6cf310a634003814da229862b9b32db4f0da604d449d0b4567ed0da0ab900022818031,
  0x1e44422f32241c0038032033000a3511020cc7cec02c3300038108a33083991a2e8bc5089c1110ea431f7a375f4140cc00137000d1631e0880b18e86c0f81b95c45e001c083105e0c000c662cc63c11016040572761796cedb1b4b6b322001c05700fa1e8008041b504c1783045f1985098f47a0342a98720e001c038100346d010a187f0e91e8120a2154bcd7d30e0a2c4b7301c034c737234026449af75e81886d0007000a817029064004660da0608461b20010b3b0c7816198001c082e064004b346669e63da88169d820cc5d1a01ad5147b530aa7bc6d0001995c03d00156e0128dd1a52c0c04e29331e0341101651eeb62e0550ce7bea945609e18850acf76236883901498330000a212827a7652d4da048023fb320001c0a27738634c84f16e2229b9b72924c24c8a2d31a001c082f0600c4fa9666a8d3da8b533b07641357b3acc24002853aa0381328e3a8f8435bff45a001c0cdb9b80b015842,
  0x5e94c049101000e001502e0520063da3c08d5be951d80096e03706f100768b602202c034d23c7124ec480b126263746e8007000b01382b00241d1e92a8f28f03c07f3205a295004340644c3ccf0ea771178001122200680e340680003810620be0995f3e61d99fb453d2d05a1991000e04228019c8dce29b72b7c7b22d03106c4289f5ee4b25b08882202cb9cae02007c6c23019000011825ce61984a800081b5641c000760ea76cee030198001c035a0881e11e0ad000e01c0cdb15a1d1aa98da88add928444783327889e0fa27c8398f2540880b19132145917a0007c0dcae074000e01c0889c1acc91eb300aacbca8b970780f8f622f000e01c0a351130ea968513aea29a000467f0fcc8000700e041502e0520c99484587a8d4ec030b70599aa34f6a6d44950007000b01382b32236a8ba3dbaa26895107000144269e91b40006602c04e0ac6d0a21370ea431e9198001c01070028d4c584500904c6d0da,
  0x34408849bf26011c4d10009b80a4145b4013379fd3af6e34bd7f88646b2196e93d21f4016a8c418495d6d06604acacda000702dce29b72340cae398fe32019c362862fc048111a27e424e38cbe320000012f67888d4da190bd86888541e9fe34c8a9bb55c458c80002865056aa350015d6f15ec45e001c0b68026d9e4d14dbd86d08511f97a4908b1046446d0004508006d0000660d45e9430123400022582202c008d144e7e45ea38c8597f788335ec320001c0bc0b737d01b2ff41f7c10584f90c2446eb5069f07880c5304a6155a86c044b30808009b95b61480102c4f4879b4202000eb2870d407d448dd000e01c0cdb15b51192b5500e8bc6e9014791eec487f0f020417a3d3401142a9902de099b99ec6e42b4003807028d66f1a0008931a002667f0f6659a00006823cd789c87703aa4c000e042304bade0049552a2e2011f4d2d6e6034071a010cdc8b629489a1bc180123145e8ce37a0ccde4ee06d,
  0x6aa1b83796c018034d11b1872768da6232b8ca0108229606880003606e5964d82d55c6d0000310600bcafb288cc239ec5472fa06cd8800702554a99d53a8cfc1bb41686d16e7d126a0fe9a79a2000e00220da6b41ec3e0786555400480420211564db7be20d8214ab41e82ef848609e245011a28f529a298252086b195b180d438ad31b10dab318d8e1202001c0cdb8d8b61aaa4c2146e0d8941362000da2ff4ae1b433acc0440581049056068812dfdadc688003809b823400a451151b126257215788dd2b01a608a7ea57000e066da5a4b2d54860c636295c00116234969260003bb698298616577d639c18368002b8b2450a4041883055c40400101320680ee1e95141a830bd15947963882d06d70c8080090c13c462871ba0800fb285948d6299a0000e05a834f75e6bc46a0f5fe13ee999036819c36286024688d00660372401123555c0da1a20b5ad078c800005b1c5542b410a8d40007c6566bc1297e,
  0x6cca22c82d550001c0b738a6dc9654924b2001c03819b8d7cbeb5e8a66adc208a6500b4185bd8b20d92b800700c9ea6a0d3b41ba989d81196550a0009b80c01882f00257cb32b13b204a0f86f0425b106800700e066d9d4742755aab3f682d0cd887c5621081b5de2a6048064e20de8340c8185905c43b8763b86c400381a74e1105a0f122808422b407c76cec86d6a0611a7a0d000e05a2a0f1162344851141a6b5a80426e6061a7b72ba06c4003810f01fcd1007ab0128ea3a167e061a0b4368b44a88bfa6f2de8d10000941de3c8cc362ffe725993b807124d6c094001c0cdb6be5f698b556bd14c3706f3625b2cc80c4981281b15d0432c1fd1f93e88284884a000e01c0cdb2bf6f594b55034dc82517058edd0473f6428d3da804a0000b711dbd06c9300038005e0c01895f034b1c4708f4286c400381345398950778f21d8ea3a13aaffcedb3f07cd05a1b45b9f449a809069e6bcd1000700e066da48,
  0x6e57bae816c040adc0038070209c01107b4c1a833d7b2dedce29b723dc0d8215ee2d80800e9b075f224a887f48c21638b0056a001c0d503c21e03fa14872a9db9b496e4d2e211ec69adea403793d80026e0022e25bc3616c040fe9d7d1754e0001783106053ecb020428000048072f86c4003819b612f058466aa010d11b11641ec3e2b1428108039716504a816a5954e22d07ab304538837d3111880842aa83b0769a86210ccd3d714e3bfa04aa4d6a278354e09a20017881f03f06d248ad4395680480a5fd4b494eb50c6550001c03819b6c9daaa57428445c2b84714724dc2b3704304850215bd38a3c86f4c2850005495b04292b80070003629ce2a901bc3bc7919916a232492144312346c3868500038041a01d560b20600c41795f5627640d08f0dd51c59000872ac41b214116e12130b2030244d30b2000e04f951741e2450a0007004a90a2a84ae0c10682f8047651b86e41a0012cd9935aac44508b,
  0x3398b786cbfc5b04382253c860003809bcbb0ba35a10d4bc33bfe7800b4185f83d8001c0381002754f13f808a156bc00448a5bd9708a6b41341107c57f34994ac912c901098931224dc1c040516abca7cd724767d0c3d31db4a10f12b25600004dfb6021065daaf1f135d8793726e001c0991369540f0c7b0f0d42cab4f75e6440038070336c2204b08d5bdaa9715d8754020cc70ebecda0007000a63daf908d5bcea80405c0c8b2991000e041602b04e41c809a23627b0be28d6541fd5a878322116cccde368da00b3679c4adcee0760e14c4808000ea19a989e50e0adc004dc0025ac331dc3b41da988702d8034111b42ba6d00002f0620c0c880100e57e335310245e4310632d8f604708f55c644002968b44f973ad9222ad40038100800a6f0452e27b15aa14872ca62d0362144315b87b0f0b55b9c536e57b8b602003a6c0a8c788e37bcf60009b800a720550a8968b60208686bd6a80070200953b73,
  0x79c114b64b97fe7a97606355d2bc84000700080021199bcbb0ba35a09a1f2a92a610c464003819b611594a8f6aa1f02a35a2d846400380002754f13f808a156bc0042df4bdad04d1141f1222c96522590988c3d8102c029d934b7c8d91937242085a5d210001c04dcab800942a00aa25bde249a6b4b7c3e11b3d9362fda400836010f25d5ae474858c9a087b00014727896e8091d1933f50f0009b822c11016012081602dc969354a3dc23d8001c03819b611025846adf5e593b552e2bb0ea9d8008635c382e0de646a95f82d95e020022650f6c3db0931a001c01b40024acf62188ad54909d78996fec3586879c2302296c7fe7725caec3b018c18caf55c4ac004dc0fc01dc39a68ad5343e0456b461e73067430001c00043d954909d78118cb8112189bc5d0269ec000e002a845004914b788a6b41343e4d2592ca5200311264dd0c0000fc7b022a186b41ec3e2c957eca643dfe0d40c54e9ed05a7b0004dc,
  0x18e00270b900c242e804fe192309279b900055a711550821bcec909000e06d533f034d05a18c78f6e1158a0f06c82e07891a8e31c003816a0d3c63bfa0f0d16890c7000e1558b8218e426808c7000e01c08900f87d1a287e686d059f9550516270c1ab11446400380012010a5285c16ea069b273c278809028b135e02adea65d4be72477044229ad5210f823194ac92321001c29d5162166c0d30004ddd48852320008cb5aae01ec3e3295920d8bd82837234c3f4871047f469800040fe8a7c71bc4f0e9798543013c1132e372000dc84d8f34bc459ec4304288b503a0434c698005b0b78a1a1800011409590484a2c1f0969b0826cb9ec001370230458f677965d799b014c04804c0a78c1f29d412210dc8001b441ceeca3bcd7d029c18be05ec004dc00539a723c30a819c1f16c3be0801414f232001c03819b6d001335567ec9c03991051626f512b31a420170322c64650c17b5f684ebc4cb7f61ac3408c,
  0xc057b08591d2869fc5700008210015bdc898558c3cb1018340a1dec2144567fd001964e0003819b6b65aa90b2313fcdd0c219694c6800090cf28ee04019c0000501b0245e430945080855ff201560ab846067788f48114d759ce309913824618e9352415d67d6eb8b39633868281014001959dc119218a28007021f047c391206e4fa35a080d0c3f1f8794d06bdb5467e765a9929ab6510a2b4f71631c003819b612c2235518f3981ab440516254711935a22845c776500f8201e30df4c4461ec40406c42b2b5681840616b06a000d3156252030a21439c2184ee4aca94978851ec001526b510b2520003e08f872240ea0403f04a445119000e04aab3f06ad063db433726b55888b06c83c8ca0b1220d4003810f8240fa345372001c0b5069efe9d79190680d41b202872ac64e03500103aef153a8e0488c800700e066d8076aa95c8c8c7051624d5b8470b1dcdcb68018d9c84ce29940683797058f1e446531,
  0x4ae2c83f87809412800380164e14d5b845661f15891139358e8038218242810a189c51e437a61164001c09b16551ec3c350b2ad3dd78ae000024021919bcc9305d711b4d6996d700f61f01283507c0b41815204570d1a83611922ef9835000e066dc880035e544151328369952ae6ad7d01135806c0c57fb5abe013cd0350320d3d661850da0d4003819b634c0535508c114d8bf82f8a34c3d890a91e5659e30f81041bb5a2d80880b15c014001429d53a80d4d897c51a0a2c48c75966b44508b8ee028570122f218467041080340ee1439632b2a55ec214028003819b6ca157b550ce06cb80ce0013705700134c10494b2828619d702d12162b8003819b7370156050ca00c008072aac94ab3560e8114140226b1609971a818e102588760fc6b6989ec15c00026a8e0142b9ff041080f70ab1e389803036979270184050000ce1a89c0ce402ac15759204535c1b13224677a9352415c3f6cf8a7177681c6916,
  0xf61f194ac90622c825327bfc84ea95ea48a232bc32e404088429370940001b0bd0941280007e10521cfe8b20002ca3c8d348efcd5788b094128003dcbc40b41f602bae42c8c11f246c84698001fe3faaa0bd00000af332d2083f812b182a42f47104a164f72f10de5b123c881111b97dc5900011afe90a8dc7b89945e800094f701f02dbae47c91a7963ac785e8b200135ca7923b3ee182500020e0d4228463622b8c88040951ec3c02f6b4a9c1a8000041286d35abcccb43d87cb6e41012ac90620d98c152be37c107a0b5fe2464304f6561a8590d39f4b32fd8544311b08511736a128000e1040c64c20541a60026e07eab808abcacc9b18142a10130ab0d96d8e8d95c8590000048515396fb6f0e63c854bcd39c7f104496c607084a000e041a8ae09782c2204a3224a9968b28f61e1a859569eebc1a8003450bd0687b0f8bf1589ad05a0c1260361165b105a0f0de2469889355095c590b2000e0003b27,
  0x3ae13c65000bcccb58b1041c4c7c9c000af0134eb937000374279d73b81a88b80055cca42002d07d716460dc000e003d9d85f37a8279d709abee3ba450cebf5e004005b7e06500070012c2260b008311939b400e310003811b84aa730c422e328b33283b2d3c4508e0f61b9a89ada570e55c8c4000e066d9100800b41f1636aab4accaa6918428859431fe71ce482102c324651c49c230833256194002a48c321445c00031b326b445328bc430c88943252310002534b430c62129186001c00079bce10d5a571151ddc2e182521f06e111652d117e11007c45c7f80c1b8000e4d002164a4003819b6e41aa90b36c6e1270c222e0026e08a652aca714dd93e194228850de8d90108c1fe000201dbc2cbf03b0dc000e01c0cdb08a118d8b550945f1659870f90e4484790a8d68fa04006339cb887e91c0880b2fb06e570250000080082516f2e21b27382029e10016c7187258e495fe8b523c85e01094001c035a,
  0xf8910093290fc84c460350800e0a7a09516082cbcd806a001c03a95f42165d8351ce3dc78020a4a53e388350013726c002bf6a2d205c222651c891bb4b842c1a8007000281a828b12128621b1194b18639376b41f03d9ad1171dd96afb256ab86e030404bbc46486014000a283106c30c95de225600088943252514003807e64de4bbfe092854114d75f648dc359f1fb0d1c70c35b2474854fd2560009c12b18e4441892992250cd68c70015256c90b270001c0938080599a7b5118e6b55708a18e0003e09018f448eb07e6a6f29aa0c7001245949ad11422e3baae05b1c5ee1632715e03a9dc2700026e4de65a0109c1fd5de8084888ca621c27102102c6909c00010b70ee220e564244100163484e0003819b7370be32a3b17aaa6b556ace1dabb58aa548495d788f2f380916d2d818c958007000126f1756484ddad0790f63286e03606245d942c98e2f7016dd71d2490739380fc20a3ba7348a9d8981d6,
  0x2ce20a3b81548b1e43617e194001c05ea5d96d55808603cabc65000700e066d80900e6c40e35564f17cbac972d895c0706f18876524c3018e001c0cdb06ad543e090b32d68184de0080380696c18e32957a0110e0d40008a612328000073623122f86f3e031c00380918ca463b275d801c1a83500009a298c41983286397d65a1fa891fd4181ec462ae060105ee5c418e0023c8750ecffcee2ae060330003819b73723d8c7096112b792a6e6d554a00d2fadc8180412d83fcb006f420048eb08c300186983010da328003819b76ad96ab16aa1d8022ff8f831c0000900e5f62f8cc188001c03819b60a8192ec3b0d559380706a1f2d835a6753799c80d2d65b03184a000ca6fc03055c2283db0906a001c03812100281502964f7aa3d8073220d41902e2c6d3da884a5d8762dc3536a81f03db2955d7e01800a00011594a8f0f81564eb543ded4c25000700028ea9e231a1142ad787f091672004114d682694a
]

private def stream7_1 : List Nat := [
  0xd80021ad1baa31c431448b152bc1056c0d8001c03819b6d401482805e2b9aab4f923248023af35eca56488d0fe8097cc8704c0da29aaf8e378a47df2094001c038106ad401482805ed3e48c92094024039b10300719397592e95c1300ec43388af8c40de44571835000e00253af35e0997d5200febb2a80860ef5482500020f14d9684a0082b82212a0940026f56f1b41280038070212a3d835063246490c71941b1761d83b57e0372cb8823700206a6805d19f8350000eaf103e06d14eeb8cc1b84908446315c1b07fb2d0fc20a3b9a6a5e0486817a222440335023b84fc27ae63ac19c360000800b49c4de9244448800da0538885df90d91e5732ca27e1b0000e9008008b40ff65a1f8414774e69de978ef260a18840000ec134eb8ff000e066dacb592d54021172d0370003819b649425d6f088cdab2c536aa011f512a9cccd4bea5924839c3f0828ef4ccd32731de33000380194ca01303609714d5795b,
  0x164001c0cdb23842daa9b3378314570007001b193af9bd47882ad2f1142bacc8407e68040f08655e1b0002cb592010574b80802c85700053a54643aaf03c2b8000268a6a3a3cd2f11422e3baaf97162cac80d8973024c07c80eca41003635e5500981292179c2006c000e041482851b698f080404c52a2990767ea39a0c79b7c1ada18367fe6e6d395455e04c094b8bce128003807020d42304536212a3d86c15cc9ef50c40f9664188302ccd3da88c7114fcd0081e10eabc1a80070144d7ab540aad4cf78c7000ca565831925106da8b28e2fcd0081e90eabc62000bff8005900004d14c5707c121666890300fcabd9688a8f34bc57000652b2c18836009249648b255ecb6f14718f3808570da17a34c570009b9168014e6216304605efbdc728b902015c001c03819b60a8192f96aaca43e08f3ecd69a717169a7ac3649d6a8d4eadb4fb1410238c350d8001c0b40af2cfc3603006762ad834fa34d45aa353,
  0x4ba6fc6786c0004348f11ba062e40038121647400d03a0846c668d41ac6dcdfb681da2f9b3a7c4fb4885c8b20002b824cd04b8b7ca406c000504a025b092001c03810811c402dc6752b2565c8710b484465fb5f52ea5d8f7a5286c9d035000e0456901014dcda4b726960d424a2d50a7540200e01a0a81328e2b2751f083e09a128039b103117ed51090500280038055eca0408828ee12d2284a000e01c084608a6c42547b0d80a97cb273c4154f554f1142c83e0496b47b5d486298f385b3b68092001c08406e6ca06237208e1266388310ec94ea9e2674abc2ab3903d53e5a0490007fd4eb5401cd4dccd5b69e31000381592b2c020b23daea43506210b67adc2421192ec738c49717edeb8f727486c59000b1a53c322af0400780c8c4bf726a5a48d1957e53025b196310003819b642c8eb55a086ec648ca000e0476b686cf4890b8f318800023840b0053d4e82010cf126c0ae55f8080c9a793496d300cb,
  0x49511a2125a2e40038070336c14589688100f19dc6aa2b85906f0db0e45c9ad2e022e3b810594922bbbbc287788618b2000e04334ca9c6d9db40be000e066dc396e603e29d794b2d55ab42e6e4628411078eed5c2401065c0a0f1c900dabd05c80015c2e4365aba5acb44545335a2b800381080d105908a9246b5b9373172001c084409601696d2a9a2fa67307e10421db980f548dc9da1252489dd398ef164000573442334b69508715c001c086cb56d7d78b2d6bc2403e08a8a67ded60933427c99cb3a15c0003406b7fef8f01d300d8001c0cdb3ab53aac1e26aa118228553c20a2c4deaa5e2281ab280d8dcc07b725607a85f329596012c694f53a082dc59e10b3623908c55eb3d200190d469c575fb9772e85c8b29b21241a80015d5e8248ae000e043e0c498e20d9d1a36722f800380af0fe00096fb1a011ad04d29e3994e87c4880441008510cca66c2134802303632bbf72ea5d83d1722c824e02,
  0x50e32800004597518590c4a5e6b63c86795803d2cacd1043100008b8ee310023c30d47703b4b165b4c62988c40571ef10c3bd850c62000172d10022593b8c58f1b2d9621b46cd31622232e3de21877b0a18c40001d6650be06cf22e3a02172001c088a9246b5b9373164001c03817ea11025846adf398020be16441c57350188d3c678ca75e8deda1af5622341b2b301e330f1b2d3bc9605cbe01fa86d1112f15c00034578198770660000ff270d7aeaa5623c67800701370366053c74b59686f11c22a29d3146e1feda1ad188001c03819b71ec570ca188d54340763b8331b980f01adc9edab348c235d7af40201bcb98ae000e027281096cebd234980f86bd58bd2bc4330e338b28294c6600028958d29941198001c0381af2ca902d2a9a28211ee057ea2103406b4069199d03667257ddb3c70323280038070278d6552d0df14e98880118acd1b8c46740d99cab178e1e4fd0c40007792c0b97c0e387e8c4,
  0x68198003819b6caa96355008308228757861aa9788b41e32adb9ee6b4d28b7b49184002f103694677505df61237a6a38ca000c90610757861aa9788bb36bfef10363ba32827dec286505298c2000008b55f6bd232800381184008b4b5a1b41f03d9e3bcccb481c5304ac58620e26f4045bca8ab0253438486a5e236e7036208f1af5bb91d2308003faba6bfc620000d55ede1d2f78822e4c2ff0f81da589e3bcccb5ecd312060944632b172a1d135cdb220d8823c6638ee4920c2000e041a3503bad3d17cbd7ccf805c80070336c14589080f7296355b3219822875652b2de1de20094bf0122611442c8c502364308db813024548078115bd894a086600139a52b5a0ea001c0cdb3a8d54623243308983d8b90cd7e9e01171ba1a8b51dc0201c1d7b000cc001c08ca0cc1d66506a6740d99cdc8300af8128842a48380887eba75d033000597518650120cc1d66506a3000da29dc870e2e45c800512770084b1,
  0x6c0de470a9000e04ea0c20cf5ec3552f094fcc45c530231dd00baf9af5f09193206d49a638fd1d86bd0ba1c1542a5120a719429c0038110d815b08041d4caaa33602fe0a05e8221f0752d0383a503305384d19ccad4638d22c30ef614314e001c0cdb7a506daab8c252c88a090a4aa3380057719c50ca0b8d4a6458660009b809a298061cc0a1952ff04b5e2704a624e3f8821054f4328002883b6ca03a8041141ec47076a5ed694a4ac17d14c1bd2b35b31c6100070336c3c07fb131ec40b556b477da834f15a114b88679c803ca880439a2b4003819b62b5aa9710d419c6116fa5a03ca88044522b40038115d5e4350670e830aae0ada554b64e38f0ec0dcd79e54082799f58667a2559d9a5672570ad80f0373945680075effe959af71e3080057965076c328be04c1d04f89e0ed6b295a94a5a0de63c531146a8570007020f8570663be41c6107f8f61e24e350b58d69a789f3346bc021cda5433ecccca,
  0x45e1094481014e000330449cd37c020a7152ac41b0421542c92caca6506b6f103e11682d59a0f122045011af1082b4571dc6001bc36d770cc002cc87f20e1b83b8619c62cabb80c568cb00dbe20da2baba4518cb0008110326a2f1918ae000394928ae01688d10c5b38a2c07e9447102b8000e524a39d0e45b2664c07ea83509588688c97162b80014328294c568000ec1dcee0aa000e04dcc91686109a095f67e2a400381a548169686b0ec770212b12be1e59fb45682d0c53800700e066daf0654d5402169510d686d03e0f81ed6545304a311bd0116f25e0a904f90c108465cdb9c6b033000700e066d83504cd541506614e11025846ade76d941713a80103b0be52914df488e0f6ffc45237958e1c1bcc735a1fc5747b69ed401a800700e066d8ada58d54538450ea2a433d7b48a12845c534025bcc3d7c78563c1b17b1cc0a053800703698140e6008cbcc14ce596cc00907c121101ad201afe228ae52f,
  0x1b14d680a7000e05941af07c045e2961686cfda08a50001b83bd310dc001c0baf11cca1bd01107cde4b0dbf67ed0da0876000e069552d1101d8551db0840f8afbc567ed0da0866000e01c0cdb0ccd54230453c369a9632a0ea01035067af691445aff41e2966000f0225bcc284f09e000428a506c109059dd834244298a3657062398a5000e066db9a652d55a558f2ded245280006c109801dd0a628c0038070336cea9d46aa1983504b0ce8f122b2aaf622c022ffb06214518a59c00940f9b075e29df980f99f5ddec870044b40330007020f8010a715a1dadf4cf6e4dcc538007b32f83828714f6d0538000848bd8007015a000a194115a934850a5000e01ad35bb1e13c26bc87b292053bf3af803c0882206c108c29dd416cad2c41e04b1cd680fe1ae378820ae6b828c529058e8f75aebe544849c96b20146000573e524e4ec9ca7a15c0009192423e9e98693b15c0005383e97cca65edd417373453800,
  0xd613518845000e043a55c014d8402b6006a09c1582c20e13c3c07f6b412ed31e10d41983619808ad42bdb4f3346beda03500137e7304508a001c080439a2a43657b35ede808b792c27cd9fb45682d0c360000ed4ac440a5114ffc3406c35403c53a980da1b00001102151d4c32b0daf616706c000e066d86a0c2d54ee96e6ceda03500070336e96b550d01ac55066330d41a78a32d25a97486c01e0966786e0cc001c03819b6ba4031ae360f8daa80f0d961a6783707c254f2a586104b49a132a648947c06c000e066d84608ad86b43552df399b03738a603cefb723605443539a13c27c1f0a3146001c0cdb008735aa86e99e03d149616f4cfdbcb41a22d0da28aa000e046d06653077007842792618af83767e795a0a58686d15840f02694c8370007027ed7534508ad0e7234101ecfcb094d008198003800dc11ab784b3aa752730040cc2a43b237110294453ff0d14c4378a7354042744fa656f6025800,
  0x9904288a88c0c46c9322402802913d834000114010660461ac308342fa09229e2a2a20f81840f95b2a29782300008cbe8681b54bd2b94311612e3bde8214945280c9046001c0023c54b1c2788f084bf811800007699f21e706389a1c97d0a31e52bd2fbc6444a1a5021430060a5f3941c0104e20cc001c0d7008b699f21e706c0c713416c5a5f4100518f33892bdee0e0445a510ea5c941a4a18214114000450cc1acbe8248a78a8a883e061270f1cc09441140004f2fa1a1ffdd155f6a01f06600009011c53c54546ce83e0615cc27800068116ae07f6b495c2582303f89c2280070336ea3b5528cb517290a0960002284b08a001c086b0c25f41262a29a5442133f07c0c1a09ddb980d01a000096008be86809affd2b98c09e220d808ca8e8d00b8532d612c004dc00407d5d9465cb5308504f000e01c0d7004808c035798d4534a8ac70560c19f83e11c8e5a0cea08d0b42580011228ae8cf611408cbe868,
  0x6cad89b014b05409822a39046001c03819b6191aa86506a018040035795c63b32798782c1502601208c2282b0505f63c80aae0b6e3db972cf6363302032c028000bda5e22c4547755e0f8204390141ac26a5709650ef45ad2143252880a00002a97a420921452b9430976b6f40c9214944050007ff2b9809b01220800fa4053214c248000498a8a884008a001c097d8f34bc4588a8eeabc1f3dc0810e52100a4ae50c1a3736e41140b8499c27802980a00054b0fd2f08b775c908508a0026e01703e02270cfb0c414e361e80920016f54a2140d0003810a200ade00a6940b5a49e02b286254853040428d94a8481894a0cc4093404688d63980280003401405c0fdb603a611c886295002800045ab8158015ba014bff129b0b762f5ee3c4955774a0a183084288a862a952a2eb91f246c8405000700e041061fa5ead84299b118ed9b4367bae48182b061ec114000022fa63131bc41c0adaeeb1a04086070ca7,
  0x69f56c25800700e0697ac2460141b984e310dc9bd5096f212c0038006a024a5360abcd8db2cf433cd983d049000e059f818682d0a8405c0b541cc23796f40d40038102ed8db13602960a8135d6294cfda0b4247f4203e0720e61702d233a0e8c25008502e001c0ce902f8183d3666cad89b014b04c5291fb3fab205c0038070336c1183533cd5613b60abcd95b307902e0a41714e69e081a898f744215a5d3869205c0038002e092c419f10c126840720b48c00b800049898a8830048001c00517e812c13b6f02e67c4304f02e000126262a20ec25800702130348600055e42596e06a215b401784e54119b670618540b8007021c82f4093a60cc2880070213d2104eb64905a83796f8d3dbd84f0008c02ccdf0aa1514a50d8ea0f0278000981242580005409aeb0350493e0438860934203905a4600d4003819b61a4303552dcda1b3c09a0c8c02d049000e04a695167e0f9a0c586840d400381ae1755b34f8,
  0x6c00c81755e2c6d95b35700f301678aa604134c0c80010c21e77849000e05a534b744d32adbab69e0eca7823000e01c0cdb03e52ca535501281c0907910d3b0c936a03357caa367032001c0cdb05c0c9b0355abcd95b307932807d9fb41748d4aadb4f2cc58c18349756d2da601f000e055115e12ad3d53351692e89a581f000e05b1a27739185b155b6c0d3c0494f076ba23685e02e000a523f67f56404800702cd99b808000e040480500e0201502600d6200bcf49ee1e9b323f6cb565b133f6c05280300070336db1b556c4d80a533f682d091f9d00f817d5d0170014d8a5b60abcd8db2e066cc1e8040007001259382600c001c000601000c0bb270540980f8496855659f94a6c1579b1cf404600a7b802000e04e805ca0ed41bcb4f6f7515be01f000e01c0b420055659f94a04867c430870961782fd0c05f1aca618f03e210bb98e0a4da283367004001a104bab219c2d33f8dd4301883005e7c0a6352,
  0x14428501023000e04b20362b50559cb3c67608000380702d29b93496e86a5ba81d000e040b9d30be171628190001782dac502e001c03819b60a814cf43f8d568d02e13826cc7a0001a0c0b13a669f56c0480070336c0335503205cc5820012d82af3656cc1e43d19403a08da7b516a4e92acb3f8d734e77b73692dc9a5ba200c001c094c29ecfc1802d682eada105a3a008c003816a0de41434f03aded9fb7c682d08e805f0b8b140e800700e066d84c29ae85aa89512e8e817b7303adc8c7a1142522c1b01d000e040494a0f2cfda0b423a017c2e1cf6a0de5a7b7b58adf00480070336da03f404e099aab3f6de12db055e6cad9ab807980b3c426023692124c94d36ea082b014f29cdc8180227565482d025514cb42a820000e05a837969e695bdb7c098001c02071121250334905008c2580070205dce2276a0de41459569e8e6b0b7cc52df80b800700e066d82c0540a5aa817316065a002367ed2424a07,
  0xb54060b28200c80003208d5de1702d5090c8001c0b6364cd882d85c6c07702940292728432000702d41a8d79014e8da905a5d6bbc46856000e01c0cdbc0cd5706856680fd01382667edbe8caec6c1579b2b660fa1301482ea342704d98f4000341d9625dad3c2cb517461400038070336c28b55098de9a7b796a3469a909c13742cc7a0001a0ee65aed0a0164b784c000191bc8280980beb08236f94f00e80e2c813000380702d028d2ec67e2704da000760c576a910e21a42ea343041383200070336c04817096d542789c13663c2900d0181782dcec30a73db505a0c357e833670ac00295a2cb101480038164c0742d85ca1074da155967e5782103193ae843e8403fe13c003819b6d3daab516a4bace7ba413826eac98f67e084b082b3a413435a2c096001c03816a0de41434fac2df00e82535c288258174588dec4017000e066e023142d4177b2405ed3c2f85c0b400dd098503012c0000eb7a08012800,
  0x700e05a03f404e09a9bb3f6debb1b055e6cad983e820099468170321368001d9665dad3c2cb51746080000290980800038070201c283636c4d800bb407e809ac633f2ae039fc82806aea6b003b6e458952b4f114d4576ba30b205c0038102e0b0150292b055c07035ac0dc8b102069e101a8bab6a473ce906802e001c0cdb6ead55bbcef0f8de1ad2b806a000b13a669f56c1000070205d9a079c1a1ee058200560a01ab4f6a2d49d19d28f205c00380562ab0100361620800038109caaa9c81964c0d82105c82b4219e0606760d59cba12a8100073ca0920d4003819b62304684e6aad240c44b696e78af1952acd30420417568281c04e000e04b11639f20801b085056138e91cf3a21a0270007021702d9cea1018031d46468138270000ac0183234f02e1940b80070213c4d88d0a4bbc2f05b0b4744c2b726e6194003819b6d41a8856648d55ab461694dc801b570f8d25ba4ef6ea1580040b0acd3c32028,
  0x2ab28415beb3a4bb83583c000e066d9d96aa1a6c309112f3b10500c13a63c270007020ec290949d8ce59db3ca0c17c2e05a30a1300005e76e0ec0038070336d9c02c054d55ab0083f9469abb3505c0c8c5820008cbeadb3069ecc5998092bd628090309d946c49033000e05d1b5239f42c34020000e01c0b407e80999fb6f3fd464ceb60136272af51b9dad9418033062058113662cc5703eb4f05cca1a885974605800380702cd30687903301412820ab6d3c1db3f024d04ce0351080b01501f9da81c06b8703e001c0cdb33a57b03355474d2406b4b31ed30423ab3380e19cbdf6760ec00381748d082e1d006a001c0cdb694dc9aab496e8649ba825000e05a96067495659f99d474dcda4b72696e8810000702d41bc828052a7da7d6105edf00c81900089dce3346b48b02f05d9cc074003807033df068200120d5a8379050d3eb0b7c03a094d70a20a4179db8090000d42789b0a4179db83500012c1a800,
  0x2588680480079eaae3c80e30e04000380020046bcd4601200a63beb8940584048652a0f8203e7410e3ad9b861322d45e0bb4ea0240032e8436a40b000702ce81b037672a4d04040bc279826d31126200d2009000c91130e68e204820208008a7049880b92812e583652e0180001102054802000700e066db386aad58043576b2cd401006008cbd9833166605c0e80903e059a802969e0ec0cb4004ccfcfe54d05e144e985c8de60434802000e05bc828c0a08192052ac2cbc0cb7c6600944a0a0666d24074ec013110d80120fa25d518190000667889e032001c08940993b1b3b6804a001c0cdb694dc812b55692dd0263756eef541000070205819835ab2cfc1e020ab6d3c1d95e0a412cce8919d8da19cb676770559e016000e066d8a2136278d8355a346500703609812c004dc6a4004103a35d60ac2d1615de0884e98f040001c0cdb694dc812b55692dd1bab777aa131a784b6a2675a91cf5d61381683c,
  0x6b4041a834f02c09a299a99c8fda3c85aac0dc8b28362b4ce40cb3b03a215d5046bdccc2591e53d2a60b932f5880959e86167d43c2101f04027995c3843e3f07ea724cc484080001f43a1333e01fa094000206163f49421f04000185a7825c0800003e8557697214227c524df2521a407c0038110c214ed83e3f410a159dc0b60740038070336ccbb550185c82a1db5de0f84cc2ca3016c211dc032001c0cdb02d561aab7301c0700f3729cf10c39857514058004e42c8fd9b956002c001c0cdb8f6d54139f38a6d14b7c790b40400b9db02c75d75b430b7564ee33f0616a80800070336c230546aaa60b902102e001c09db3aed0eacb3fb540c0169dc3ea16c4ac6902c001c03819b6205fb2a99f6c99aad600b6dcade84206c770ad046bdcf90b93430191aeacb3f020001c03819b7871b08059ccd55b0075088d6a038783f8b19952cb05409a250280567ec3f00900c62637810100cb8079878f2cb5df437,
  0x1aa0d40617637b2cc6345124a489872821fa0d4002b49fa0689e1c106a0000a814568050003819b73701d02ac0b14c0c01c6aa07ed51728601bc0f800700e066d87f0b8168010266ab3900cb738a60600e372b545cb0b073a901dd63d308d807cecb5069e0be610f21f23a29383300009ea591623470c178002144309e9ca04e001c0cdb07d7680e35556c70c8611a5a607c003816ccd92af360032076d5157654cfc0c02608cd067238441e169a29d7686064003807020a015d150fd445a002667e7f8d308703a001c088c11b45c0bdaa2aeca99f81804c119a0ce441e169a29d76860640038070336c1402b080d540b85c5fa76d9708a08c6ad6358b038078b9158c2a0dc0b800700e066d9d93e27c1aa8460aa0e163187c2a070b9017000e06c48780fed99ad364abcd80abdaa04ccfc0c3419c81680b3faa24d15a19d73d21180b000702de80bb793af445a1b4502c001c03819b73ddaad891021e03fcf8,
  0x560be498400290921124903e20013036bb475819b0165c18435af2866460e15dc86362c0800070216a723738a60600e37234c1f996ab60ee2157b83300007eac01f00076cec85c05e001c03819b73702441dc3924c202ad33cd540a01abd46983f53c8504880fa3b072ec87da1a6203d49b1622e40700f8003ad6cc9881f0001702d9dc028001c0cdba74d5413036b5604d2485b0b81bcee1db2e40c311ddebb204c0008011806507a0b5661f049833470bf4eb83ebb407cd6ce40d004c2d86f3b8c082101300004c1802d06b0c4ad32d0280bc09800703778aa953026de810b79074e14a21c8864320098003840e2190d51a93f4e40c1282451309bd0740f01d00096603009b85288e08098007022144b0800b40fc099c2541119972b4070109c14325c2cb4a09141aa2fc1e4fd726fc0608fd42cc413f0b3026000909221caa001e00072afc29103a0003489ecfd0700001802d2b50c5809c2028185d6433,
  0x1964356983500042c8e25249e31419800930d501eb532c556da7826000e01c0acb02c01f035ea0f8b35b301d6a8d91a9d5eab6d81a795803c61cd59626f0dc9bb37403a002732936b57b419079a3205800380702042b45646b57b4224070f067965b2a8940a0158167fd6a549a9503e16c1982606c792d15a01faf810c9821e2040003803f87f818880b80f42a924409a0cc00381af27c70280a0aa61db981e6e5688f503603e0002084002c1702d814b8007dd4d5205a154f6816000e04133e7b660640fb3a128ce4ce01f000e040cb2b404ce84033903e154c3d2f8fe2640f800032cb41b01b2c118a3581f00004c133e7b66059759d610013577a023fa1684c18765b14c0b0007020640b33a6726704a2021042017c016000e06ebb8671cd28168bc16ed25f5bee7d080904099032001c085509b6ccc39823cc3bdb983672cdc80b0003de7628c85505a7a80980000e0400b41d0321ec3e32959611809828,
  0x2508700d00003403c1f47e3f71291d0137d604c00568650a50ed89f9b13b663ddf608f80940fd4440680015d2c20480b000702cd400d790771be95b37c0a7a54c1e50a6efc112587c0a69820fd25148c0980059514cc385a3d2a60f2a587c03e07ed32020002ae0090200b0150298f604e9d32a00e112730090000582084002616c0d007c0d07612b295960c83794b2b0ea67380e018e1de3d216002300980070011e735646b57b4221da5f501df8d195f60b82a9ed034001c001300f81993c2588cca565d3ba360c80d14b2b0698075fc9f30a04292203a4da6b3000ee04c0038174e86c7d81d00011e735646b57b42201380e04c0001d3b27c4f80580aa0c96598702c01cac14b01c058003819b61702d81d6aa1102306f2e45c40e007c0d3e4b7b84b62228430855f8f283408c04c1e6d7a4306452c060352160cea5b0023a948648cd9f8074003819b7373033906ab5e4a1941291814050023847012a048,
  0x7c0b411c8a494b2a430630c4038f4a9930e56a2abd6026001d0953024048003816c2cd5b033777e04c15828054b2c194071071f443d156740dd0433913af1cd200f01e000fdc4a05cca149bfeb52a544b89506c07c1100fa5f68a064f00a961d46183064001c08400836cc1633a06cce4170971233b817000b9480850a0813227697c79a62f3c170007d6e39010a616a2dc50a6b410264160000540063f38f110104cada952a088150008947ec14b28526399ff5a98cca544f09506c07d60822b4479278063b0ea30c182a000e041f04072ef9ebcdb300407423b3a06cce5948234102704fcee1228084c8298f2929e78290014ba9805b052001c0b86baee3a3d8b81782a1a50b769261e3c81d12c2893581d000e0196a041d62453701d000a586d32a06c058088220775adf21e54b004c211dc0348858381d911700418107de04c003819b81f44f89eacc770e99f99e402850883608fbc558ac4cc0740012d,
  0x770110078130500ac07360abc0a80d81672e1042002d8fd11ed9be7baeed41b0b7840ca411a711e03dcb000100006d6581b000d9113b66054001c081b0821001682289420e6399c6ceda00d800700f9ed9dd776ae941b4201749c0780f72c00880002f5276a41883652b68a064c703f125c35a01fa06c0002a002b2c073c18722402032805ea4ed4a951140d80fda281931c0f193036608a55a186e4840d22201c001c08220821000708398e671b3b6801c001c08019d3128fddb37ce0b19d03667263848a021428215089d13203a314f00360380002f5276a41b295b450326382203e07a74c4a9da61ed047986efb0508220000a800a277820ca33328526ffad488a06ca56d140c04407c0f4d832ce3c4801b30452ad0c372420691102a000e05cb8403f2bcc1900002c105cbc9c88e7ec1482a00119ad4ced52a0880b0001b4a5995036024059b003104557809b6444ed98098009da2704f8886512227544a,
  0x70336c2e05a6aa61c0e45331f3e04f89c0469241980070336c3d08911010ebcd586ab3e0c7c538ae168edd7d3caa600382524247c9026943e3f0140007c03f07ea6600e001c03819b60f816a9601ed56450280077964e0891110ad8a18f0c64198ab191be00c0004300f5e674a9200788e7909c4921700a57d531251f00308aa3d14800300148a93c5e060001c0cdb0515e5493550f422041c2b31f3b02e02bafaa61f03031f80a00012123e9a5340ee056001c0048af2a4811d489d314f119872b53b42d09cafa9226a061028a664a451050001c03819b6110235416aa038aab3f030d04b785a3b675c1f3433726780da2b3f61f5a280e0001e8443c5036001c000e33c04c0b1db3ae0f81806001f2591580e000e066d85a0e6d56721720380580038102676c1785c0b4d427234f0395167689c026001c0cdb07c0c00a35501e8ac4408385463cc709b02b514098008c01f40780011eaf40700070000403971,
  0x16001c0bcc133151b98f46e4eed0b5274d42d00580070336c01daabbc54daab3f030ce5a0c576771e42d4b2afa7954c3430c2cf6a3be37e226e7c24a0c602d5d4e81280324cce00f42200d8257300800180001a02c3d08867c63c0382b016001c0cdb3f6a6daa891018810c7c13532771cc03501a001c0cdb062d5401aba01a1e8448881073e0c7cec8a60300ac570b52cabe9e553004c308250a68d04d89ea8a0801f5da78ab91a1942ab26f4df33f21f1ac01800700e066d823af265c19b559f12cabe9e5530078098610a65cb1180c31c2511a2028a826406800700e066d8431b4d540182832e0cc1c9dbafa7954c3e00a61841a98f0180347e18e2b515c1d372324dd1bb3780fa8044d4f81fa9c857a6c24c9d048ac706e00c0038012808d63cf800e0dc3e83a0004848f8e54ce0e4002fc06f0658d837000364800e34c40dc0038113827e4a2017c02662a3731e8079b9522a4eeee7c0b44d408c1a800,
  0x7021e844888a9114c02c570b55f4f2a980c202db08114b0d80c4863018e3c41c1360e7700d00b00011d64cef13d80ea3c18aad5547180c0001202201e9da01c9091f4d23f005c13062e3caab0a4743c58400b000224ee12043a880968b716c9bd12c5207c02c005b06e2014003819b6015aa80e52cca81b003016aea1c9b90625559f81868315da185a7c800c0038070210c6d00b0f4226d8366590d9229d5e8af3bdb005a11654cf2bed672cf59d80b000e040580d062554a9b3f030d062b85aafad0cdccf293203005800700caa1ccf203915e7785a116a61013cc04226f1199901a001c03819b62704f80b6aa556ef15367e0619cb418aecec2d57d3caa61a186167a6e5639927e2265643fd3fafb57783ebcad1a4a3147c036c720fd62e361a3b48a4a2ec5e53401600018d79b329242e014afa7954c4947c002c1f02d0611547a187
]

private def stream7 : List Nat :=
  List.flatten [stream7_0, stream7_1]

private def exports7 : List (Nat × (Nat × Nat)) := [
  (561, 0x2060290001000, 0x8000000000001),
  (549, 0x80a40024, 0x8),
  (569, 0x402000000000640, 0x20000000000000),
  (573, 0x2000040002400, 0x804000000800000),
  (550, 0x2000000000600, 0x9000000000000),
  (599, 0x80300000, 0x800000000003000008009),
  (879, 0x204000080040000, 0x4400000008000000),
  (918, 0x40000204, 0x80000000a000001),
  (553, 0x1043000080000400, 0x800000a000001),
  (754, 0x2000000000600, 0x8808000000000004),
  (880, 0x402000000000640, 0x8000000000000),
  (910, 0x40000000, 0xc04000001000000),
  (730, 0x1000040800000, 0x1808000000000000),
  (923, 0x2000000000600, 0x1008000000000000),
  (229, 0x82840204, 0x8),
  (551, 0x1403040000000600, 0x8000040000001),
  (557, 0x443000000440604, 0x10000018020800),
  (620, 0x202000040000604, 0x400000000000001),
  (217, 0x80088200000, 0x400200000000),
  (262, 0x88200000, 0x4002000000000000),
  (440, 0x80200000, 0x4000000000000000000408000000000000),
  (188, 0x800090000000000, 0x20000000009020000),
  (310, 0x480240440, 0x400200000000),
  (198, 0x41010041c00000, 0x800000000000000000000000000500000000),
  (73, 0x2000140c2244200, 0x2000100000000),
  (51, 0x40000000000000014200000140, 0x1020000),
  (68, 0x80040204, 0x8004401),
  (9, 0x800040000, 0x20001),
  (35, 0x80040204, 0x84400),
  (7, 0x8000000000000000000000000000000, 0x4000000000000000000000000000000),
  (72, 0x2000000000440, 0x4004000000000000),
  (34, 0x4000090040000, 0x4c00000000000000),
  (58, 0x680, 0x100800000000),
  (1, 0x100040000, 0x800020001),
  (3, 0x90040004, 0x88),
  (5, 0x480c0f00c0ac0604, 0x2000009000108),
  (22, 0x88000602800c0d08, 0x8000918020200),
  (38, 0x4180, 0x2000000000082000041020000),
  (55, 0x8000000000000000000002008, 0x880000000000082000000000000),
  (19, 0x490040000, 0x8800000000),
  (46, 0x20482840000, 0x800000000),
  (24, 0x10000000c0400f0b40c00, 0x202000000400000502000001),
  (30, 0xf8042800e00, 0x504008101),
  (37, 0x1000041800140, 0xc4008180000001),
  (8, 0x60000040c00, 0x2000900020001),
  (15, 0x1000042084e0088340e00, 0x800000109),
  (25, 0x8000000000000002c0000, 0x1000000000003400000000),
  (28, 0x10000000c0c00f0bc0c00, 0x202000000820000000000005),
  (40, 0x10000000e0d00c0ac0e00, 0x82000080b000001),
  (43, 0x10000000e0000f09c0000, 0x2000000400000000000000),
  (45, 0x10000080e0f00c0ac0600, 0x420000a0b000109),
  (17, 0x83c0808, 0x101),
  (49, 0x10030000c0000600, 0x80800000a000001),
  (33, 0x1000008080000f0e00400, 0xb000100),
  (41, 0x2000000000600, 0x80000000000000000000000000008000900000000),
  (0, 0x2060080240c00, 0x901020101),
  (14, 0x30000000, 0xa00000000000000),
  (21, 0x40200000400, 0x810800000200),
  (42, 0x201a000000000000, 0x100000000000b00002010),
  (47, 0x4100000284000030700000, 0x1400000000),
  (6, 0x100006001000080300000, 0x300000e000),
  (56, 0xe000000000000, 0x100000000000b00000005),
  (2, 0x2060088240d00, 0x901020201),
  (4, 0x2000000100640, 0xc000000020000),
  (10, 0x24f0088340f00, 0x804000b05020001)
]

private def stream8_0 : List Nat := [
  0x1bae354b8c88745846e0000ecd9529a5450d10034417720c760b19f0361d800230618015b92180ec091419b5082a193a8680d25098e86d034feca01120ea1d8002304020c819a003eab057185c76e87d0e21e0ec00117a30894c49b184150d078d0032899135340763fc0bcfeb1411312445108370134d13734ba144051300fa200fa03a056a7e2380a0000288844880a174fa00a00020d3494d6341ec450000881155200c646c62158803722240022f46051444a28478a9113a003708083b2034e6174fa3d738a7106e076000dc953c0e09a689b985182a03e0890a23277cb60898750acb003e1145844480045f0ccb603e4ce5b00043a2c02284498b1120011787d100c908c94528cc203d2c8392530dc25007494438b094f64640040e81c001178e67a0c50db80b4d81f03f8716107d0a783a4f668e0a80045e8c208252885066149fd43c871e80e62368020aa024d080d340004604cd6c04d41e4210744d,
  0x48d111d1a1d528a260909143878c448007203d4cfab203e03d8c0760008c1860761b88600291902500d599b55649ca1a2200e010d0f94c43c1a90e0e8210b302513d2d613809000034059898e820612819b822d03a000230080104a0108598134b62c13ea87c37870534878fd1c90788709e9d509c1a9a78181ba40dce8ef066048988e752ee346443a2c2048000322d8c683785c0e0a4d8dc143f4724178182624f46e9034f439d4bb8d1910e8b096c0008bc3506b3e6724fd14c590b7c1d03c3f28cd1b0bc2d8001182285480580d22754c500238323f25b04105c856b201783c1ba4c53c9400008bc2000763a7cc3eab21000e81e1787950cd6f96c0008c0780ef3ea0f50985c27885572a1642e50000230618c3402a86430dc8da85c0e0a691043043e8710f1190008c1b2a528211092a04150d0a6201fd3e8675593904e08783503233e8713c0dc54806dc631e1b800117c16210490382cc7180649e903,
  0x4ca0f1d18b10647d615b2354842053acc0ec001e502b28b0ec5880014f0f5e502b14e00117a306181110083214edc90c2000fb10d66aad39e0640c04e36e29c001526300ad578f314e00117a306189c1c82b2430c600600b210b302508927a4c42738a1624486e1f93a829c3fa3536e228448000f6b206e00045e8c18636936e8600c103568228fc8e7104ef5642aa05e2c4000a717460c450000660c8ed9d7824aa42e8890008bd182740d0b443491f65ec601eaa40f89c0842415987f09e9fb09cae1a78180ec001183646caa18208195a305c3403d63a9c1c824133e7f00f9fb1c4064002306182250c1085981340c83a07904c45444892451d18764ca7f815a313fa919e523e512244191881e61d058acf29ac618d87a0320021e1450ec0015919f4e01d8ce9f427a0c82e87f09c4c5a78192063718a318893121c687b5900640023043af450e3751b800117a306c8115142a43e689c3b03a8260f224889,
  0x3e63a42044508cd30219a005e0c14b29c62e47d113674420ac99c040a038d530180240011830c032860341100343d01602b25e1180022f61a595ac9c80ff0b4233342cc0bc1682e09c4f00c80045e8c1b23656b4104d007602413434069032d58a884b0a80c09590344a8980900004a0a93d876344b300c82001ec600c8004604209ca0e41e1d80022f4600055fb683a26883f8205a8c603a21d222871112f64430e40c80045e8c000946390a80ff03005e7f59a29c0f81fd699495a87d0d12140e80ad0990f2724991101009688481b562da0952e8b4178629a288b024000220453ecfd820b120160011830c05009221a180140a413012032015fb07636b05d8f8851450d15931801802c7cb695981289e96b09c0280022f460c301d2650790ad0c3a3888c8cb2aa40870d484201064b302520014ec4c9b2cd1a49345328930c2880022f190288c318210a214004171120011830c0821010c0762191244483a,
  0x602138972f70686740600045e8c186365698860028073e71141c3477ec1180cb1f6661f43e110668030170f910a014002300c6c058ba21444118002306181c03785c4308810fb5f4383a86f00d3f61d87c9fc4540e1be119078aca1a0850700011830c0708619284637c8a4253611f689c0f8f20700001c3346660f03e88525a5982703800012c2513d2d61384280045e9051a2d12b00f41c12d35f0dc1c0000861d9be12f0781d80022f08cfdd7186907a0e0ac12d6910dc3b00045ee7d92b49468b84ac03d86e4b42300045e8c009046082100fb1a06b41d80384d4a894a214293fad7d0e08505409c459d20d2a70e43330681283e8e687e8000a0364047e0fa26f0240011785409640c9601009c398e883411600117b643441d8100856687201f03409439a1f9330200d881b663e81440e0800d46fd3d0850001683431d6f89dc1a0850001118934c00a01c2e0e94408710fb5f08c00117a3001604802807,
  0x19c61c0900025c6641e00d0008bd181f2352ccd9900d0c07f8029fd6ac1788ba2644a520181f533afc00500045e11c2404b2e45d43a9f40560f1f68050008bd1830c8700290c01205209802840082d680380101a0318e1f537820034ad122a748a883d0401201819f00200117a30666cc8ff1fd01a52c1e02f33a0340022f4d81f03911c3a40402390301a0011806766a1190e21d01800117a308849492a4108527f50f21c018005a992c0d2b8c271d207a4b82399d06840e25b8e02e0040022f01a004348193a44502586a0700040022f002900a483c42e1b4fa19d0d40d01c38e0964c49ea166ba84c7100d53644dc50ba1146044400d0008bd18108398839078380008bd180675c67481e84b3e84203522839889c0c80045e8c0de00c0e0064318676027490084b400d058c86a018001178014dc5241e217720674fa1be86c0d03504e42ce38bb35d03812d099132623894db8a1742f0c08190008bce412c,
  0x5a80c8442bd114b081e3f48820ac050003323913c0e25ac1240f19e27ae25c525d6764105708a0008bd180545840f12e00f3fc0acfebca190294420c6312c8c43087548658603dd5ad0884400070c178332d72e02100022f0ecdc8f9be760e4c0cd92b7e85de162d703a03c3bb7964c03c0022f6e47cdfa0c818e3185295f6862184388c328654cb0840ec000cc8e41c4e413c3745ac0782499e37a07032a5570a150002300147c98fa1d8348701e03a4d4516173a30bcafcd43682a4180ed0730ee53d6a03277c028002bd014028000e41c5068cf1a67120bd198380008c0051fe3fa0e01e03a057104050006f46a8720e233a0bc191ab4661ddc49171d80401c00028a6982f42f01400117b546b409814abd014164fa8382b0748a886000a0c01792c8660140023070c178310662e01342a13b09c034250190780f5f92482bc8fdf98380008bccf0e203c6f43216f024cf45cac5318644c808f032000580d0,
  0xa80015e88a5842fc58bd805c0accd0e57d4081f908a0008c0cc8e41149e01021404cc2d09c1f7d61e491060114001181f211823d5e88b172390ce8320709e10a213214da1b99d84ba1805e0b4670d1468038000b08580b105c0acd5bea0e876ca987917200117b767de980a79522ea1cc26a6b5f44cd2e8b412c3819d0ab1620011783214e4d5f7a6034c5d4d584d4d60c4ec40d74618055afa1600001702b1ca4e81004a34229c002306cafa4511f483c8b01d1f9456e8d068a60648d8458ae34d03445800460024020f026a685d4a0778212904a3a4140ad0614514c001e33683b02880022f460009b9118236220fcbf584f0b50ec000e87d0b6a1c5d60e85f8494ce0c89a9a10a2079b411a5d423c002303acb50190c01107ad5e88c42884db410a7164cc2907950276c460005ac0e01d0bf116f60a2a6034c930fb88c0008c0171fe0567f5f708b0008bd18321230980fe9fe110000130298420282c9f5,
  0x29c5b41a049342150002306e4a782a08b58423c5302303a929b41336e676024860160684100e040e825050a705c2302a0004600f84502002838103a0941429cff02b3faaed5f0b00008bdf79452ea831243c16748345380014c0f8729ab0401d03b9ca396124289a314c001180a726afbd3034109a9ac251d8342181240205f4568700ab14c001182011600c90002303a4d480abf6d0124ec1a10c0080d40e006281c462097de54105341418921e0b3a41a23c002300567f9b913a6a8ee8fe84c78a0a15f08c0008bd183721c867613c2d0400c81f08a6c66ac3a2600ee728aa9fe34e72d2e8603fa0405a34223a2f1a298a19c22c0002303ada099849382c18629c638e36c45000460288fa3e93748b00eac2456e8d068a60640f9199ab1ca2c85e0b40e8d14aa8600a8000fcbdd046a901c3a90b20c8602d43d62282a2c217ef8dec10707000117a303e66653c0545ac1250a02642707db43dd716c2832a81,
  0xe9741181d216da219aef114180100141c03b56108c1165d54fa48546cf8028000f21d5f782b118794f20b81180007282000e01c0022f6e672c268752ea2480000712401c0022f266135699750c01d4ab0120008bd1830b08ed78039f64ba1952aadb0c8fadf40b409a83c3020e684e2c9101267263868807000664cd4335850b028b4285cb60e502b0e66b4490006a0bac11aa41803942a1eb2e05584e0a10c0d096984e8664cdc184911eb5c329bd3d828047800092974228bc11e6f4328642442780919211e000500bb32623c000750eec982a000460dc8f90543eab501903e110a782108a0460741001477e405253681c03b43037340eb092ea0941429c1588c5765683b8b83c81080023019e2b59b95c12423000230156258ad08b0008c0210e53560803b970290180a3ad34284cd09a5d6162d03c9224502bd13b3c546108000886a008c4400045e8c02a35063e08d0e888236870511f40e807a172c2,
  0x14c001bb87f10000956116656a483ab5b63681d508a20008c1b60a10840e8a238f100284001f433a39003b771000ca07b01040e1c5080045e08c0e9ba3707e485b6857e2003f88f074be1982560a492c9983112c000cc99d1c80c81008a11e001178691061086e3c33e40744024a214da0bb22e4c81283e83a6fe388ce99f4560f9b142b45ac749101b0fa001183726cad8cfc25627e00402b1541492c3ab5b45681db10e05428b4103240fa00117a300540a01380200e7ce09838084560e907c0fa5108b0370404e57c84b0700003488362c1080022f06a0d9f680a538138e912c0960280022f46008c0ea4a0140b81b2fc1be81c08a090247e4a88474a44d6148343fa39c1c00045ef0c34844390cc9292710d50a4259fd20239d12221068d809aa2348e829058120008bd4e3552b01f0050003e8ac8713740fe0798f0070008bdaf0027d086d690050500900539183c0e0213a90b20c81f2d411e248092bd,
  0x45e8c06e0026e45d4269d810475889032450a9099a274e680d0120002406c071157c0c516d812000130810e51c00b81f03c6fc39d220120008c00110d63818dbd911444884a71fe0567f56d91014c0440036c0700281302982601c0500045e1f4011f30147d07219d1001fc1011603ada15f8e23a20c41f3880140011800a0d220c2129c046074170366d0afd7e33226e94a149fd47a81c08a0902482a0dc200140011800a83cd581282303a6e885b6857e2003fb5506a704291332028851100a000968100141fe408248350008c0010a206e4e42682526e4358e0686f618c8896d4440400a2211c04410ea1c78ebd92e825000c344007f008dc98f3f50400780a0e585898c8125a0a40940022f4608201283606a029039d22728502384b4270cc7e00a0000920f07d12c2845103a3e86743f88007cc78fb81e4941f40023014400886b1c0d0dec319112da889108a63f0c782907c2f22880023088c770ef0aa,
  0x4a8980ff1fd220c500d82003f0a95fb686a0e0c99aeb0951214087488cc5c0880045ec781001f36eafc09000460c3012b2b43006c3b8752260440003a0220404902303aafdb42633b08b80907a0fcd04262c317a0d44107064eaf43e82b05ccb8080004cc9ac671803c424c3e800460c312a2600ee11d0d8400080090c9fe056868fea45628af56b8676a0130002303eac686022841c5f8f5a276b8271082124220d400230618d95b2372436cad2b2184320050d0770ea92c053306828ac1882d6c44cdbf26b4c48b40900045e8c00889202404012879682134ec07e06ed090a04e4260d5142a444e4941c06e0eeaf522810000c58fbadb0620e0002306185049f21841e1dd0711306e0011831e27e1dc1280045e8c00f3654c6d515fb6804a7603c87e2ea0d5142a454206d139253f2040810e565a0f817031788df974a6b4c40400022f4bec6c908774c0af415a4506a00117a306624fc3b94336e0d412800,
  0x3d65fc5007d0008c213b143e4874fea1c3fe980ec83e7cc7e5f60820e800117a30752680fab143e42090e888438fbd301755f01281c0000240e07219d0b20c82606506a0480031d036082153505d62f46017f3d628026000460c518b21d4c08701c000460b6c2cb1a44e8a01a8004600d41d0124c07f8171fd1cac618a020036165d4c2a6a0bac5e8c02fe7ac500120008bd8f01262c079b7859752afdb403236e4cdf60120008c18602543098087064752538190350008c0ff02b3fac51d4adb064094003156381640880045e040cc9f41c86744903202208c0eb7f57eda1318e206e7609922e4561ec413622eac691682501c06c1aa546300400008f6a00dc0022f4601e4ba8254a89803b9fe3fac516d86441e91d072bd6480d4000235862f41a8826a023c1280045e8c0088792ea134ec1330fc1441ba1404a84d2a2600ee7f8feb145b619107a4741caf5920110008c01c31b44e8a01280046004801011,
  0x3dc2184399617c1d8079f201e00117b0d0760c9fac2785a02402002698c742200b03c1f413029858b00711e94b80f0501302fa5fc5f0767e8af4100001c5068cf01e548c618d079024001180596287c90ec1a7a28701d03c28ae8e1743e87aef8190110008bd181f357a0403a8dc3a4cd4239fe2e07f42331402000117a3061a00808b41598134e913b09c0340804a2248a15222733ccd97bac20781c83bbf134a43c0a010000c3433bbd0b8dc98a03c7eb0680800083ac700700045e008e802483c0400885b0242481181d2170b1601d80701e83f341016390ceb7f0640dc1a8826284480700b0000941d2610162082c8883f27c94f04a4d6be8101a1064228058001660819d0e01560800000b3ea4881913306adf952b146409757d00e116380058000706647219d6fe0c81b9330f620985b1a0360e00022f0740e0193d7266148fc0740b21303e8e03d2b0dec8774c0af41582e4baaf04631a0700005e8c0,
  0x6e47d55e8110170a8333860608a025227846775ae8cd4263896203c5eefc83ba484b258df980f0008bd1800b05200807026020080fa80f6b40356b1d227613c2703657a0461506670c8a00904a44eb101e2f77e4e9d36aab0ee05011a5e21e02c004168320497b8360000c81242106c03e0b06e0d50500900f00011c242d62560d80022f0400341a84b2ea1a806011040001868026ac4ec4086709cbdc8737a06a00117824040b30ba8790ea1a99582507b06810000460080010258350341d03c40eef217209858b01053bd492cc4a10770fc7681000008cc501280061a1be0806a828dfc011130240800022f46016c08002048045ad00d0b2af56b1d2276199c342a09e1382522802489d620365eee9df926d0ee1c80a0234bc43c080001c86780e0120004b00684e01a00117a3028cc510e21d022000084210227d41900f08e1216b12b02000117a300040481d25c0780803c91245089de50c857a29463189,
  0x7c1ad540050000140502605304e0c2b201a0140022f23ef200700046087d0f21c01409814c131c43900fb1e1d6bfc1980d0008be0f3f584e880dc00a0d2f0c211f2100055e81015fc0cc249d7014000112a484c6888304d0180011800a43e1c14d00b8408783521c1ba81d04a0a4fe03005000460c302e87f43705d0c219434438d62ff5fc0cdbc9365cc0300037b62a02c0023061cd2c4007f00a0290fb7c8408790e0dd40e8250500b4fe01400230618c360ba185c84380aaff1f0bf81984926c02c00025790c8c148225486888304d014000b504a20c59d520dc0d4c8c0280045e8c186001430024020fa486b400280a0160a81402701cd51ad00d01e0d4259750d4044060040008bd182d6016d58fa93b06013c2700f0b65195eb860cd0a82522844ecd8082c4078bddf9077490965a03f301e000cf0e26f40700b81e63a4103f0193801dc0800046003e0b4190d48a1aaa278380d19480f0008c1b2844,
  0x16c8cc193b576c0400023061a2d5b923f67e0981489712856c08800460040010e56367dd1401b5aade42722763c4ac7f2420c8145c090f2de61d783b6152ac4631ee3de2f80800003a05485b1720213a198640927640800001e0740a90b632404274330c8124ec80f0003958d9f776606c2731e2f01f8078000780098734b0945a8d286403c43c8581509c7dc3b9705da0300023000edb00622001487da5a1e1001fc3521c01a37503a0901e0400f01d63c0280040a8109fc36a0a65882c0800045e03c8d8421126e0b3bdf01e0000eaff814bf81883378003c0030d042a900432601a0011831401ca02140221ba3910383a412a48060004600290fb5b43c81d0e23d0140001302982601c0380083c0280607f0d4a9010b1b014001b93500501a4213a403aba071137074829e100c000c54fa3c33740e94029201400117a30018d39b600e44087d0f21c00a1842fb786a0495efa2c20c8ad142ce44eee996afe,
  0x22d04379d60640f9ed8170008bd18014682b30269b83b09904137d0da0c89985102e074909090248a0292272d40641f2de3e8f71612c33f01e165a5954a2dcf30120001400a82100667873b6b5840bded1d90320011836b6e4d3e1386e53a1e1a59f4596b092eaa549c6104b89516cd11ea0d007c5640b8001b81a9a59ba83c050003150d41b806b2175e07436b2002200117a3023004008814647024114284fe0f87015075281d05a094140400022f46037033b8609a759779370640f8998512601280a01503ac5c093180fab0c3c07258c4857622854239113abc5840500022f0a0134d21b76501e16ba5d16c05c0a16a0280011807e0248b05922b31ece468817000c605d98d30a32c0a00045e8c03f2db24289d14012000118eb032022c8dc32cc33cb09f23e27caf70088000450a0a70e42a00e838b0701a0440022f04c0a61342123e119c3066598134cf2c2078030080782e0b2dd18d1196610088e5,
  0x456f001903e73cf70bc3d53d2f744f04884aad46c9ed8640400022f61a008dc41e7be5d47b2550d61a8ec1f409e0e94e81003a054db310240bb8248631ae75deabcd134f84938020008bd1830d01203da59b705ce442aa7f26a51075bcd0b2078e19781b4b24940100006c87281e036c080780046017c2c22043ed7d0e0dd40e8240780b812089490e407402c0022f461020dc22c7be8ad9793e4168293fa645ba13cb99780ea03c0022f460dc9903f50508b00ea2b23651d4ea0b09e8289b80b0008bd1800a0200441482684c02c0917502eb3026b7403ad416103c80c37c3380f6961b03c3242e0b2d142ba44e0280006a6967d18a80b4b8a3d6d00b0008bcbaacc09ad40cf0675840f072c0c7a4ecc0786d0f0f4dda1705960ac192b002e00117b0d7eb09e16b15352ea82206e050011908066e80751b83c02400001011024086048225483900b86a0ca96da584f09a02d4610522c0780880005cb0806806,
  0x780cd3f0050008c1b58050140098f80f02107d91821044a92140e01c85410383a0a8824089074aa138d690503c008003df09abad320bf414b65059ea0b204400426052099918dc0c419da0884598134cf1fa0749941e3b3746041da8327e8f2815810000c340e81500c424800df202138290ad7e4cfc5d8100008c007409044380722070748254900f0008bc01426052099bc010022d052a86b0d4372121ba0780e92e3b1366a3d6381e5b413c7f1b66dca74078d802ae59d909813231093be10040016604d6a06782f0620cecb0fd05b7660440022f0165d5663500bc188a4010000bec3586a2980f0a6b7c53aecc2780b0008be0f80b0047c80802104446c722fb0dc1bcba9d6598f71758020008bcdc04b83cd043586a5f6760fa04f074a759081d02a6d9813102401cc0d8493f00400022f46000810c09044a92140e01c881c1d2090207612d8702ea758193db07c0080022f46013c2690569a8b00f06a,
  0x2708ac0b80045e8c03386683e48cb4a2802ca2d13a3d05e55c0900045e8c18602904c8621a03c0750cd45add1faa74954012f018008350598155819760301955c1b3022000360671b8e542f32503ede40b02b7986b9d10733b45b9278100008bdfb3c823e028002306180895221833613612b4d1b0b9ce10c200a0011834e00a028f90017588f47899c4380890f21f4401702dbf95661611bc1e5be8b1a822b106370a68100da528008004600e81702b5285351ba8e458139159ce5b8ac0190100008bc148266f004000b500430248d83c4ec0040023002012db900120c8a00b2271be3806ea1c43c87d1005b566fe42e2df47c2c8aeb3b4662404883306479dd58010008c04184203037c6ea1c43c87d1005b566fe56f94d0da52815acf020001180690b411022b5a44087dafa1c1ba81c0b01841241826acc6a1024112923448e419a7e0140011800e7910b55731f043024112a41c04190384d598824d1292,
  0xa85b4bc87c0bec79cc8c8194290f016415001400398190784f00a800a001180028120887020741201404bf60b41a4342920180cc07bf85e63b82780d60218d3f83e4144f10582d730320f01e11500080022f460dc94896a7ea0342f9780ea5c49f39a05a320649e13142b8068006f009814b6a82e0ccb53f801e0001e02e074a540600080109a1400801e390a803a00a18c2c94e4160c41920a770014001d60640f979be700a0011800a646039870670ccc88bb84a096f580104d2d41918ba22442bcc1499e07403001000460c342f062722fd613c2d2e00a41304d760678fd2220740f132a2134a8cc5d8020008bd1830c6b486012028004024008410867c80c80501406c088170246e1660576069c40c16947aa68170010008bd1830c6da1a50c21f370d7d81a1c0303740d80045e8c18601143107cdc2cc60615c0c27147a0b80badd02e0011843425e85027a131fa064002300560ba199301faf3026a2c,
  0x9a850aa2130c8a1c0ba2803489ce0b0302ae49a943102e00192b715c405c0001802cc99b80653f203c1d1b203ebd2188c356ad44bd9d713014cbd00f0008c18612f86886026a144270c5829c21b003c0000d0b6171fc9691ba03c06800460c300c016430f2db80f764a7e43283e7380e97a9d70a603c0023044087dafa1c1ba81c0b018412c95193cb6e01a9961f94160f905134256e942b1d326c0e806800460acc3422043ed7d0e0dd40e0580c20901e0140880d5ba9f60422c456ca82a20b2f082827a6400a001b92950180cdcf2f37f013c2696a0be5e0ba06a0220020482201a034002306180a5bc02643106089c010d403c0022f6e46894a85609e0cd4eb9e2485a83505f2f00340022f086f2db829d2481a835ab665817d05969414e94950050008bd1830c230860010436d6024053f681208810aa40b41a4340e0336f2d81b0f0ac0141e03a5c6ee41f13600400007c3405a0c47300d60218c1f005,
  0x4c813c269782e81a8068000220301f9f46f009a0c0890d4214b380c0000240280d3ec0a41300f80eb75458102d2e1831395728135d98050007e5661770d6194080df1c0ae0d983a0667557e8a3466e106a8100000100c0161cac460484e0aa5e09a0320200e9e69b35e807c080000d8fe0fb9d55fa28c56282466e8dc22b95e80400022f0780400786670c48d6601627a375fd3f901e0012b86d0d803cfcacc2ee1a832bfb3aa74dfc8565fa0c86ea7c50a28c5623867235469b3850823807800602170198325c24f192bfa02000204822042a92011d43ab0d0703257f6c102b0650b8e71fc8a3158a151db3b13e300660d36b003c0023061810d0c00d05209a1a03c0750ce03add5165e14e9982d2180081f959815d819da0301586e9d979c0ac329cd01a0011828802408806add5170ccb497853a1800795632e374280170740ade615751a194eba8a0ac2d8ed15d3d035006800460c31cd92f86886019056,
  0x18bcc27a9d64205410bb026a9fc178e700e0011830c00ac390c2d000e03d4d2b701a0a4081775981342519e3f20e8089a57410180f0050005a4311bb766044000660d4194359f93625a42583a51e6cd789d7064f340801f03c04cfd0e709ef300800024cbc86c0102524a06d0100008c1863f5008034061f63ac8617985609e134bb86a0ca050fa178074f34fc01e816bb86d0d80204a006800134264be0100000341482684c0f0cf2a23e83d4722cc43e1a80fb5f2ee871808eb06603c0022f460c30061f6430bcdcf05609e134eb29d70c5dc1f02f0d41ac32a853687d0bc1551363046003a6627e00f2ee1ae3606b371450a91138e75b08004ea024068110280d190324529f02c45804680d000818f880d0008c1008324004d5d800c0008c03405a0d28810fb5f43837503a0901a03c0637800e01c0030d524dc81d0333e8bcdcf3f80d413c2696a2e817c0780046101d6ea7d8108b1159426540a505a0a,
  0x2840080030e850dac073230cee182584a00e38dff8152d4c5c320070000bc1719e3ac0a40380043e8802dab30b8fe4b4ab700a025dd826052d29feb977260140022f4410a1b5aa27f20ac71815760a654c1700cc1ac389b0052d24ec2ca16e295abb3f1a601400230048008029f208601c0480b6f8add1b80d4580311582901e0c819ba03a65a5bc2e07420080000f4b04c83686b60095c3100f0000e9ef3c96f0b80358622ee7e56600f0008c1fa9f646ebcd59a2c0640cd3ea2b75ce80a500c0008bd1800b0720f13911b0303750e3f943c8810f80b0008c0fb2b344087dafa1c1ba0619086e0d81bcb4b205c88b01f22b75a02c0023061801e04a37430df11600d4560301480b4020c819a001f0ec02993600e0000780b598678fcbde02202c004136f0fe15916a01e00005977016000062f30180002784d51ca743514d2e81b40680000e0a4134260789c9510f51c8c850f81f02ad7c7621c0663ac03800,
  0x61a00400800460dc9fac2785a1102280400c020018010800081502804e385483464268701802c42a879d13a700e014053f604216871a1705c8589e00100087de7bf944001c0022f00adad8700705c38dd302123c0380280045eff89e1f40440842721670085c390770f8164b811e7501400f16f6301800380043e11022bfc44001400230004a41a321c43c01403809014fda04822042f202d02d05e0b87093c42613de5a1534485814a17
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4 := by
  intro a hF hU
  have h0 : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl := by simp
  have hb0 := block_sound (depth := 10) (bits := 10) (mask := 1023) (perChunkM1 := 255) (steps := 900) (fuel := 47) (baseMask := 0x2c203eb000203eb000200020007000002e203eb1be303ea03e303e30063ff7e000000000000000120000000000000000000000000000f07000000000000ff695011eed0bfff338d40078d000f000070000000000dff0a0360000000ce551a513ccbf00de8eeeebdefbb00ac0ee5f2f42f4200000000000000000000000000002d016340800c01000004000000220820404008000000000000000000ada863d0000001d5bdffffffffffbf7effffd15ffedfffffff3ffffff7fb2a006a0000ffaf63f2ea00005eef63e06e0000fffffffffff0001000100865841c4e844eaee7fff9ff1f9f0d008000000a019000200000009c0cfadaf9e71ff0404000000000448a6cf7ffdd5a7704fb73dfeffe3f08000000000000b8ff73bfffdd3e09fdffeffffffffffc1f0000000085e77bc79e97ff) (importMask := 0x0)
    (exports := exports0) (chunks := stream0) hF hU h0 (by as_aux_lemma => decide +kernel)
  have h1 := append_valid h0 hb0
  have hb1 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 59) (baseMask := 0x2eb03eb03eb006a000a00620000000003ea03eac7eac6eb036303e303e3ff6e000000000000000d3e0c80000000000000041000000009ff000000000000ff200001bc122fff7749820a6debae000888500040000fff515dc0180000f7f318006db9b00ff9048a14573300081900000604040040000000000000044080200180ad00ee50800bf90c006020000000a000606300200011206020080000fffefffaea2a320000eeabcdbfffcd26ffe3ffffefdeffffffffffff40010240000000ffff7bfe7a0000fefffafe6c0000c1f6fffffff0000000000d6187000eb6c2feff9e79f710931540400000091bf9d900000000fe6c6edfb8e79ffa74800219041078800000205040066d3bcbfb3ef600d23000400d8000f8ef73bfffdd3ebfefffffffffffffffffc0100200e4af7bc7ae95ff) (importMask := 0x1ffcfffffd3ff3efffebef7f757cf754f7ee7fbfff9474b179ed791f55e423f8)
    (exports := exports1) (chunks := stream1) hF hU h1 (by as_aux_lemma => decide +kernel)
  have h2 := append_valid h1 hb1
  have hb2 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 69) (baseMask := 0x36a03ea02ca02eac7e3000a000a000003ea02ea03ea03eb02aa03e303e3ff1e00000000200000003e00000010000000000000000000017f00000000000065676c0025efdfffff385a007c1769000d000570322009ff7211df480000fdf1302026fdc00ff864eb0446fd00004206020010000000000000000000000000000000b7baee3391bb5200400000000000d273dc2064300000008600008000ff6ee7f2ed8b50144201ddef6fff1fdccbffdfffffdeff8bfdff77ffec00fc13419000fffefef36d9000f7ffffbb6d90005efcfffffef0000000000861c6180ce0c0a4e79831ff191710110600000011b00000400000e7ecef43e06707b86cc001100400201940cc40f54a000fbb7bff37b04500000000004000f8ff73bfffdd3effffffffefffffffffff7f906800fcbf7fc70e94ff) (importMask := 0x1c92afc9b66ffb6aeeef7ced599fcef0b5b6b2bb4ce85e63083047b00218530281cc4a4048af692024b54ca63d7b200e3392c320246298000d739a)
    (exports := exports2) (chunks := stream2) hF hU h2 (by as_aux_lemma => decide +kernel)
  have h3 := append_valid h2 hb2
  have hb3 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 66) (baseMask := 0xc6ea02eb02ca03eac7ebd7eb006a0000006a02ea03ebc7ea036b000a01e3fd2e0002000400000090f80000000005000000000020000001fd00005c000000fc7c40403806a24fc7426f0780ea3010451c177b92a005ff715bf65b1000f47157317086a00fc4c0460184ff0043002410020001000000020002000000000048000154e963a63a2000c000c3d0000000570f3ea02d2000480606e2408000fffefbf3ec640710011a04dbcbdf3ff9fe08dfdfdb3ef99e0cfb9fffcd81efff20f000ffbfffff2bb000fffff7ffeff0003ff9fe57fbc0000c00000869d61c3246c62cc31a203f203b0100977a000901b900086580007fc4624e288087dbbc84401000087812209421dbef0064fc7c7554018850500900414800f8ff73bfffdd3efffffff7ffffff7f87b5ecfb2000ecff7bd72095ff) (importMask := 0x77ffdbfba5d1f72456b72679a6a1fbf6b2e86ed839bef7bbce3efe34e34be4242092240006830800d1073281a9044600542c30f0a63802408120000044300102f69209275c4362d10800000f60321082498060003b8)
    (exports := exports3) (chunks := stream3) hF hU h3 (by as_aux_lemma => decide +kernel)
  have h4 := append_valid h3 hb3
  have hb4 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 59) (baseMask := 0x2ab006a02cb03e302ea03eb000a000002eb02eac6eb03ea036b000a03e2ff1e0000000400000014b80000000400000000000000000001c3020000480000f7ea6001600da2fffff5128e889a186ca8f88066f6f007d7535ac65aff00f7731020218fa00b7800029581fe00000000000004800000000000000440000000440a303fa163521147c00940e1420000001f10625268600000402050100001fdecefdffa4005d0206800e78fffedcfff52ff8ffffefbfe00ff8fff1d4201fffff000fffc71fffff0007ffffbfffff000f1bb7e03ffb0084240420d29871a1e264462c61871b7269f11401c5c00026afa810801c000fdec17b6908087d2c0c061098800080e258204003a00f6dad966b0a200c0300300008200f8df73bfffdd3efffdffffffffff7ffbaff77f2000e4ff7bd74095fb) (importMask := 0x7fffe84c6270698fcafd7e7dffae7fe701e057bcb8371f7d83f0c9910ac300188920f015015e9201d816c3105a9288460004012100008062020a0800e64cdf700006a962cf9512b280efb205985c35f728deb602910102058100105305f6821806541122510c00840d700311880340ef00228)
    (exports := exports4) (chunks := stream4) hF hU h4 (by as_aux_lemma => decide +kernel)
  have h5 := append_valid h4 hb4
  have hb5 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 59) (baseMask := 0x2aa006a02ca02ea02ea03e2c7e8000002ea006a02ea02ea03ea000a0000ff2a0000000000000004870001000800000000000000000000cf1000c0100000f7e7f091d0000b7ffd4e5e5e0000002480e09867120007f74408847b2100fbb3c545a800000ff8ecae7f9000000080010800300000000000400000004000010002c07bad3be038de80000400d200000010a0094108400000100000140000deff6bffed3000d0f05a08000ffefffffe80000ffbf7fffe2000098212220505ee5000ffaf73fffff000ffaffffd7ff000fefffe20000000105000080ee6180a260e7bef1f087f068608008c5f680049600000018380ff6cf78e700007c0b68911510000380005002810a400e6dfce039cb04202080020010000f8ff73bfffdd3ee7dffffffffeff1f01b7bffffe00e4ff7bc700a1ff) (importMask := 0x3e48fb67f46c9df1fffc6fbdb924affffffffdffffefefef7befffffbffbefcdc4fadd8402938bb2f4f8480397c1844234780dd8b2dede9d67242115481b680d0300864920990500061c4610c0c3080660a157000600000a8098c2060a0800262c000410062900a097033080e08004b8546030a0049000000100058000101100b490080ec4408055080000298182008249005420b18)
    (exports := exports5) (chunks := stream5) hF hU h5 (by as_aux_lemma => decide +kernel)
  have h6 := append_valid h5 hb5
  have hb6 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 49) (baseMask := 0x3ea02ea03ca024a02ea17ea07e8000002ea02aad7ea00aa036a036a0000ff1c04800000018000007d0000401002001220000020800001fb200004100000d82442102800004fffde4b8c71010015e000026992b009ff5001c6583300fc7ca5d9b080000fd9c2301d8300004400200200000040004010000000000000426430045e6e25c2395284c20cc7986980003f387317a04000408445b86d80007cafebfafdf0081050a800000b93bffdffb6000fb8ffffffad00093fbf20789b243000ffff77fb6df000f577efff7ff0003ff9fff7000000a32024681dc69806e0ca2aca1e417f07130100871e780029360008618600fe4c68b0188007c5f8c923101c004830208434784800e6ffeec22e85d963409c00030800f8ff73bfffdd3effffffc7ffbfff3f0dbfbbfffe00e4ff7bc70e01ff) (importMask := 0x797ffffbfffeffffff7ec996ff9e373bf3f7471f7f66d6d7dffeef8789d6dccfdcf117373e727fdfcf1effbf7bc121fffffdf7dc105b16450d407284e17017e737f75f684021d3baf7bf2f812d7c3a0002ffc1c3ebfe6d4ddade5a37e442d0f998b0052e92267c5f0365946fa01830823ca11d621c3f00103a55ce2062009002c019214010e81048295015c80b0028c2814a6382c0c1800d08000050001001102b69a08065cd18851a010002c0810702a48824000339)
    (exports := exports6) (chunks := stream6) hF hU h6 (by as_aux_lemma => decide +kernel)
  have h7 := append_valid h6 hb6
  have hb7 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 60) (baseMask := 0x3ea03ea034a02ea03ea000ac7e8000002ea02eac7ea02ea006a03e20000ff8c0000100000034000780000000000000000000000000009fc00000a100000d28000055c50020f778d92147d009005377c817817800fdf53c846007a00ffbdf581c550000bf9460016f700000c00500201010600000000040000000000006000009560e45059980040000000a0400033a1745a98700000000800400000fcfaeee2fdf53000041f99000927fafeeffb000fecfffcffff00056eff047292fff000ffffea76fff000f773eed3fff000d7ffffff000000040000082d96d80626402fc61570ff4f9701050781f80050701000800e00e06cad9c904205eba4c10c000400189964bc3a79490444bb53e663940001001800000000f8fb73bfffdd3ef7efffffffdfff3b0dbfbb80fe00e4ff7bc70e85ff) (importMask := 0xfffdfe3c7feffe09fffff7a0a64cbf5e8ef7bfed82a000014841040020100c281170b6586230c68feece0b93d7ab2181a9e5ffff63820efd7afbffa81fd3bbffff7ef6ffc77ff7ff7f8090e47440509300100708464100f0f4004288200232f4c8020200200269bc0508a206c5882005212763490c38010032ad001709a397441e5ea9bd0c03c735c20785b0110e95c560001a090015049416010e1904a01c018ec570428c9bf5662034057a00508020258c0c107243beda88025066885dc010108d29c8228a4f8e52a872b)
    (exports := exports7) (chunks := stream7) hF hU h7 (by as_aux_lemma => decide +kernel)
  have h8 := append_valid h7 hb7
  have hb8 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 404) (fuel := 56) (baseMask := 0x28a028a000a028a02aa000002a8000002aa188a86aac4aa002a00220000ff04000000000000001002000000002200000100000000000849000000000000110043015810025fff8b1080480000815100000000100ffe100000003000a140120087f0000ff80010007600000000000000000000000000000000000000002429001741e602485480000000004900001000000024000000000000000000dfee0040f8600000208e01000f12308dcfff000b78f6fe01fc00000020004400000000af026673fdf000fd6640b46c600087def7ff0000001040000001860028408001861c00cf010300000000200008300000400200fe8cd8f520600721900100100000600000000051000046ab05c46080c100000000010000f8ff73bfffdd3e84024ac78e84bfbb2d3d3b80fe00e4ff7bc50e81ff) (importMask := 0x1ffffffffffffffff0c9a85f3f8100dfe00085c5fdfb7f9f5f1aa401f7df87811c08004103c000cb37ed0801ceef56c000a443800842310502e2a99ef70100e22f430ae94140fbb1bdfca000007fff7dd198000b04400000010085604522121402080001822a0003248248000020200e804102006008e23810100410d46d4830010c97c2745ad8410c45a024f0003000202a300000949010cc204160800340db2070000080022900018f00000002bd22038680c1800108000000000005000a6f260104e540014c0001008088040820180400430c)
    (exports := exports8) (chunks := stream8) hF hU h8 (by as_aux_lemma => decide +kernel)
  obtain ⟨_, ⟨v, hv⟩⟩ := hb8 (0, 0) (by decide +kernel)
  simpa using hv
