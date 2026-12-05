import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1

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
private def tokenTable : Nat := 0x1800a08d18009070180040001800903a1800900b1800906f1800a40d1800906b1800a0581800939d180040001800905218009055180093981800a1fe180080091800a04f180090841800400018009094180090231800951f180090341800903f180090061800900318004000180090221800a0fa1800908e1800904e1800908f18009011180085f518004000180090911800a0ed180090961800a1e618008015180093821800902c18004000180090451800a3361800800e1800906d1800839e1800a0d21800940118004000180090881800a356180092aa1800a0d6180090661800a1e71800907a18004000180090691800a2f01800835718009037180090ad1800a3261800905c180040001800835818009024180091c6180090171800859f1800a09318009087180040001800837b1800a03d180090011800a1221800908c1800902718008002180040001800800f180094001800907b1800a1c71800904b1800a09918009014180040001800907c180090301800908a1800902e180080291800a09c1800906c18004000180090421800901918008007180090211800901c1800a323180090921800400018009188180093c0180090471800800c180080121800901818008013180040001800801618009074180090611800a1b4180083411800a3221800906518004000180080251800a0b618008010180093bf180083991800a0561800902818004000180090711800a01e180090041800a2fb180090791800a0981800907318004000180090381800a0461800903b1800a0b1180080091800a0501800907e180040001800904a1800a2a81800904c1800a0c5180090491800a3241800905118004000180090361800a0cc18009044180090311800909d1800a062180085f518004000180090531800a0591800905d1800902f180080151800900d1800908018004000180090411800901f1800800e180090861800839e1800a08b18009072180040001800935f18009340180090951800937a180090631800a0a6180090ae18004000180090901800a0481800835718009008180090671800902a1800900a18004000180083581800a043180090751800a0a71800859f1800a03918009032180040001800837b18009077180090351800902d180090201800901a18008002180040001800800f180090a9180090831800a2da1800905a1800901b180090f318004000180090331800a09a180090891800905f180080291800a04d18009082180040001800907f1800a09e180080071800902b18009076180090051800901d180040001800935e1800a424180090261800800c180080121800a0ac1800801318004000180080161800a0a1180090541800a05e18008341180095371800906418004000180080251800938118008010180094f4180083991800a0ca18009070180040001800903a1800900b1800906f1800a2841800906b1800a1701800939d180040001800905218009055180093981800a1e8180080091800a0dc180090841800400018009094180090231800951f180090341800903f180090061800900318004000180090221800a1531800908e1800904e1800908f18009011180085f518004000180090911800a0e0180090961800a16118008015180093821800902c18004000180090451800a0e91800800e1800906d1800839e1800a0971800940118004000180090881800a0a5180092aa1800a1c5180090661800a0d71800907a18004000180090691800a18f1800835718009037180090ad1800a0a81800905c180040001800835818009024180091c6180090171800859f1800a0a318009087180040001800837b1800a192180090011800a1a21800908c1800902718008002180040001800800f180094001800907b1800a0ab1800904b1800a06818009014180040001800907c180090301800908a1800902e180080291800a0811800906c18004000180090421800901918008007180090211800901c1800a1c4180090921800400018009188180093c0180090471800800c180080121800901818008013180040001800801618009074180090611800a13a180083411800a0781800906518004000180080251800a0a218008010180093bf180083991800a0571800902818004000180090711800a0e6180090041800a0a4180090791800a09f1800907318004000180090381800a0e71800903b1800a2f2180080091800a06a1800907e180040001800904a1800a0e31800904c1800a07d180090491800a0c91800905118004000180090361800a0fc18009044180090311800909d1800a1b8180085f518004000180090531800a0b81800905d1800902f180080151800900d1800908018004000180090411800901f1800800e180090861800839e1800a08518009072180040001800935f18009340180090951800937a180090631800a040180090ae18004000180090901800a0c01800835718009008180090671800902a1800900a18004000180083581800a03c180090751800a10c1800859f1800a0a018009032180040001800837b18009077180090351800902d180090201800901a18008002180040001800800f180090a9180090831800a15c1800905a1800901b180090f318004000180090331800a0ee180090891800905f180080291800a06e18009082180040001800907f1800a05b180080071800902b18009076180090051800901d180040001800935e1800a13c180090261800800c180080121800a0df1800801318004000180080161800a1c1180090541800a32118008341180095371800906418004000180080251800938118008010180094f418008399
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
0x1b561f26f2f77b885f9c3fbef3bcb92497cea3d92d52dc8f4f6a398744f64df4ed2186d583587f623da9304433b341c6101a4aa43a4ba4d8d9a4bd0d390ea48a9290da4ad423c1de9dfdd991467192068edcefcef68c76f4f0ad2ad73c479a1b76386ac6c53ad3b4f6475a17917321932d32792e4a92ad2bd29da669a99f59fd1be98e1ab20332b4eb341c61cc7b0e89113b46d5285de4ef6271b31a3c19188f298a34231a5b26cbbd467e6836433fa6035b99fd9080686eec6465479a385951be8ea4814751651bba475481167167a785bb4e3ba9e353367dc27c402c4235292a9323763535b84f8d04cfec8d874a28b258a58d3c6d3886a6d83508f160ec2c498a8478bba9e349a7a9e083256a56d2707096228a2a77128daee9e2163bb6e3534b51e25ad52138384616b9a27980b71a0b5bd13cc05b925dad6b9e1a91b14e36b3,
0x1bca46b6e3ffcea84781ab2ab2bf5416610421f160d8b1ccf344ca2c7eb52497b75a56326d92192391fa73a6bb089148b98bcb0091fd3c129ae70147b6430626399e2d5b28bbc336ef5423c0d595595f820b18e5de9e0cdb28929d423c590aacafc6ac1087c587b2ed9cdbf2ffcf344c7eca24976958d7126db0092192391f914a739cd44470ca1be85b2b83e3125d0e5ae4a898ff911d0f29cc42ec7e710f89cd590fe0e598b9868ff83172485ead2b1936c90c8fd35d3a45cc97ce26dbf87353bc33a3ca3368ca71643f8396a2661a3fe0c4433da8def82e0ae48d08e5d289adb8ffb6d5bf2ffcf151a2c185acacb9287f0c927d0b6cb65707c677aa11e162321487b210db15929fe06adc6045a53b19e0c0ffc6d6a11e0495e2ab5ab049e2d28d5d423c0d8b1c406356446b1330a75b1c995e8a798c7c29cd7994463c66c68cf65d56d872c9a5a64ed475,
0xb86de6df4f08864d2f12a6a012fa4cd3c522c2a6bdc8244325f5db5d73191d6a11e01080aad10e9e3808835d361fb2088148bd6291ee5392530425f5db5d73188be9e2604e2af7ba88fcc66575d519d653f829c0c30d25fa84782ab2a312129d3c1299378d4934b1e823c5c822f5db5d73188be9e30625f31901744abc67684c0e56245e40694a45f4caebaa33a336a91f1e0c50bf05381861b835221a1fff0a16a10a04a4c889bea137c385264d3508f04be5460847e6332baea8ceb29fc14e0618692fd42092bc52653a0847e6378c7c6cae2d6ca7f05381861a4bf50844eaea6140b11b30ef882c855e2e4748a148fc84c99e318c99e4a74bb2ba233a47f508f052252aa73bee91e58d4d423c0d4edd0b2c46b26a63c49748121d58a463d3c72773926c6d718f853912578e677976c8fd73807bca3db2183131ccf344b56a37f4,
0x1dc6c14815392710ed2092bc7324d9cd5a2e1201694ba7e0c435f1200ff181e9e16298ae4813533c526f2a277affa7ce30ed7915e2954f9a5c9401f8bf8bff480d170ae85d3f05c9a847857356b3fbee2f9941ffb313e6ba4322994efae16893e6e9f04e9a6e0dcc7273d3c5917132d29d324d75287189bf4874b1324caf189934dc1b928536695cb14c2834cba7863d4c53f3f8bee4794c9ae1689005d698b4f0d9188b1d8e50344c8296b4f148f7320b65a23131ca55d423c33c6926bb6c961a9a53d3c53c9822f6e250b1c44a40aa4ea9aae4a5a84784a5a4587b8ecc8886caacafd24524c87c6c58e1b74eb4ed24363a9e09a49bc1087cec48886d5c57e922926362c70dba75a76921a52d59170cc5286a11e08bcd6562475221b7934937823c478a80932ae2273b1661c612f9ad917d3c24caa6aedaeb98c933564,
0x179d5747cdb3ea11e1296505f36f331695b36be1885a54a5a62160739aa11e39c94a9be731999e4a7349205b61a9cb082d8f510d4ed4e6844a7be6cb6e510cbcf8992f73649d9a0086d5d524d23c96f9d508f16b7d9325ee6c9e1200ba4b97e1386573ff2cb31bccc9ed97508b4ff179969fc2f36c9a5c96c94c912264d422e4a64962fc47e681fcfb969cbcfccd9349d2c475f11f9ff3ee5054c9a48f49322d2c1a572c1139348d4a51b11a4e9159059d7960b7082e9e06a4d848ad0442a50e95e24af109960960d3c264b629cc37273aa69129cd4f073363dac7353c23aaa6934b63d2ba98b04d2cfe37313b62d3c1d89aee319fe90e9627cb13d3c102a739ccc7631f06c3f647526f1a9269044c963d621f8b213cfe2d2ad098b9bc9934ae22749d62366121525f4bde927794c943910923915a76a64d3c21d2c4f94433593c563d4c9621203607,
0xcf84a1b86b84803fb2e9fe7c0ffdb7ea11e172c86b66bf48e032d2b52bbb65798651369b68a8e830c54bfd42efefa2d284acecaac7eca23f6acf4730d3b6bb6ea509b7d21b769e110db65b89ce44a40ac76762d92a39968a445421376db50f40708ba5b76af9f0c42d19caefc1f578794e263f1f16dba6216cd6d9a84c6711b3cca566cc367d2722c942642886c71018d3912a439d890d8d3d422b4e3388b3250994a21e61b3db5ea11b4c70a23214a1618ced10e88af6ad34874b06e3995a6c8886d9eaf6c42d9a7357c47e6da714516fc9023caf72f3b208f9abdd195d20718c6d16d36d5482bdab49415a69e0c54bfca0b43fb3fffa36ad7c47e68035f369d262b03b68d423c2e221b679ccd9bf11f9c53ee5a52f12ff661cd4733109f98e145f1452befb8cf720813f69c18b9cd508f18c32932bda1ccd9bf1200d7c5ea14df969479686,
0x3f36d3afbee1c289866dfb619e996fd8bcfd1e63174119c24a9e15f524d0ddadc2a26ef3f5be4e0bfd55ea092a84e1201724ba4b9692f9f09c1ffb2be1c5a3e655b64f319a29e1b7d44ddba2e1201724ba4b95eea4be7c27079676672a5aa2425321b2115f90f9fdd1122c99c97496d3ad3b490d254f0dc2a3addf7cc428197fd42e8f7521e59d9d7861bcdb97ecddaca2de2dd23faddb46bf94fb379d2e1ade8cdb78d423c17cca143edea8110e5d0ecdee6efa84786ebbe62140cbc4bffcde8a8172dd2704227521c282479630ddb508f05f328f4540ba5baea11e1b95b9cafcaad43f7d7cc42938a4a065fe315ea8328ea5306e91fd5c35bd19d6e5ae1976467dba68887149db9ea11e1b8ef85e3e630755b9c372d423c17ca87f9871465b8ea118633ba236fd4252070dc6df6e135bc38fd4fffedf757c5e6afbe857da78,
0x10b10199de3186638875255206c1cea6b549b4871b363aa10b64cb575316089ec85024d234e43ec71d8d20709cc6371b6500519cb6a679067831c3857d6d363a949cecc8153bfa450e53252a4429d64869da45a45693ec7521d2c1b869d9e419bfdbf470da634f477adb278aa24014ef6536411f35d51fdc3a86fa1c38d3d36ee7ccb20c2aa6de34e5b221b6ca00a33e3388c71e2912902b1dbc4667f440c3995d94c7f4b6a84783f335b214ed5f10296a96d9fc7c30d9417def101971ae30e65731980c7947c50fd0eed2467a844e76e1029969ade6388b316d509d843ac0371a3acd8c34b344436d94013f39dabe2116d9f0b67e98732b8ff8fea3da3396c2aa9062ab469c06ae694dbacf199252c1b9bfe90386d36fd5cb2262b6ad41200c2eb3ff3f1ad9b76a10ca566b637fd37cb7db75b709ffb7ed709005d2df75f0be1f8b7cd422b3a21a4be2,
0x211234d6ccb789985992368f840a5f248901a46d4236fb0dc4cc194a43d36c92a93cd6e77a40643ac712ad3c12abdd4843a766c82b4eca6444368f657ff4162d6a88c8521c80c956995f0e1fd47ba2693bd3b1514588886d005b5ca673e467e21e2995a0101ad3a46a48fd0954fc49569284dbe9045f54c584cb3bdb213ca28b36c912a00e32908ce45b4821b722f4df22da62c112b62b6c9debe31840ada6416541b7a784436d963db59b1fec8ea40a77a4d24de36645af8c6369f64544c9e3a8445b476244436532923c82031b56399e116d26cb7089510c6de909a46dea11e1534ec481486d24d2446dc80d23ccaf31c43491b7a5753160ec49a4896a11e216db8d4d623591e24ba40ac5210e9e3aa6b1ea0bec3665b221e30f24495e1ab2bf1b5a14f3f8a26b426f20a98fd94466fc65d11b5a5db5d73186ce8cac80c6d526cb6a84e716cb7301adc9e,
0x2aa656b3101d8069c9e63920487482e869ce61a7aa4630706764f0d38aa9cc2ab4996aea62c0d39348d3d59132ccadade9038398554716a11e06dd9e3b8cc46f4f253a6f9a4902db082d10d4e58f54ec94e85be6cba2370cbcf891a806fb5714489b52a52ec7146de90622d2634e7572c1349d9f48a64a549348dc9252a48de910d27d21d44da6ddadf680e12245ca4da95297638a9cf492aa26d36ed6849fa847833d337b6196fd9235a1b85bbcfd6f9382ff557a824ad421f9fc5f757c5e7e6f420898bce123695f470da64c74acf644cb22da1b722f255a43e318386e19d91693c886db28ce80236f444a8864aa90e92f0b28a2dc44957ba90f2cecc6086c98f3e6d76ed6fb4c5d136dad092ad26c9d89e5a469adbc572253182058f72124524c80d5258e7ec4c6802b4e1f7d148498ea10ca566cc24bd1349379d89110d94cf20a752373e6cf6d75ff6ed495a,
0x16336d24f78b4d14571c95631b04cacc8c7977e9e1fff3ccc3391591a79ea26165f2116174af1bd3598652cc70c9079ea584f94811e16d5ce1b743a583716cdfecf0bb9dc830e290da6dfab9642094c5699b5483ea09006176f3aa11e0d4d62b60bbd3c1059aca60d4c8ddbf4b61e77189d81d8f4b6a78481a421d585357b910d8f4b6c67644a624af0e435643e57e4efdb1ac2c0798e678c7eca22ee47acbbc9330aedf3c40e5b50b58cd925aeaf255b10e43ae4efc93bc336362baac1ac3a4962ee4522d6bfa2ef4cc2bb7cf0d8f24937c956c4ef0d8b0eb0f914ec54c22c1e2f3b1525ea5bec43951019ec936bb6cc3cf03cd31ac4efdb103f2447a3aec1ec222ee0f50bb8bcb6d297f05dea113849acb8fde6d888ec6207a65f4e54e320526523d51b61b60f2071fd229e4885d71792a1c89fc121c3a23307870dacc1ea20920fb234c6578c237a841c5,
0xb89426bb8ce7a910c5e5bf4d6e7a783cf885e68dbc6dd32d5d4c581e526967f5d1260dbd3c221a9a8db8f11d49a52646de9e0ef4d06907955357449836f508f12c3533594c3bc36e78ec7a2f2b9641e34df344c532b1e6312054e6909d5e12364a3662161ad3c3ff63f651bf8defa17eadb8fdf254f0dfa8866b4f0fffe21e240d213b926615db0794e6bc242532bf160bc8bcd423c2a5391597551a718a735e12328b1f95f8b39224b378306e61fdb4946cbdc996f226f254c73bf0f29ad53c26165163f24bb1ad24db2432474d7615611173229179601179ac63609959918f2efc4c2cbe422c2e95e37ac32c0a3923b2230af8c68d0a6983d49965b591dea782376fd2d8f1d8f510f9e1e77181c6dea11e1205eea4e79a6ec86ac495e2772bf16724bb6362ca2c7e4976336d24f78b2cba571cf57f085db6b186c6a11522b6fc8ef3c65163f24b18f1fd,
0xd137d972efcb426f4e066cb2d71fcdd6a5a76530786777e9e22090de321aa8886ddb5421bd7f7d0bec1ea29d4e9165165a2603cbae2d74f45d731bc63e31692851656132474b92152134cf165a16b7a0ec8cd8cea021fe43f93c3175055a10d9e95bf2e8cf0c6f190fcf845ac5ae990594c5ac7f4674f84766a11e05e5f0872509128dbb1ea21daca9a762c42367f622078aacafc72706475166dcb11a991078676d8209493de557179a2993bde40ece0db718cba233a3368e250a2bf835423c0dbac46a6a6a441e24c8ecd3c0ebd0858793c43535351c91c9a2c5e40dae43f93c3175a55a137875e8a64ef500784be3934a97240f5521348dbd3c2a6ae893392a78659e4b9e77ad64431791b7e06dc8835b47526134ae8aebaa42f3508f0b11a99106dc6de95d4c584cb2691e567f5d1263bd4f0c7b6b2219acdb33cf8b6e353535179179a78,
0xb8a8ee882ff1bd2910ad7d8f841e3aac9e427524f7955c8469954121f720fa5a76536411f347b5d15d537be834232eb6e40f4f0dc8586e2254874974438b28b88762cb2446b0dea87b7db03e7c6b64c1795d11e5179a0c1c41f98ded4f345f11f9e7d0906097c6267c179a84781794d96e42c370db912a4bb1ea21aa6f10ec45ad4e4d248894c6331442bf78b91d62b5402074c54070b44df6ae2aebbf2d086c6f4e084597e62cf3e0f8a20904b30aeb9338d08baa60a618def5a88fc6850cd0f4587008924134b4eca640ebae2ea3ee7c1d5c87f16886687a2f640f4a22a426f0ead08d635a42eac2648648e9ae9723aa4e69aaa26437f252175a19d23fdfa782ca7c51152137881ea101e119486c6b4bc69490ec36b78b44bce482cb5f61659875975cc611968569f45d6a8407bb6fe2d3cc5e623522090de321aa8886ddb54216295691ff58c6ed901c2,
0xa7865870a223d3bd1e5587b97551a4526c8687004a62c3ed473e4300ed4e622207207a8478260e44832c155329598caec03ca34ebaac0278cecef768b02c2bf225cbc00afa418e54ba23ca47ad6ea96997f63552fb899f5215a4c862c4834385119091ed423c11e8e52c15532932b598796c0baa34ec0278cecef768b0ba62be7b68d2445650f5bf2371caa11e17174593c7948dc722f90a0e55093c1c87957450e960aa994acd60f89804f19d991908ed0f80911ed35baa5fd8ac5524b25967e202d48e5508f0cb2872722c44a64276277a44f715595f8b081f6e6019499dbc5b4e410aa8791bb1db278e442b508f01b1bc5e25feb4b6f11bd423c1078e4b421825ea14b788a48619ff191f547c6147cd0dc72a43b5c5b486257548a6be98732b98c395108ad1b2a8253c21363b1c88554457447ee5243f7f88568de0d95bd95c7fc72a1a116919f,
0x221d32994f0426732b960794f6cecd7ffa4dc27d7805bd1bd484a0856a11bb744df680e12e4fc2f85caf71cace0f2cecc495e2cb2d518f310812213213a4cb4c56ed39aa11e05dd29e9e349962e132d836e2aa566e0d39b095aa13ecc9e0f1ff9fafdde60f8bcc69e9e14e58f54ee84d962f34f0c9e65e7c079236725753160f6cecd727a4aee7d690c02de95a9e175d8f6722b68b84804714531919ca8795524cb5d7155aeb2fc45f2c1c5eb50db8bcafc8874c5faa11e1b64854d61c97e20739a582aa78ab3195d8079469c9e323481586c8521657848ba6482a1ea3246ebf54f0845944121fb241a5d15471e5207a65870a223d3bd1e5585d139a58c032933bda1cd508bf103920cb05556632bb00f28d3aeab009e1a1483469c02fd4f0a8ec763cabaa342482ba677ab02c6c8906a2c4f20087df167c906f11ad99dc46533c540241,
0x788904cbd75c8fcf880f73d0ad5e94f06c2367f61d71d7a78b90482483508f0df694a92fc4349a275bad508f0487c44975894d6d62223aa4c921d423c1a4a9c91063acf172090574575c67466d1c4a15184874f0483bf4f090d01ee2b529d31bc63e33e5161241a243d8a9e09058e6784868056a563f6241a6535a7165078de3e288921d76c630b2a909f05969e085501ee2b529d31bec3e27c6f41613e7241a6416531f3215a84d137da0131784b9285adb3bf1bd7c2e57bb31385752cb21798b3c7c510482575c6850cd0f458700893d6ae7337f58cccf1dccb25641869d72c845b2c1b9bfc71486d36d16d548540185d67e250e755306dc69e583737fb7e8e1b4c69ea1098c8554466edbe67b6c32d260d38d3d3699cc3ca392b949c98c9e42a42b4ddba26fb40709727e17c2e57b96f6707967665aa304265515f1a147144744bb8872a,
0x3bf4ae582393b352524f4b14ad1df77a8ac2f2dc2dde56a782b2e495795f93888eccad4da691aa23e1918d4d3c7c3117c6ed2ff51541b7d05d2545e68aca23236df3e3424695a97fd81c59c24037d909972df270c9e5aa41e422b5423c3d0cccf1dc56a7929cd245e6d8f4a78179572c11c8d4b2c913902a51a4e915943b1989095d5ccfcd3a45e69e18f54e78e179a1129b728865e7c48d4c9d1201bee60bc6c6bf0be20b90bafe32eea2f99c2f63128ae2f3431e3228c682a8478779e90b6dc82588d64d4d9bc78cb277af8583b154d63d22fb0d990895f9558e48b0880919db60bd29e1de16b54d77a9e1e8f86e631b64d74d8579c75d1d4674625fe1a91b35726591c90ab2ca77f4893c89c814a1ca652a527488492491c8ad895e94baaba2630ebd423c1d891291155b1eaa695ff5890de9c44973591b3fb0e4bd2a11e0d24f246075e8998,
0x5c4cb5f9adcb622f960e2bd28cccf20cace374b1bfc71486d36d16d5a8240185d67e2502da9e129d8f79e4d94c543a58983573c73432b353c60e4a729035e12179ee28f6c946c60c4c724433c1ef3fffa1bca46b6e3febf50dbd31e8870dd2c2d9b65f882de947733c8337eb7fb698e1b6a84784c1ac8bbb7e9e29a996cc7a4278c1cbb23bd125786adee2bf221a13bd0ca1bde2cb2d55615c1fc5d25b53bc446a47637d9b651b379dea5d55df5db19b221a1e151b4c72a7832b1a71e1de908991bdc3be2929c9f1b055b4121615f91315b10c5e701b1cd909d3c578483567315fd09de223523b18f8db28d9bc3bf4baabbe3e27351118febbd4c0ff17727877bbf3dc42a34f4f41a75f8955f038c6521b8676db24f233a00bd297e66f5fa9e0cc7720ccf1318d3bbc93e3be90ed90a4666a2a1369b769cc392e48f9bdcdd28c634f4561a9,
0x4ef295287227a132bb2a8243fe487508f052f87113abf91bdccc76c9eb424c0c12f566050b6fc65f943b189b4975490688e489c88ca2d8ed3be846f03ccaab473c5811fb5f95ef7fac617f3e5227af7a489e247344469de50f4204968c83cf93c64f58137889e88556b77e744f16a488e9e18f6d654d4751d7fb0d99de8cd8ce9517e679fc5a55a158337882ea11e39c986d8d64f1482c7877ab0f731eaa0910914e452da7d884fde927f0b2ce1cffefee752c19f786c7f1cd909d0e2a65ac27790ab20b29aea8fe905d3c31efc53c1a76391c5a786c3567c4902b0c7b3c1a76396da9e1b63c5359e7111e233f401e15190594d69d0051efe9cea78e70f120561ee63d54154d2216b1d71b319b19d465285319187bbcea786c3e7700886ba6c2677f62a1b6b6d508f1cef8961204a8c0e8035f07c5eab4214e753c5acc7a8eac0e77a54e75739e964,
0x8478a785dc905584ae2936462dc5b12866fb8a8478a41cdf1dd951b8d5e257a84782c7148a3462c093ed6e0dc0c0cdd8652faa720937de927f157d064b7efedc5426e2787f36f4245efb8a515dc12a9fffd371509905a798b4cbdd40670fc4064b6411e31efdc2efaedaf18c7ee28ffefe378e45677904ab508797fc783c824df7a49fc55f4152cdb78b64b543624fa8404995567c92678a2a48eb4f37016b97bce093699458fc7ec926945545c90c91eafefa1bc8364874f06d66ba94241a84781b7a61a69b3db330db3ce181209ac9e2a3132d613bcef478ca6c8242a3fababcea7863d54154d190905ac75fec367d90cd8ceed0a156bd0fd18453cfe2d9ad2ac1dcc8ca786c324122700cfcd74d84a9f636d241a847820b572c24094195090490d5fc8dd8ed93d68475c9863060b2b97adcccc0a16df8cbf28763124834472447d2,
0x14c1b72b139b70932ac2b89dfec49f6cdc1b19ffd21bacecf117c4ef3952b53c181a7eb609dea11e09afe2b66e31226d64ff32d0bc49cebc62622faf3a32da44db50867249ea23e369e249426ba84785b9b85477ec49f6cdc1b1acb9ffb2bd2298dde635f193cbc7cc4cb50869e672a224fa2b2b9617fd44385252b515981d44383233e364bdca4aa564456a6415a76533791edb6a40709becb96f9382d52115ad9b836368a415aa10ce5448027f669f483e15b124a15aa8998363dc53c73ac8b8996c7a98bb82654c36c4aeecee2b1b44d4c79cea8478149b231508b1d8e4a36784449f6b7036c30762c4a5ad86956db51ffb6c78afc4059d51b379b6a8478ff893d6256127d423c1ae9b7a509b5aa6d50d2a41cdf5ac502522546a5fc031ac221df8f162498c984996bf9f45ab263a65559f0487fcde657261a,
0x164969fc44d7b8b61b1e254826d3e37f976ab0cb56fcbf6be2f50a2dc8cd8ceaa48c65934b0ae52532da84782fd5bfadbee2f50a18dadc8f28ceaf397ed423c179a81853d073ab726368042a5fb509e65a07c5e65db4f0dc251649ff651d277582d3a8478dc1ffb75df0bc4bffd1502e528b9c145d148fc44d6c0f3cc87f3716c510e3123e13698d956adc8f28f8af3d1c593509e65a179956d42709bed005cb7c9c14596a99c90944ac3ef291ab67fc6c6dfb48562ab945d13c4024e7509f1303cf3f8a21c2d0991f99687c2f322da84e1262a01bef446b6fcb425cb382cbf31c459e3e22f34f0f05b9062b13f943a508b5b4cd6e9836f4863b5276e7273572878bc95a8d94cb69050f4f0c0ebfeb02936542273273a84510e18632db613fd4268b8498a806fb2e5be1bd382d13952d5f3578847feca2c7fb81f124f5bb1fb273a5c,
0x8f6c966f15a9e3b86aa60f5f200a887065a6af508f1e65a1789aad423c4f321fc607510e0f232d6c852a11299cff20efdee3b5653641b047b63737ae630f305667dc5a2523508f0522517644cbee1589002151b8d5e312cea85b65f0a8526a4517508f1dcf32d0bc7b94f060ea335f7dc4afdc561f7f72a11e0ac4d4690737c4ae506546e377158315e3c159dff9be4ac69e0b1ca345251918b0341fa1ffa8e9e5ff1e0f2092594567573f103dede26a344aa797fccaa782493c8341a847833d2b11cdf2ce951b8d5e2b1a7828d14862c0ac5676bc56350988f828b9fff01e5ff1a899ed423c531b84a2cce493d44ac6ff6fd348cbcd8cb4cc0d8bcbc4bfd2842b79a869660ec6374f309160afcbf684517450be2bc997d423c1cb97897fd7ade249d499449cde3c30fe97ed1f79fd940b4e8a45316c8523508f0b94c1b7,
0x53c29eb1c969a99bf10121883152ff355fa47c5051dd4b8290a3c8992c78c7bd78d10570c63f11508f1ce33fa60db9979b6c58b25b84a44bfcbc7ed6f5418e77e358e56e84e58519149b23551257a85891b08ffab173f8645b17f17fa4416f1c4a953c7cdba7865d95c71a1361ae1689005ca85f3b108b54b26a11e0b24d8572c898a997dc2b104718c54650b6c81950a4d48ac6a11e09cc6de98db3b83c893cce55892f4832f2d362f5653616e12ff303b79a842fb31c9adbf5d0c1c9cb06aa2936471508bf6bc3e2aa66c3524f79317f9a22cf35b7e3887c4d86a11e08bc6de982f2d9adc3b829124f339fb28951d8ecd54b24895629065ea7e5fe48a86a45934f029365426db6376ef12520e5ccbcb269e09dd47560a46b705174f0f02b20c592517f11abcf321fc607510e0f232d257149b231508a44e7ec851aa2b60b4501406536411ed,
0x159f32c6dbf63e150ba0907a666b50872ef71cc967850d558e77e35968579c7cc6756fccd73e65ac1d836d3271f76b945b17b327a84263209c8efcbcef7520625574cd4c9c7c4a2d17cef5694a94320099ad3c13916a62959d5911ccd0b8b3c28c73bf10a9cbd423c052285ea14a7833f511b6a00fd8f95f15a9ccd7848a867234f1f167ccb1b6a00fd8f8a3b43430b6cb3ea1139166413216185c3028b3b36d8898dc5d5082ff9f32c67e6db16401f7a49fc2cf2cb3e1589c8ab9613c45fe9e0526ca844a67a7c8d48a3dee391afa430b64ac692e2263718fb798e77e21528fa2d92d50d863ea105fd391632d6186051676277a44f731bb6c2ff508c0ff12887047b3c618cb4c8ec9bf1ac516af63e2bcfb4a385fea13109c8b190b0d6428ba636ce22a11e0ac73e6585fd72c845e98a997d8b06208011c63c1310c3645034988,
0x3109ac37373adcea8478678cc80597a794e4d26895e6353a540175423c237a59e9ce2732b6205c45eb96423d4cb17f28d20044ff718c4d9285d2330a0460f0461ff583b87fef4a847828da4df14f94d951f020320946d3c1469638a4a323064ef7202969e1ab0a369e19056b783e8a3a64f508f02fe4008e3189b2a4281183c118581b445fea11e18e45fe937c53653e547c080c822ff4f02936451b422217f29f52de05625aa998bfd255bddc0ca6b5a3dbef490ac592cb9c3045fe9e06de982fe64e2e584cb571cc82c14355df98ecc1c854d5fb1f7277b178babe265b3e39740139b4f505a3e05a9e2869db523078f8e6e9d0483d3397a785196c852355a11299c89cc8ba602ea78f8996cf9004f4e3efa721477527b990594c7f570d71c67468d74ce468c9d32d60cd55c733f1050d577e3852154efe91ceea2b6395327,
0x6c650f48561949d1d3c1789cd90a4753423e3aba101d194aa01d1d3c70901ce3a53a9d63f2bce82b72bbfb1f0d423c1a69b3db0ed685c76b881920138a67114f076ac7a76b450be360ba4f76a11e0d255cfb2641bfb759aace103fb2a786d9a26615dea1742f3c476372eca9e165f2e3586e6e32125cdff88dd66aaae73840f3c1a84783333d4f1a4db15dea090058dcca17c2e93b5a3574efba1d2b2016a271d19d2d78d5ea138480d137d972df3e1383732cb2d5e71085c2ff885971b9b890e92e81ea2e2799654e8cdfd842ea8b27155c5fe965f2e1b8983cabe656a3333c831d19d2d7b114804e4f7e75423c37d8bb9dd6349c42cba52a1cf8642079bff985d4dca2315b1adcb11508f0cf198d2565db94462b635b973a9e05dd65391210274f38bc2eae2360a0ff5a9e048622bf20a,
0x5c923961684e146e225413a3a785bb10cfb4c1b73e5419e07d7c24068bf0df6b927465ca72a5aa7da472c3dc4238539d227e15faa18b15159547ed775735feb196f7114a21c2ab9f6d1d1b3c747508f05fe5e260690a803edd161464f9d6fd6e55219d19b4633eba2618cde2b86b7a8c633a7cf4f1c24068bf0df6b925ca72a5aa472c108e1488afc58746c772c1b95bdbfd95c70adacaa3fe74747472c1b95bdbffec3856d3a3a843a364fb610799b950e8ea11e29e3b53e11774a7961999ed11a49cadb0e8cf969e0bfd8f5215058ba1f0d2e4f0901a24c56fbfc2c3dc5ca4716a9e5908e1593ebc304c18919ff196ed54c6147cd174e8e917d18ed21895bd189a10c46228ee5b8ed56eaf80314e30d05aa11e0dcf1076a833c165ca2c93cce5447c26065fff648540f8ce8c840b1f7a515850f88a78377307af1aa9bf9f1d1f19d1b3c94,
0x4e0626cc96291f8b6a177a78905585b142f8d82e5415fb8b26a11e0dccbc4bfcf8d21502cd2eb9c7a1054b6a3b8cc94eb2e5b3706e33327fe027730298ea711508f07ba0b620fc59f4dcc5c5925e25fe90a851aec6ffe66ebf4738b967042ec89ccfb45fd0bce973e1754270901a26fbe7172d1a71762cb37ff37644e67da2fe59274b9f164d423c1a6ee105d0870e657561e09f8bca825329e372eca993d8ecc63c1a8478059694d628bcb8d34ce62d46a84781717897fa42a07ea7837637ff3375fa0bacb9670423ed17f3fb3ef2b52258ab62ea8478bb51990e35da9e18f55acf0659c47c7647834f0b4a6b0dcdccb921d25e2dc4ec98f4fd6b442e85b6e421175423c085306ddb64f946e3cbfe33934f562ccaca6903eecc59283e6065fe42fb1839f8d423c1f297883eeccb427cb5a26fb5a1238f969e0f8745f86fb,
0x18f542d3fde0834c9644b266ea1c9b99f7105b5f1b0502e5fb8dfeec5923c6487435b91e94d9bda9a763a917f1ca84782a92c7d604151964d423c3f390546553508f0c7a482c729b53dd604298a24acd4cf81b0d4c4aa68960caec963de3c749b2b9645977c21c6625b5423c17897fa42a0c725d776f41bfe22a11e040a4532da158f6908f4a17c6c172975ecd0927f965a85826f9a26761488a84a92caab3e3fe9b2caf375423c6219f4a4532f818f691add062d8a17c6c172975fddb342482a596852a29dad883639508f0a065e25fe0fbb3541464b74c67594839377a192a4a84678d7cd2c6e965b0b66ff28362905ca5d6aeb0916d508f0a065e20fbb328c98ceb3d0b565b54208343e20b25e0d6e8316c50be360b94bafee848dfd0a6ed6c4a1a5f013b9599abe229e12c6e65fe5b314e5c7c690a8109442e1e32cd595689,
0xab569e6fb1f141cb44aeebcd1230542702f71a5d184a0cf0f88cce8ed69e337c4613508f020d0b7cf8265b1ea8eb5ba0cf0ec2e702a4c82f70f196f984a8c98ab44b45efa1268f4ff319693f46a57ca721aaea43c75762c954a9e2980cd986dd4654eec55906de98b703366e82b9a24e17e14f0a3ac7aa32833c14ee85423c6cdd02f9d9a8f9d6fd6e467466d5246353aa11e01f48e2f9065423c7e1503b166965d901f46de98b71c2dd15c44f715f90ab20b29ad38b16f56e51eec61a11b8f25cfbe5423c0b972c898a39f00629c62a5fe6aad0bfbe85973733eb42a65b44b1ea85a7f9135bccb7c59229508a045e47ad859fb07606e598d31869639483361674704ff2c6ff28532a824492d8a8478106876899d98f542e6e4ff22f23d99164b6106d0ac6044ff8e9e6ea1ba58871699d3e7cd8ab94d8dee76a8478
]

private def stream0_1 : List Nat := [
0x50b2814ffd4878ede6932dd68f68bd3a951f81d8b34b36a106de99a7033665a15a51b8f2ff8d3cd7d5cd1270ba753c28ca8efd8d7ea11e076547e18e77e5a5ba165ac03ebdcb4242a3748c6ce4e7a753c5f19f5a1ce94d7d72c9d91bfdd95274120b1ca6f58a63732b3381e06413b9adf4ea789055dc5dc84d456183a0a86d7caf4050d54c67b2a5b8cccd57d1d91afbc164fa4a6299295635b0a4344b159afd423c56de82f1f453c28eb1ebc1065971a9315307212009e44ffd957d8ea46a493f703534cf3706a46a6bfe1b893cea6a11e0e9572c87533cc87f0c64bafccb42d137368968b9d9a3da4dee2f1c08a43074b5086ff762c974120a6cb1d4dac3813732b3f7a49c05965be59ac821b5bc7735be9c8534f1d4d422dc6679035f419e0b2ec0ea21c243b0c51674b508f02ee76bc4331a49f9ac9acbd13ee58f3734035fa8478,
0x51678e84224fb8ddc82a16db9085694f1fee2037720a847837f2dd1e3bb1d29a69b3b619459e2acba306074b4f10b2cba1ca9a2d63ae36633633a87e74b4f062e50390fe4f0ac60bf71b99d2aa0890fc2915aa11e0ac69aa82516b2ecaf872d28c0c6322f990a95a8acf84390b4fc595f0e5a53197cef2215b4ac619d321b0fa4ad508f092f44e21a49f8d3c2d0ad39b0c857e6974502696503508f062e696b40fbcd3c3732d13a5689541b03f0a462f508f1d634935d187fcb2e74b508f06fe5baa9a9828df88d346069745026961f18bd423c1bf95496edd878fecc228134d28b597180eb8d98b58cd8cea1f940d146940940d423c6b020a8cb769892431750d9c308ddd8549843be228da8416bcb9e27c1d8a09b39a2088ce2b3140d3c15d95ad7878ea11e041a174e5cb2166a65f64a931ea8e91791eb5bf0146b209b011ee,
0x62f5092417309804f42db730c422676b2e65230da15b9bfcf32085e2eabb15496ebc456f4f0f73d05c562a94037f2af3739e1b169f72d2a4bc2c3771109c5d4b26c82ca71647b487615423c30880adcd35504a2d65ed66571818b9d2b61cf321fc42131b5a7d961482988502649e31c98bd490c84cad59c44f8cc4c5ca0509e7990fe7dc602637f62b7a8478614f321fc9d9a25a358ada464869a6ce516b4b8732be09887023c3020bb49b0a9b8f8597925423c1bfb2090e82b298e0585ef490adcd34d9ca2c7867e832446153c6dd0b1a9acb8f1f0aae56f508f0c265364134d47b28b61514c94ad8344b46a78b48b4995a994d9047f5894f051ac235d36be26d0f0f595e2b761531165d95f0e7c7d8b1584abac563fb60ca652aa661542370fc5e263508d6310a94dcd047ec7c68177b12a11e0ac74b3c2034d5416c3,
0xaccb1f59aca84548dffb29e640bacc67ccd02d130168968be068f6416937b882a11e05c4060ac2643619399b39a6ab5abfe60781b2cbb2be1c67e30221e0a40dec6367022ea847831764165336734d47bcc322a124860f729b158e0585b742cb3194acbb2be1c301e18db00ced8d769e83d337f6430a9e0d4d08cc6cdfd695f1e0ac3a1297bedb453731ba78bb1e297abc7826ee1b10a50637508f0c265364147b497e21a4ab9e6084aeec2a68962b307a7851d63d202733177b8ac552806fe55e6e66aa14367dcb4a60fb8fb127905424908184c027a1661965c6056e6ffe83550a2169053c3dc562a94037f2af0a1b1694d6487cba2c414402e30531b3172731754918496279a1c844e066cd12c566375d253158c169e05c4e662ef7158aa500dfcad4abcdce7990362d3ee5a5305dc7d893c5d508b26c82ca71647b33928b,
0x1a75423c2c9b20b29c518f53916618c84603e7a71be853d06aa82269685b435108870277f7b452878f4e6269d508f1146414e458c1d86211321181c08f98c38c576c4d38df679bf4c8afcabcfcd91a5fd8bb6295762b75d5a269d508f11437dfe4f320703771a6945dacc45db19d1915ed459220d1aefc529e1f060e30a726ebd6fbaeea84781e3bb16ec50d3460516a9a3664bf14a787c21ca9a56e7e23664bf14a78203335937b8ac5528056a55f7ca18ac6befe1f9b1eddc35274f7ca84401be5dccf1d39da945a88ce6f94f0b267e66c8a7dc72742529539515f2a11e0e866781a6905423c5f34e67d6871716cb964206c3273353588792319facb91060902c2c1180e04acd61fb28f90645d5ef7f1064ace9e14d5534bcc2a20c1320f030b59d91bf90574b04a629bc156b0dff213c3193015a30a89176,
0x53c31e980a0157a9a9b18e54b678acf88dbd1088a29b29559336180cf321fc31937b5a0c16bb44980d3c590de7e286261004cc4d76a86034352837c474fd93689e44fe3534f0c7a4834f3689d39e435342ef4f2539209ddab229508f17c8a3dc562a9402b52a32af991808d4e5c6b052797ca783012c763d718c06a122c9c618ef521ca2cc069e14d5b21ff18163d43286f78b54645c6a78718b1cef4d9ca8603c022131731b5831ff5f15fbb187fe8deb98b7c7f57eef21a131ba31becb1a0f0fede462f4f0a726bb42fb0246034f1c47c29c9ae9838c7dac144c1eb99044b1ea11e0d34d2788d953c7fd9828ba23e0d978860ff6539b00786109d04544e70e353c65cb226b69ccb67c8030ca18ac4b57ec3226dbef4a06f7898c3a14971a9a842cb5c1729749fc323508f09853563de0220fccd6c6f612fb186ae0b8cbefde,
0x1508b25a7aa521565bfed8945619ba2295c55d52954a84510e156586b63c2a11e2f85f266a5ad5bb3c867c685194e9508f05e25ea7f5f2a13f03b1658c8b30b5422841a1ef936b0b22e608c04e06c2a11e0c1564ce0483e90ca18ac5c62d5941fc6ea6059050b6cdf4f848af162952d8041c3d856fcc72ca6c823e6b2a591893ccaf6e460a9b181a25a353c5a45a4e6d5097c5cb2180aa4883a1988be2c9c1830d7ca785f98f4ccf73c0ad4abd4d780d8c72a5b3c561989ae9b7ac4d50d2e01bcb1a4424923debe266a192014d94a9b1e13cc818c9bdad060b5da25e146f2cc78261d851a776f0a78b273c6626ba6df54349076d622702ceac49bcf0a7864165337d381e01ed9e642ee2b52bb319121bcc9666a8478331d1e0692482ec61aa848683acc5c1879d286a500564c8f510f7222a862b1301,
0x1c142ef4f1dd142414f8c83262d3bf29f289693ff8f2e02432df68f68be0a847837d381c84f0c64bafccb42d168968b68f1869314af6bdaa11e16ed4189ee2b2029a95195793993d32858ef4c54d87b76a29e350c7a662736013cccbf970c6a676a165ff282a9c61fd731bebe414312079ac8765c62a8478718e06c0dd4aef50cc367d8522ddbd8df721f7168b44b45dccd1e5d2d27a8a84848c3751905c16a9659899b1a07c2d9d451fd382d584aa10bccbecfe3653c508abcafc4961560cfad0bbe5857344b46a78b48b49efa9e2a8b964301548b37b263dbb9ee0431550b379c86c648a0c8b7d508f0cc4ff2f5df02424a329f6e404a786415a9e0658aed6b461a252ebba9e02019b35306dd4658f4cccc5c4a0bfce76e63f8aa51070af93dc80443053a7caa1a59d49e29deab2a9554782a2a9bd225882354,
0x3398b799182cc446262a27d2714492fd37426325268b0590698aae430a3363e28fe3abdb18d30a441b90afe010f6e54882892412bae2c22d286772a78a78ed529c805dd9e6ca58a736cb0af0e7f0847f239439c055ac9e4c18921867d0cc728f9f6553c3b7cdc5bd5bb1e91a118d46d1ca1e51f345d189185df5328b1ff8c3e2baeb76347c14f0f41c176f9719f782c8996d6e59ac7ab9508f01036f4c5b819b319b506b2d0b1cefccc5c17fca0e74feb98e16e4c7aa165524e6c027a164395d55c4ef719b49830d603231f139b816fd70467782868516d184587008d7c1420d0fc136312e590c0704702b94f060ab71c0ea3e90ca18ac5c62ff94198fe5c1ba980c44e6c0571635c65c98acc54f0aee3c918ef4d64f14bdf6121c3962dc8c5508f0625cb2180aa4d6ebf31edecf770361a9a9a9ac480329187877290244,
0xa357206df914327b900a64654906a33e16a5a3242b84b92806fbe7178b9671465866242a8d24667599a353c689205fe7f53c1acc73bf1ca9fc5fe52350e65d0ea5684bb790d4ed52d567629ce5b91508b8e4370d3f71c8a84784055998b1115595fd0c2c6592c521b203e42489b0902f22901c25c92e52e99c2e2fe6e52138cf66dabc6c6a85ecf3cc7e7f19d54847c56c571f007f5423c2cca04a02912b22c55657f430b196568c86c80ff892240a291b0d7afea1c28901571508f07c3c2d1201725bed314b94e56703894bbf1accc588d4f30cca786cb306cfff51388dc35b5a12b75753c95992109094e6143798bb4c8bb2621f72190cd99433abae3ee86687a2f664a5d91f743343d16117d3143d803218a88cd9bc8c48d486c87c87538686ab989f49c4c88925f8b784c9ae99e3a264a4cd66327b267661b9a99c6ce445,
0x70a2407665423c37da62a00b967164ff86e3c8ea4ce798ac2bb1e33efb0127f150c925947865cf1f1b196f6c9508f0cc86240d2f31d99115595fd0c2cb27f1035287975e63f6516e91f15bd33ad2453439b8878512ec956439f2a9b252884dd00d01d02fcde6a7822b232a8243d3ccd115d8f29bccf25150c6247c6c9488e8962d3712ece8a996486d96c8ed82461c60d18d0c50e45ecdea3953f7563e131aa50a9fc7e1e5b1fb28d83748f8ade99c8a6bc7710f0a25c32b31443f7485423c10b8544348ecc88aacafe8616330ce4cdd9e665289954121e96632c8f2adea25a238d0dc4bb2cca21b21f48b65b26725b25d20d4b127d2714493b59947f6ac6a2e1553c76acf1abb31628d508f0db3c867d3e5583a3ff86e3c8ea4ce798ac51d2e741f565407f0840fa5de61e7ce4551920b1c8e453c543845ff50ae40cb914d4b46,
0xe61e0976d1aa11e37069bc8a78ba1ca9789d645b9b67510b48c6a64e764a8478e4105919f5628c831f5b7da03f098a471729ce9c29549115595fd0c2c348858732bad5f33f8096dc385127c94b619bd9296ed6e46876ea1e565918921b21d21f25117319b1854894c72594fa8f21b8ea550cf861e426551fb5cd5dd7fac65bd21531db27fd099fc65920f21b21d21f2051c28924d216d881691e4b669531fb28f8df4acc510a2d5d5b891e9264b7e6a7863d1773b5fc37db652ce225391d6c3c964fe38e1494c994332c928902a51a4e915d1aa71465841ac964a6676a5cb99a47859aecee9a71564c3995dbf4fff983d65db0c3c140262b7dab25873a5caac649e686fc9c522d8bd35e1f144b44f161b252eed8c3775ea78b24319c4c0f98753e6af58328b789bc38661d9b3bb3ad929ba7283fa6f51aaf42194f0291e5932b3de6a,
0x631f1f11ae91075de2e90b58d9af38ce9faa11e0894ec58f55345ac644436655e546a83830e4c7a9e331b81b9b94436b35385b883830406127e7f70e53c476244a5531e6972216b6954115a34036d49445ee7e76c32fe34a43143830612149e0e53c1128b5b3895b9d8a9cbc4c7acea44313c677411fb1f9ee40d494163e18a847e329f6c32ec4b49487c69490ec306de2e72f36a1fa88fd75df947cfb0eafda870e5480bc39508f0d92c532a781b73952f1848bbd3c482cf36491a7e744fb1f145cc0f20c6a80fc1c2a1581ca225590c8bd508f00b1eed40feb25da98cfa6e6ce6d4a6ff382021518fc5e29d29329962d4fd99203b3985da81f24367e415195c7ad016cc42c38f8f8cbe764a4c5fe0f8afaa278d0db28f7cf66d240551a4887207a049aaea320767cea354593880a42a8478e41a6b2be1c30,
0x3108150876244d2ed2a8268239f32c56ef1620d1cbee019b9adc5bee4015a47cf76a41f53c731474ad4aefec3aa8160a8e42aba6b5aba22d23f7ef0d0a2ae228708955c38a4271a6da65e2401695e907c70e394f038386e27093d00799fc51d1ca1c6a16a33b14116a96a71ca28ba2661b86caf11d89129549134bb4aa088e7d904d962fbee5a3dc32d49a11f317a00f022c67680a6210aae8933b65a53c15d95ad82010aae9ae8933b61a1fba8bcb23957b9a1742f53c1769aaf327856a5e1ca78990e61ccafcc7a2dda85a53531e1deac31ecf23d60181ffbd29842d63663ae33633a87f1ea623d0c245dced4bb658782f4a5a57a580607fe149e3d29e0411d5e878277b1e1eb2ed3f1b3950db4884169deaec15bc7ae7aa7b62c2f4a841e5c3a8c3fb6958cb163e2bde8761836f17bdbd4bf230a3e286eb0218346a78,
0xf8a1ba88860d6d440643ac7352974574d754687a543e23ca45342a1c2033341bdea161ccafcc621769e0b51613bfa472a73b5b0e50c9eeaf8e56b639d2a93bf512b181cc7618d4aa11e4752803cc40a15351615d42e6176ad3a77f48e54e76b6a1561c52e80802381373b33af4efe9508e54e7eb6a15431a8ccad46c0f902ed6c99c0e14473a822f7154b539d6b54b529e398a2e57656a8160324016532151c09badeaddda43422be8dad4a1cc3995f98c46a57ca63bd4ef561e28e50c9ee3c53bd5657d4149e7bd47825da24225e9521e26a53dc77aa28b1ffa00e7d1f15bea424a84781c3c8ea7fe1bb986731640140127c4b066a9fad48fbde3151ca782b52bb51d19093de5931b9738608929e2befe185a0520071008955c38a4271a6da64e5de2695e925c394f01f0e1b94824f2b778b9856a57680245a7,
0x29e0e96646a6e8240c2461e3c58732b9e29de910f049c8327031f13a9622c9c3ab59b533dcb14f0b1327412060762f14908944641b3b2be094d6f240f48a8b14f0502c7ab14b32b4b244e7208aa9836ef446f685541795cb040b77408876c3995ee8c47b9e94f1d01c1dbf0835d0e15c844b4e57e752790b398b5a3c680b52454f0327b8ad6e9d81d9c95084703eb90b8cbd508f02ee76ac7b2c6e0edf84112381f4b8c72969562468da1636358a2f0e2c52c2bae8d1270ae457517836e61d497a951b32a2964b42f7392e81b53c28e95aaa064b22f53c7206e6e112b1efe1508225e1ca847a0e2dc4f301adc9cf506770b1e2e330e6575a53bd277307afde580d90e3ff65ac068ef4a783b13c12b7226975ab2bf69565859d20487963ead97a47cdfeb8947d7ac7c43694836a5c5185,
0x15cc4e45966cead4dccae434fa5a6451adc69d1751330823cc365681779f3994b1a8272709ccec50e58
]

private def stream0 : List Nat :=
  (List.flatten [stream0_0, stream0_1]).map (decodeChunk 10 256)

private def exportData0 : List (Nat × Nat × Nat) := [
(857,0x28400002800000000000000,0x3),
(858,0x2800000000000284,0x18),
(859,0x40810802000000000000,0x3),
(860,0xc4000004804000000000000,0x5),
(861,0x6001000000002802000000000000,0x3),
(597,0x3001000000002a00000000000000,0x3),
(138,0x1a00000000000020,0xa),
(862,0x1c00000000000010,0xa),
(863,0x4920000000000050,0x2c),
(599,0x6001000000002804000000000000,0x3),
(864,0x2310000000000085,0x49),
(178,0x51001144000000000000,0x40),
(165,0x30009147000000000000,0x100),
(255,0x2904000000000085,0x61),
(414,0x384000000000085,0x1),
(566,0x80000000000000000000000000000000000000100000000,0x1),
(232,0x8001000000009031000000000000,0x0),
(571,0xa10101000000210,0x8),
(474,0x9224000080040000,0x0),
(575,0x9204000080040020,0x0),
(212,0x9200880088310100,0x4e),
(228,0xa0000000c10064000000,0xa8),
(229,0x204080092058801670083c3,0x106061),
(266,0xa00000009800640081c0,0xb88),
(292,0xb0000000a00065009142,0x2c18),
(286,0xc002600000026000000,0x80),
(307,0x4050104,0x14),
(310,0xd0106,0x8),
(321,0x70010000280100000000,0x2),
(296,0x8280110,0x8),
(302,0x800a6000000a60085c0,0x2018),
(367,0x28040050,0x14),
(544,0xa010100,0x6),
(438,0x680000000000181,0x5),
(591,0x602000000000103,0x5),
(594,0xb00000000000470,0x30),
(601,0x220008000c3026c0,0x260),
(609,0x280000000284,0x18),
(612,0x8010206,0x18),
(619,0x8300000000000103,0x2d),
(627,0x280083040104,0xc0),
(630,0x28140184,0x70),
(739,0x280082040184,0xc0),
(766,0x7001080182040184,0x80),
(770,0x7001280100000000,0x2),
(783,0x8200280082000184,0x60),
(830,0xf00000006020420,0x20),
(351,0x40200002442000020400000,0x3),
(784,0x280083040104,0xc0),
(593,0x8200210082000000,0xc),
(869,0x8200280082000140,0x20),
(871,0x7001080100000284,0x10),
(872,0x7021200100000000,0x0),
(875,0x82002000820001c4,0x40),
(879,0xa80000000140,0x18),
(878,0x80260000000000a6,0x80),
(880,0x190008010500,0x44),
(882,0x402000001010402,0xc),
(883,0x30006400000064000000,0x40),
(881,0x7402a8008a01a572,0x21c0),
(887,0x900000008a008a000000,0x40),
(888,0x642000006000a020,0x4),
(891,0x8011210100000000,0x6),
(892,0x290000000184,0x30),
(893,0x90112001000001c4,0x20),
(894,0x212000000000052,0x20),
(6,0x8210000000002110,0x6),
(214,0x2040000aa06000000000000,0x18),
(216,0x8008c0000008c008400,0x3),
(217,0x8001600100016000400,0x101),
(273,0x602000008010104,0xc),
(278,0xe00000000000183,0x49),
(572,0x20008000800080002000,0x11),
(578,0x81060000000000f6,0x300),
(586,0x8012000000000052,0x20),
(581,0x3423200100004190,0x0),
(224,0xc000000000004000800040008000,0x35),
(186,0xa10000000000050,0x8),
(215,0x800000009900650081c0,0x1e08),
(226,0x10200020002000001,0x11),
(209,0xf00000000000123,0x19),
(213,0x2010e0000000e000001,0x81),
(218,0x4010104,0xc),
(235,0x80020002000a2048000,0x81),
(180,0x10e0000000e000401,0x103),
(222,0x840000004100,0xc),
(236,0x84010000940111000500,0x222),
(237,0x840100000c0111004510,0x584),
(185,0x80000002c010c600c0151684510,0x141874),
(233,0x140091009100,0x40),
(221,0x2021030100000000,0x6),
(262,0x4004000400040000400,0x11),
(263,0x6480000000006,0xc),
(275,0x100182003041b2000000,0x0),
(282,0x82000d0082000050,0x30),
(285,0x4a00000000000206,0x30),
(258,0x4010600000006000401,0x41),
(169,0x6010c00000004010007,0x189),
(166,0x6012c0220000c000000,0x84),
(19,0x2010100,0x6),
(265,0x2002000200020000200,0x11),
(177,0x240100009e0191000512,0xc708),
(289,0x40124003a01b5000512,0x20c08),
(234,0x2008600000086008400,0x3),
(7,0x8813001000000000000,0x30),
(210,0xb60128018a000250,0x884),
(230,0x80009200000092001200,0x3),
(238,0x92006800ae319340,0x20fc),
(267,0x1065200100000000,0x28),
(271,0x80009a0000009a000000,0x0),
(219,0x80000000e00065008100,0x302),
(225,0xbe0120018a000050,0x200),
(264,0x4111600124204100,0x0),
(260,0xbf4020008e0101d0,0x410),
(272,0x720068002a000200,0x15),
(283,0x480000060006,0x30),
(274,0x7700a8008e2603d6,0x15240),
(173,0x8f4020018e108101,0x40d),
(287,0xe00000000000460,0x8),
(288,0x4108840000000000,0x3),
(290,0x4108020086008600,0x0),
(291,0x40001000100010004000,0x11),
(293,0x51086800d7000732,0x1008),
(297,0x9101540141800000,0x11),
(298,0x110400000c010030,0xc),
(303,0xc1004400c1008000,0x11),
(304,0x90004c0090000000,0x1c),
(144,0x81080000000001c0,0x28),
(223,0xa4002100a4000000,0x8),
(294,0x908000000004104,0x20),
(305,0x1f0128018c0005d4,0x14820),
(308,0x3b09200100000544,0x608),
(309,0x400b041200100001401,0x407),
(314,0xa80080048014,0x40),
(318,0x4e00000000000446,0xd0),
(322,0xc400000000004c2,0x40),
(187,0x16012801060001a7,0x601),
(277,0x3e01280106000416,0x1088),
(312,0x2900000000000085,0x31),
(341,0x540000004010,0xc),
(373,0x140000004010,0xc),
(405,0x6000008010006,0xc),
(360,0x4091600100000000,0x2),
(381,0x70009814ca20e050,0x3c),
(406,0x180201000000180,0xc),
(413,0x3401310182004300,0x541),
(415,0x1501540141804000,0x423),
(423,0x150138018e0047a2,0x24048),
(131,0x1501180108010430,0x488),
(425,0x1c0000000010,0xa),
(324,0x81080000000001c0,0x28),
(327,0xa80080018014,0x48),
(431,0x20064009000f4000600,0x1001),
(435,0x800100009a018a000000,0x0),
(198,0x14200000452,0x40),
(326,0x2300300a32010552,0x420),
(343,0xc00200000442,0x30),
(358,0x29013801880005c2,0x2010),
(83,0x1a0000000020,0xa),
(459,0x901000000050104,0x54),
(409,0x1b0000008a040584,0xc48),
(455,0x2a013c01ca080050,0x4104),
(458,0x428000001a000000,0x6),
(460,0x580290040420,0x120),
(402,0x60002c00e8000100,0x21),
(34,0xb20421000000050,0x60),
(5,0x8420100084,0xc),
(190,0x801000600000006,0x30),
(493,0x201000000184,0x18),
(473,0xb00000000000140,0x8),
(496,0x882180110430,0x10),
(448,0xa000000001c0,0x18),
(162,0x2200000000000140,0xc),
(195,0x10013041820082000000,0x0),
(495,0x800a81082010050,0x84),
(498,0x40030018a008a008401,0x1007),
(500,0x3001a81186010051,0x489),
(501,0x4800000600000006,0x30),
(35,0x12000020,0x6),
(479,0x80000400040004008000,0x11),
(13,0x2811080106d2,0x940),
(183,0x300800180010103,0x85),
(339,0x18800010,0xa),
(355,0x1a000690,0x40),
(66,0x408108030000,0x6),
(56,0x8000000000000000000000000000000000079cb800007d7,0x140841),
(73,0x5000500050000000,0x0),
(89,0xa00510051000456,0x1800),
(99,0xc0100000100,0x6),
(103,0x30018e008e008401,0x7),
(60,0xa0100000100,0x6),
(62,0x22008e008e000001,0x201),
(106,0x100000000000000000000000000000000200880180010245,0x659),
(147,0x3001880188018105,0x99),
(170,0x180006b0,0x40),
(408,0x2200300100000160,0x40),
(467,0x8c00000000004104,0x38),
(81,0x188000000010,0xa),
(485,0x1800000006b0,0x40),
(430,0x8c008c004000,0x1),
(357,0x80100000206,0x18),
(240,0x98008030,0x10),
(325,0x2d00300100000010,0x30),
(365,0x1c000010,0xa),
(420,0x260026000c000140,0x0),
(67,0x80002000200020008000,0x11),
(168,0x1000000000000000000000000000000000000000008401a6,0x80),
(70,0x102800180010000,0x30),
(346,0x680000018000030,0x8),
(385,0x1000000000000000000000000000000000000000280001a6,0xe0),
(386,0x100000000000000000000000000000000002000000020002,0x8),
(53,0x2100a001a00101c4,0x0),
(43,0x980086b0,0xc0),
(54,0x28000284,0x18),
(48,0xc10000008040410,0x4),
(344,0x9004c80000000000,0x3),
(17,0x201000000000100,0x6),
(152,0x3801a201081081f4,0x9440),
(352,0x818000000000120,0x8),
(394,0x80006400e00000008500,0x226),
(396,0x80006400e10000008402,0x44c),
(254,0x100000000000000000000000000000002e19e0009a4481e2,0x43c0a0),
(354,0x100000000000000000000000000000002a01e0009a5481f2,0x230240),
(96,0xa00000011040470,0x80),
(383,0xc00000000442,0x18),
(24,0x100000000000000000000000000000000000000048000006,0x1c),
(31,0x420a2001c2,0x70),
(46,0x2200220022000000,0x0),
(36,0x8801000001f6,0x380),
(91,0x90800000030,0x8),
(116,0x6013401620062000000,0x1080),
(118,0x80800000130,0x0),
(120,0x4a00004200000046,0xe0),
(143,0x280026e2260000f6,0x10000),
(122,0x2000a001880101f6,0x1480),
(151,0x1000000000000000000000000000000028007000b8000120,0xa02),
(15,0x884108050624,0x590),
(20,0x48200150,0x28),
(49,0x402800004110,0x10),
(93,0x16000000052,0x28),
(68,0x2210000000000085,0x29),
(29,0x1000000000000000000000000000000000006801380106b6,0x9000),
(1,0x800000f7,0x1),
(8,0x1c0052005e000600,0x3),
(16,0x2003061820082002201,0x1007),
(22,0x10012e00d0972e000000,0x0),
(27,0x2012e20d497bf000700,0x2008006),
(69,0x2001000038012800380000000000,0x7),
(71,0x10000000000000000000f0000,0x1f),
(44,0x1000032012c427ddf24004403,0x203e80f),
(52,0x22010c0040910c004400,0x1803),
(82,0x4a00020600000000,0x30),
(85,0x2016a028a16ae150361,0x22200f1),
(86,0x221000000050,0x18),
(42,0x281001d4,0xa0),
(74,0x201400000050,0x14),
(77,0x881408500000084,0x100),
(98,0x800900c100000000,0x30),
(108,0x42022400021624000000,0x400),
(80,0x5800100600000000,0x28),
(100,0x22009a008e000011,0x501),
(105,0x9000640000006400c000,0x302),
(38,0x90003144000030000000,0x100),
(65,0x10000000000000000000000000000010000000000000001000100010003,0x63),
(84,0x4020000a4082080000001c0,0x130),
(110,0x4001000100010000400,0x11),
(124,0x1000000003e012c02540f0001,0xac1f),
(128,0x10000020030479a21820f0201,0x101b3f),
(146,0x82000000460046000000,0x80),
(33,0x89000000000001c0,0x20),
(94,0xa01020600000000,0x28),
(134,0x900242003e0200001084,0x31c4),
(0,0x100000000000000000001000000000100000000000000002000800001f7,0x1e03),
(32,0x808000000000130,0x0),
(10,0x140091004500,0x46),
(39,0x4002e0000002e000000,0x0),
(21,0x1000000000000000000000000000000002e82a01106010555,0x80461),
(41,0xaf0a3001a6008021,0x1c25),
(47,0x22013100320100000300,0x40a),
(79,0x8200b100b20180000321,0xc049),
(23,0x8e1030018e048011,0xd),
(87,0x6600b4019f808771,0x10161),
(92,0x2600b40137008701,0x81d),
(104,0x6600b4009f804172,0x2061),
(40,0xd00000008020,0xc),
(37,0xae00b401aa000070,0x4120),
(78,0x120000000020,0x6),
(97,0x86000000aa0001d4,0x480),
(45,0x20082003041b2001201,0x2007),
(51,0x200c6000000c6000000,0x0),
(75,0x10000aa06000000050201,0x58f),
(88,0x22010000320131000300,0x442),
(64,0x20100000100,0x6),
(12,0x10000000000000000000000000000000000082018e010000,0x129),
(18,0xaa00200108000154,0x4a0),
(25,0x40100000104,0xc),
(3,0x1000000000000000000000000000000000000a000800101f7,0x1103),
(11,0x2018203820301c0,0x800),
(14,0x201b203960301f5,0x88801),
(2,0xa201b0138a0341f4,0x244440)
]
private def exports0 : List (Nat × (Nat × Nat)) :=
  exportData0.map fun (i, bits, signs) => (i, decodeClause 233 bits signs)

private def stream1_0 : List Nat := [
0x160b644fa0c36150a18851e96c61a15375c5858463890c697a4461c546943117f187449431aa07455393eb871799a7a1ce09e09698ede4d94de956ad46e23e095d8741c3775abaf650438998dfd63d3850fe689e661ad8e4a7cd14f565c21c741b192b9b3a45024c2b111f4a37be82551ba51b51baf6502d5afeb87c7cd8a80ecb89b8a9ee960b8bdfc6fe55aaa6cb28b88f526ee38b574b5704a39be76b34333d335e12d5d5042ca2468f32b1f0270ff04b5ec287f0ac6086a8146d5dcd0de67f8687ba9f520c356aea80137d0b2a5aa36897636e3482179951baa088f6e96676d36d56d98636df8338916e3ab449997c12c3ec26c15ac4b525feec7cf3e9782d4d7704dcfef2e40765d5936e5be1adc85996accc584322cc5a95a9afa450f9d01d0153e82ba57982b825825aa0724dc64283893af6448c3e997c49c0fd18764032326534cba2550686b7cf891,
0xa799c398f5957668656457b1902e6c54158cb0562bebf8a04aacd9106db43a8ec8ba90ccdfce954efe370cfd8f562655641b16070e20d5b61d4765914866c7acab0caf3fb3219d7b0a1a229f563e12c1409b196c71477d69d83d0cc86433aa0595fe3ccace9a6cc61a60ab32887b5aa07597b553d75ba78d2e86324f3acd7b0e8ec37f78198b8de76a821c4cca726fe9c86b53d787759759a3d9449604e47baa77f23e33f588c0f3ae82573a736224d5042ca24e2e68633541c3cec3f962c13850cdde768decdfd28e2f4e12e170e2e8b4f1d29bfb8bb8ab87a24e09d068e89354104e68f0b306a89224d50334ef813a666f43175b859448d1e66095125d8fda7d6f0431a7996713d93eb82581387f825aa0659431449761d0fb67260174bc0faff8f32b3a685e27d431aa052d4e1f6c12a24d7b280a0cf659c6096723dd53bf87d7ff250f94bcfee34,
0x1256a4a1f00e086de686d841da1231eb2adddb47f730f3157c9b03e5892bd9410fafa64c64e281af1eee62408be4313e561b19cfc4c24af632ca0ea17bc456af925c6fbb9876f2b5ae2111995c2e18cc54ad5f1fc7dd7cb5bf5c51a12b5aa0431659048f7610dfddf4730ac4337498982636bedaf8b7e56a3b256b49f2a0ecb23b2b7f0d2b822ce3468fa867540b0681340ea247e8998e7449eef4ab7eb830d2346bea8635ec85b6ebb9dcde2515f218f7173910d0f2e12efe78a9e45fdf6e42faf6502cae8bf9147997df3dd34c413ea247e8998e6ee41dcc173bdc5cb6041daa05b9d860754f61c689601c02cddadd6234298d08e1af6a0ed2e088c38a8d685e30e2fe90a2352dce86b75502d5c3ea18a24bcec38998dfd38fc2626eb23974279ed60bddadd074a4af4f0b9e6590c7acaaa74328e1ecd10667e31e2ea1d918f56d41d1d718fa8754215e91a333f,
0x5db54192eea42d7b280a1a2fe3cc94f9a7090155351acc16d9395d0bbc7075e07595cbbe9067c546ba87d25963b79312235ac7e250fe4b354039be25934358f8f9b150c48b26e8696c305259aa0d17f228fa2c62684b27e639418c16e96c259a122c7e25ac8dad8f9e5cb747855221495d1aebd94083711f3cbe712a6a165f257aa074563f39d2ff53dc43e3b8686df742c9d6541eb4d0c11ebca0e65acaa0d17f228fa2dce80ab06684fa7e6394194f6d8ac5133e78856eb6a16ed65f79d1250ba0460cd6e87d120e6fb1276b7422492ba0ebccecc6c34281261581751b79a1b61126bf91436341da2b57890bf1241d58a3e6c540f74b273068a278957f1f4cd0f7544d4483b541c4a39f25dbcf75eecb1d4ec4aa81c26c8702b2bfc7993dd345627d4830d2b5aa02b585975b448d1f4c4885ef1409a0ee6078a3a7baedb1343312,
0xf4ef0e33e3428424b35eca05a7d17f0a06853ea7adcbd6bb198dda9e5de8c5cffb09aa267364b260a5df6c7418d9d2cb96e9541c75b46346950f1bb6d96ac5d540caac7b04e6fe3870ca0939141cca20de7e21d4e1d9881503469af65014169f45fc70966570b29f34177094f49f6075536d87e8993ce1cd21543ffe1bb6d9ef51a518d73c59518e9c25a8d4ae506fecf353ac2b2db5498877c71580d72d6ec86485aa03052ff87134ee3ccdd0714cc7f0f266ff97757b5214c059e5213f0ca267ad7af305aa052d3f3d9a90b3cbdb4148f8f856267166966f5ddaa04851bb6d96ad7aea8a427e899ebd21691a518c596e25c75abaa04852575eb1eb1e535987ea8a427e899ebd2169e6569e8ee4184dcc3d44ea8194de4d8ecbbd63f1250f39b7452ff485ee0e3a9977d3e7c6d6c78172dd095ea910aa1f5eca07452f12ff3377095d7edd4c7ac7f479475ed219f48d641,
0x177c49d58cb61f4ba5d8f9e7d2f01755043897f99bb87d29c2e9285a7b91a9174d1cdd1af66e533733587d2efa2ef893ab2c465b768a43ebb0f9eed4f3a737765894ced70b25df5405de53e60b1275632d57987d762721c4c4e1accc50bc86e562d27859e18f82a1815261a31916734261167a56f5673196591d9a7984d85468f9e5f5319a585657a56136151671a31c53b3167aa0331313863e16656940b243099e53128558285a305761d15e4dddd6fac60b5ec871305331f5a721acc35b94cd61f4cdd030499a9a3f7182d7b282f6e475a10d964cc61f54e3474026533b34fb8c354de90f4abd6bd232232fcf226986d5040fb1f982b7299b99ac3e982d721d6ccc4cb5f060b5ecd17f0a053fc26e5bdb9064253f45df126af2b1271d97686b2efa79d66587166b333379bfa719cdf86ecc7ab2a686cab0fa3864b2cefd676b6e53375a5d9859ee23a92efaa053d,
0x1e318d0b2eb68912d9a57a04c97d9558f738387db1dfa2fdc42d278a2d35eca087d28326b59508a3a1681363934a840e93e9a1a9797960c6aa02e9595659048c625baf6a5981e11a97bc659d6a1209863e07fe0553c4a848c486c8bc724c3f1aa80dac9f6f90c34557235a8519978d00f03a51268635176f8db4bb8c55614460a862867e3550298aceac3e14e2c758af6503a8f8d9859d7c121a9c9fa566e8e93636a6311aaa0a4fac110bcfc6af6172973bdc691a78c631110cd27529e19c9319a5290bf8d5ecdb8785c65da443054314332edaa07c27e982ae2adf8d0982d0e1f6d0c28c260b5eca085975b25b28326b44abc684bfa9130e6078a3ac626cbe271a67aa0ba699558f739db0e1a30930d503c8a17bfbbdcb69c44c45b1fa9e941e7195565780f0e386f46a83042ca06a30a6986c30633f295da85cdaadb2ccedd30c6dbf066dc64c309aa277629f,
0x17f1e1a16f173477235a85f80b3a7807231a149b2af88bea81d154f54b7b07365fe32ee6a4f5aeb6f5e3957b281e06652d63976541514a5efe31a944fc6af6502898f0ac9bc0cd162e32f9639ba33cb3db79bb018df2cfad05a67e7f1220786bd940a2776098f6f2e65d8714a4e56c39b2f3ba0c94c3c69fe3c2b8eb963062ea8fe3c34a27db5289ffc7b776a84f6656a36e770bb2437ad48b9b4dd3e226235e5de8db5c70c5a4137ddb2dcffb761753a7bc9b1db29ac7b6bf6c2d2f4aa37db550426a89c3fa879cdeb18fdd14bfd4b7a0a8ee1f0aa5d5075ce7d95c65db57b20cd63ccd16781718e1d36d9a18b4d7b280137c5077626b1691c3ed9666bd03a4b66932289bb57b281d6e164a0c9ac96d12af1a6a4c82caf982611e28e9b026ed96fc67ed23c7edabd9403864d70b2eb68912d9a57a04d90595d9558f7b61c3a59559981381d341c3aa0,
0x1719ab8e4c93f5645a84875ef42d971d503d2921981d06ae4ee6de6c682c8963b3090ea80264fd89890c90ea0fdfedb0806d95fc59354045ed02bb2c7af8a86a0fdb15084f7fb22f4ef2c91e165379331895476509571cf61a3e7896c730477e4b754100e132fac4ccb2c892dd189d0736eb63cba18d54009be4fd098bc3c2ff61f1bcb262936547241644786878496c97e0fcc63dd659ea4f658ee1f4786964f2e65d87d82375bba0f22ca239b3db313a29d3b0097ea8ee242d0d6c724b707e631ee92dd7b19e5acc90ce561f48bc18d02bd297f32a2a01bb0d20a3b79d1a52bc7326b2626b7659140e5a618148d51050acb64623a92dd2c8c21851d6cd5c90e944c7853dd64de4e0fcc62571c96447ac996c563c28f0d43ebabb3cb598f098c45f07ff7360722978dad95f5d1addd6daec8c672ff9298732d9d39f79ef9ed5eaa30291aa15ae58b0af595ac6455475,
0xeeebce3b25db421c285b5b73673ed67f681dea758ecb6d2461941917b2eda2e5df0e286b7070fe260f0d66b2887670bd1d9174d5004c50ea66a726c601d2983c13a20e64c4fc6bcebd2347cf2e6972d67c9f16c921d5031e8f0c19adcffa5d285e9ee4865cb9732e9ed976e6158627264fd28709b6ec44189b1d5cdbc52869af5f1b6d48d8c95cc07e260ff82ca5e3f63ae9170c2441e1a25b36fc440a989d501649ab8e27e943be264cb7870f1976d7b216e251c5f65925ca5cb45430fa52f023902e9af65027b9abb3f8e3adb42a7e94384cd0eede6f4c9d5d3bc526cabc9080b3d765bbe1a47b1b196a9f98e54be483bec02be62c23b287e5cb5405c6ede7ba58ecc2c9a83f7fb3dd3d9cc2b28e87d936dc48649e8924b700fa902c60243ac10e6a44b75eca0df0227eb1ce22a0d90a57f06c52248743c299649e4a6542ca64864b6b263c3541e37128e2c9243,
0x103a74e3c6dcbc8b5476508e995d90475d0369f9508da83af6914ca0da4102e8fa5d1d6277281357367a1644fa6a802675b287361abac8fa0fa6a814ccacd94de4d64fb62433e93c57a553b2e31d93575ef1c287995e4eefcf211959d501e3bad94384c6ae6cf42c89f4d3a37c74a6fedc3c7aa0fa3efac8e21045b86ffbe2f04c78b45db0fa566a2677b6c8d8daee874ab363900e567540a7262e39dcba1ded505b181395d0e94c1c7201d1050e133ad9cdcc8fd1066766d75ec6da21de2d40e207cd5f15599dd159e5ccbb0465d2662c087b3a574159d5029cc38ba29e3a5331aa03db59b2e9539317309df6cccf3b8c41c3b974d1d21eee8385d35404865d27b2b31bf96cbc6efa8906e50e131b0accace9d89c86b59aa8279900f8b14bb6a81d8747752df2edf41f0b521153c7cc422b32b3aa0283c3a02d96e01e074647b0f1976efc882601a3,
0xf9b00efc3dac0dcda2a7b0282d244395c32b12b9307fc7ed22df95cf16c872bde33a8735066b7176c3e9ec9b3d1599b3b2eac9e5d0fa5da8ba39741e45945c71edf09d15806b2fe25675eca06f328709a2625fbb438db236ba37c981a3e29c9285e674e5a67323c700eec3f2f4f1c42639aa1e9d7c8ba37a2aa565bb46fb491769e8514d1745f5176aec66bb561ccb63c67d35eca0a3a16e2379c3897da899f4c3e976a2684c50f133ab9b3b7c981a16741246378d4a0f1664fb4fe6075a8427d5367af63b1b8fde74ed48077e9291b58848c746ce7bacb674761ec6eeba608ba2b1a2ab630c4831064d9ebd06b300e323a73996e300787da7f2d4211b39b3d6f87108dfc4d67d07ba74761bba26d371806ee7b316423aa03e96b379363b6537a52e33571c6b767f098a1c50d0a6c591fa205a11a06a51e34e65d8d0e4aed863fad8acc23ee3e241e9367d35ec807,
0x7e25a67b4039f9e1546053d754f2356c57cb76856f42bf2fd47f3d839b3f0c93cc7280b7bd562deae796b8cebd59d2d505b3b83c2ff2b3aa03bd7cd5338dad874a60f7467871d6e01c2689a20e02d107367e4f31d75bb5cbb19c6af650159c19bfeadc6cefc8113db2e345d3571c75b6b70985113261c6e242c5f67f2423653f0c9ef4e2bc8676c65c37e55029ca9dbe6ed0c1db8e31f09bcd42fa02e01dc6aa077950171abd941f4ada2908ae31489b2e21f88d2cbb9771c3c70470b66aed6e382828709930d87323f0c91dd7051e76e639921e9ed21845ced24357e529dbdcb2ebc5be6af79105dd8151e69b146f51de9646227f2772f8d88d35eca045d8453dd3d75c580d5d8bc714c50e134c8647e7e3f2a8e24345da6796b33576b714261f94742c7bacb67aeb1aa5e7b37030477d1e57cd1948619d5f905df95ec243a60e33ca9dbdc97ccb67ae82,
0x8337fd5ba044d9cf7711144cb45d6594c342f512b24db75acc72440431574925305877c75d33570426899f9582d98be4cdaa046936328109a264cbaa04a77199e5acddd4b7cb654353ad9e226fa01d47ca1e26d48c0d6ecb2d76396c0a2eeb7ab8363261d21ca39a3e8c68bbd502fc2ef0fb8884346941d28109a265fa9d04ee5026c281aa027b3062e94f48ba78a93f48f22ee8ba8067bb44598b645debd888acb1ec999e16b23cd2019ee999116a814cc5dee888aa7274cc1ee8bbd6f943493dc64033dd3a270e97663613bba1edcd1e9e6c2afa22d32dc41ace998ab18efb07b0cd8c74b5414856184b8d438eb6f8ec7af4a0932caf3af5bc58bb8cef3c50445177aa06796b35135fa1f71114718acee838d6e50e1335dcc8fdcd8e363f0e4bf51dec6cf9a82260ecf38d5eca06796b3718acee838eb6d6e50e1335dcc8e95d158139253fe65b5913a739b,
0x1a47be702d52d4e8cf59f27c8bb283817096a3b03539efb54e7d4ff6d4656a7bad4ee3354b55b00c20ddbc233d503f19f52cdaadb2e3ed0abf419a33c49d5938d3458f534ca1c26613f28cbccb5fed38ebd9147dffa56c522d06db8094d3af650199e1162f976169c14a51929b04c4ee4e4d1adf96046f7f8ff6f32b4265a7b0b2c5105533ebd83c28cf16781995f6e9bf43e976a2eacc37a5f65a65aa7b25072d094fb4fe60fca85a943108c8dfe519ebd940c7aa668cf743a253c38a9c984a61fd2b67dfc4452024a45b6d19e930cd5ccbd974bb7667f1c1441d3c4ef0ee32e01cda61d68bf8ff6f32902b3a65bb3261d3a0a04cc49dce9602c65c039b481a45d598b64b7de368906e7457ddf8bb61f472c6f50851b582d19d204a02c2b468cf42e62eabce8db42c3cf23698ad5076d743a7722c62e3c34d0fbf59c37abf57b281e8c785f850d17f1fede661157e,
0x4e45ca60f2828222887c674b5407b27bb3969c612ac7540dfa94e74317871539a26f93cddc4a070e343a5cbb4474b4f6aa76cb2f169e7541db1deb79aa6c6d6c307945d19e6f91c6b768827099d6c51132afc41bb1b640d37f046ed6eb86d36b887d12d3ff2c64f365b5bb1df36ba54b6c354147755fa2ed7fb59354da6eb6ed6ef37f6f154ba34766966f6716756011bb677541a87dadbe8fbf147d334c428da8fc21971bfde5c78b9f253a90d76c77b1b5b2e87eecfe20a3f4996a375406a66aeafaa66ca6ff6747a553974286d3fe9b3c19adc2ca7b25c6ff66ae7b638d6eeb6284c277b725060fb4165a3e13816eb6ed4efa71a17ce05badbb519ebe95b3efbe8c51a8cd3108ce9962cb0b67bb08694ee31c0a68b538240eb54b25a91f2ddd60307165a4cddf1bca68d1abbfd9eea53efc37a7b20aafe8b28b2d5035b8e351b5d8a14e5d6d30d868ee8cf9767c7af60,
0x1cdf266a4082cb8563b7a40d1ab9a9bfde09dbc1656240d379a7ba409b5b4164b7ca8a8ed48c4d3ccdaea8201d3f4dbf109e754074aff69fa133b7e21f11328a8e14af8a369fecb2f4a3970d2b7eb828fa3469035be44934374609bac166ef6f13a5aa06a33571c75b67f6b74fd287099a1451887c4c9a1db0c5236f477be4039b19f8dae8e56304e5c0b1acd4ec02d526d74cb7871ebf6438a696dcc02b1b2436baa06a363d16553352136b3a55795854813a3b0dfda9f7cd52131f0c4cad339183a95972a23f8732b3a62165aa030987153931767a889e6662b1fa25a7fe240a40d32eac9974ac7d50176bfdaa69abacc386fea72ddb0dadd6b0b540af2a965daff66aef26ca638eb61329ca9dc4d0aa3b2eee5ca8beaf347b2ac6ad3fc307d38f8cb94d64715e6bd941b86053c5e2ad34fe304e7c7540d1c2f442db84b32ab1b7cb7d9d2dd16637f669df74ca727dac0,
0x67f1c6b71028775b09b58289928dc6cb2ad868eeb5376cbbe2349c9285e7aca5a1588fddb0a830ab00e74eb53540b4ffc3453d81d4494dd504fcd879b3d76079c9ef5ead73c65d6868a85625410480781d2893458abd8a42ec7819963f2ef88d2724a179acad2bc917950fdc7beb1f5ecd1142d6579a4813fb521aa087174553d63ff88cc68b4ebba394d8fcb11cdb60a86587eea375410fac76b26f269024ae4c1eb49722753d63f34c43e99fbeb259aca8d9cfcfdc89c89ebd940f03317cc36c6cd83f7481af650217bfe9b3c19adc6d70225c6ff67b66af4742cfc238eb6cfed6e5f650e133428a0d264d0ed8703a8927da3bbde9f9034e2bc90fc674daea81bccdadf4e28fbff434c4265a40a2503a131fa26521cc51ca37a93437c9b5d764cb67ae3cdb8f61c53494bd19477d486b30aca39a8c16cb9a9d9a5fedaa59bd964126751cb6011bb67751ba,
0x1534e6cf7497f7cb1433e8f82bb25fa3d95697f13373598f962aa009a261912fc1fc7ca77f1c25a8cb1db27c3b7fdc66fff1f2b53f2cd564bf4b12250e2e8bc4ba2a68e3d8a25540205c6cff74a38f7429e866163ac54890e6fa5257d6f1561a50faddefe2dd666e8957b2802675789963f890b51c5f6688940e9f96257d65363b79375b7a52577fb260f28f5a80a469bc691fba2550fa5da7ba7b2ad27466265904872d625417ef6a2c557454d25f75b84365904a1f472cf65625695a158faf6503c0cd162f97628dca4b2a1351d1317d9a2d4c0ea250fa5dab1e7e50135975b65904967472da8c0238a712f4d8ca37439be37794aa821b55f594d8ec71d6de94a1dfee64a02b22d45a9a54dba0e3ad824cb3086f16b1eb2b5eca0102e37096a367f377ba353ef8128e6a9098becf96263481d449925693a331421acef9829e82c751baf650159f6ccf6a9b74,
0x210c89dd1486c72861a190dd4d8fc2d273a83ba8ec1fc90dd7121649521b201639201aa0ed925d64c89ff91f41fa9eba29a19a20682144c039a1d7b078a22b33995918433f3fdaa6f12162f3639d440c9bc29364904c3a3a335757d36b511598f164610ce661862191d3a06ab49fbd253ac8b1eff0daea0cdf08950e6f9b6ccd497ebd941ac333c0be61b7a101a9faf8aa053963d86d80de86b2a81f8ccad46dcee17ac86370d71f66767d8331657c31e8f0a999bf99aaccec71a1f61c4c254e530df95eca0333c22c5f2aeaec165aa08937a3ab359b8599bb69b5cb88c321f450e2b0db0e26663d3173098a5119e4cf405ee360a20164777195a51bb71b7c53d18b29b5eb146d1251343b938f1f0d76e42d6ee4bacaf6342b3f92f9d1f10f74bce19f43481d3598f94efe19bb64d4ff73559f2f2cf8adf2c5f4aa0863e3e85770ca2ed7fb3573a3aa0,
0x624556c6457215a75b18559d7fb65dcb8fa4616bd9985642f9efc5310443632912c1191f8d016639cba146eedb9fedd44126592371cb4996012151bb1c56256275c1185185af651d0b7130e65b3f79db516b1fbd500b49c0943821818e5674305fecd8c64a5e3bebc6be7630ceae19fbd1ab9d1a01fdd7f3647035eca07b963d2879da03751d021b3029d9fbe61590be7be7030c7d18a11010a46506960cb9fed96472d8047157056f6c621ba2e5867f109cfdd205826f1f6accb7201d4acfde9e2d9757bef2e7909ebd87ef773f0dac7ef5ec54f307b01fbd4d8fc0b1b2b7070fae7cb5ec679c3996d675644f67fb37a0ccbe80780b8a1488e29a42ea1395b8ecb6c2e68be5cb474666a6ae09fc639bb8c1cd23e53edb020ee20648d3a92cee6086ea81e4ca1d8ed94c95c7acfdc7fc7f4c0436c7aa7301bd0855591867f164fb62e553b1d977745f1fda4c32013fb54d497,
0x5c4a82385a53f77cfcaf65012fa24133abc4c3fab73fe90da178bdc32e2a3b890b17d8d18b4a413dd3f66cd0378fb4d252780740d7bd5996575bf310c19e1dc54d90a4904857b276d45ac347455eeb66af07ffc8f85a53de17c110a75240d6571e2dfad8dc434637a8a7715403c0e9a144a14d500c2a7e8b482157bfd9bcb366df00e55f4b32cb209403c0ebc5944c1f9a157d406ff3a1062f86cbb9742f8f201c65046a3a6f1a31bc98d2185aa03f71854f74fd169e8157821d18bde6217f524f317ba65b59dc38f6df96c478db0bde2132c52be0bdd4059f6b2de1d00f03a3234878d49d76d186ee17b45917bafbafe6c8f7ebd90a2eb646f985642fe20526c8abef8ff77f27fa19b2cbd29488e5a14ae08e2957d32ec34c33b6c442571ff260fda45957d61ccb6b3aff79732e8f191bd7b27680dd4157f40614cd4118e6ee2151bd3d96f5704626c6457185a5af5b1,
0x7abe7a96e8337fd3d98617f9ee9a3a53a88ebe933752347ac440a97fd1719d197dd176c3eb3cb798bd8c1dc43fb748b289bf4f75bed6268b8a9b28587f687f6e26c8705f72910dfa129d623593a3f8c38d82e2a2a13eb2fbaf628abf0b655ecba2538feb64437e8cb8d668db31329249a0fed50240a84abd98142c76cabd866666ff751876cb8994924d0abea8158cabce84370e2612cbb970fe9f49ac8ec3fb5742a156b3eb3a2721c58e41855f4f3f8a939a3ba0abebd94055e576306ede4dacb6b230167da9c3da8c49238a6875e76305a561d98752afaf60ec68e292cdba3ee27f4d936157d10df087f59772e1da08d66dd088a7955d02549d8dcd138d05471fdaf6688a09b64375ec26d65b59d741d3d3cf7b4635b249281a65c3fb540a27742a772d85fe3074ffa6ce2f7540a266ceac6b34a474871317a25c5540fc6d374f8897a36d7,
0x15eca0753359b062c744a7163529391dcc25a8cabd96f0e33380b32b40a3363ee39b5ade014ca6ccd8ea4eed7acb635a85ccac856c322c3631d59dc8bf9d4d57c0c2991df60f619b186757aca66996f0e65dcb878cccebd907f97197ad9a0518994c8ce6c78f80bd23b3363898e466ec61892106c89655f464e0ca18764eb4ea7002fa8563b34561553b543db48766bd8db666e3b51900ccc924abc9948bcd0a1971ad5406aeafb086c76ca6f27166893a18ba53b45c38d139e741a9b60cd458cceb22ccafd7cf55029ec0fa06bd6c30bfcd4cc44e3076ccadce6b333b74ad2f3d5eca0b0b93d19017d935efae2e7bc66c87f4703b26eeaee94e6ea7ba74871317a25c5541433523e2bb357f41bad2dd066ec377183bb9d83306ea3b35ec7973af6796f3593183843ba31db29bc990d9efba21158bd36ea0aee66a14686fb6fd8b27129d5ad49d6447669e1d985d0954bf9e,
0x280408e5427eb3d5eca07e33cda6e9f112f464161726d726bdf12fb6db6fb72b71bf29bcee24936ab3eb5cb6ca5850d0abf419b3cad276a2c3806676653ad8617fc3ea08b3d475674630665e76307e75a75b5413932da71849dad1d69385874e75b4503df3b1aa040344594183d11117439b3a5094b4d5539a2a81f59d6d55a24d38ceae8d5cd66adcf536d8b2983e9c88c019bc30bfef90fa80a2c3503f567f1c057b2839eab0a51269c70c2ffbe43ec04b6d8b2c3698bc38984d119e7536c1ee23b82cb4b8029170b1bb71171b71571967aab62cb3df65dc00b0a0fb0ab6d80af6501ac4e24c6102957b282845064d6106b5452f8295f2a80bec60f9e87d35a07d5fccbcea62c744a76a53178716a3a241fa9ebd6c1c9aad0a0ec9c79ea6db3373a9af61acb31f6b86b6db858b09c8ba74f602d58713a6fcafe37a39681464212653d97a575c5ccd6,
0x2de8bbd1fa9afac6b289b1a2ea1483d8ccc2b095db0d5ecfc47ec988ef0a24466161d2db1f720f462fa8efa59a0f8be8bed5031fa9ed20ea824a7ebeabe26f0ef8cfbfc89e8534793c8cb0a87ea7eb5410c83f65740959b4fb58b45da42114ab518fddecf2c6411a9daa1beda10d0ddce409a2a54f763b3c3d42dcb16377396660ffe059a77654b49f6b3749ce1c42c5bfcea2ffbe3ef94af40f0e9ef570562d95d6f6d21baee438556c64573bbaf650312e69c43e9549ae952b1f9ddadd8c3c962d95d666ee848f0e02f30ac45d936dca765b2443eb1bd2571ff1fb26245952d3028bb8baadeaf7b4c7d754107f4342facda80c2d48efa787540f137141fa8098eac5acdbb49ddd4e4c031d3ad1e31d55e95bb5b919f31da5c95cd19f1a75e93adab8962e02f6e5616bdc55ec9cbfe4a180b2dac69699eced3543037831e32f7b6239a3dda4312b777153c0cd163f1161a,
0x31a4075eca81d8bf5949c05d222ea9b8e5d507c48ba772a4a6aa0275af7a3aa710c6d502dccae4060c9e2cc8dd231e462ec7ef225672c54966d4f7454857a2eb5ec45de23dfb51f9fcc5265224221f1bd1cb4195c718d1753890b55254a98145d45bd71d1d5a621faf6502c5bb08dd7721cb3298857c807cd87091eaa7ea3b910bde91407f85080b177203a4f763b5b90853e61e80b3bb45dd12cdc3d5eca02ff7df8a56c5230f492a09f7482f24063748c792f198b8be959c3d4a76a7e3dabc63beb82cb7690cf8b9a8b86435c623bb61901d3c216bb8f4c7b687541e41b417179179a15f5c365d17345de232db029ec2fb43c63aab83c30cf8afd0bebb08dd7721cd0ed868ee2eecb67afd91a5b729d96cd21113ed814fbcfad0e51961e15f20321f22522b6214911ed87a923d24c7b487e887c80c8852c480e85cc5bd0ecfae91755926db94ecb64887d6c0a8ca8fa2ee8c,
0xf129da6aa8688a6c7de9b4d2cd0abf34c65f50d114db4d50c2ff8092cbbe688a56014ade48c90bc993c58e8bc7c3178b75c61a7389a6a3558617f9669a8df1584b2cc5943c3ada5869760d726e628b8ae2af650138931840bad508d44c5712bdea4ed3715360c58e9cc4772dd5af6e214dc54db675252a537148a57b281ad5adc80719fca1dd6e03c2667a64c2253042a514342c3d0fa2eaa66406e8a76aad3ff2514d4e64b4dd8d0ed868ef714f07dc1843e40e72b0a241e26e0932cd234ca0a8e28ea710ef96cb9b0f5102b30908907a4c907d71cf06424ff21fa769aa1f9903d7b2a076307e5e66c28065270a2f0626e40acc23ee41e9363ef440a40e4c489205ab8ad265139507895c7fc983d292b7153b4d51974c0c75478d0f57a48d6d246fb4aae283fb8aa8195c80d62dda76e59b53778383fb898fdeb43e1d55075bd7bd203a064f072d66566cacd06,
0x2676103e95bac5bb4acdea47626bac5ea872572733270b741f6bd9405ff0c8172cbbe2b0aa2b6ca392b17d83521e393a5396ebc4a714f59447557c57d467c69d854adebd9403ee522b36ed2743441377c945dd87b24703e94d83ed7b0bfcb2ef95b14895bc9290aaca4685d1463b6b3221175b8ac0b36e2af60fb9ac97fc30b34b2ef8ac27875b14a95be5258c5f24a4b00bcac0b2e8f078d29cc2de2585781c32f18cf966d369b6ab6c910d199ba9a53a89a6af65034c5c692b02676117888480c9c55a6fe31b1f74a115bc1fa028fe653b7f51da952d22ebb49caffd4f3ae938d1da9b6b31634d7dda6fe22bbfa9e866676a457444a442ea63eeb379732ec30fa54494e44348baed274272b44225a21f36d58b663b49afacddfc44345ff0c35f2cbad887e9a62033593551f769a95a4bfd58480ebd941710fbb4dcf58430bfc99cb2d586f85eadb28c5f603fb333,
0x38fab9997d22bfc58e876307e5475d2dd4a763f7956e07cf5a5623aa3c7072c225af5eca0175a103ec3e96b9809aaac5a49c84b8dda698b37a91339d8b08d74db6e6af9c94aadc9e90e8a7a0fb5eca09e030c04d655fcec60fea055666f484fa5e80b4a751180d7b281254ce6133b08c04aad8be90c9d4f7523037891e180d511da4e84c9ea83cc7629d2b12b36fce26ed05994e731180d7b280b65e876a5aead22eb7f178bb1d76780c621809ac9d8c1faa7b179eed52c0acd2e32d3116bd7b281254c62f267f3309f9ee24e93d768180d7b280d55254c62f267f3308db6feaffa9e7a730c6de957f03e96c901952e50c04aec85c235507daa02cb29b6c341fcd404aee485e6b92b9a33e34ec2a57743aa3c6b72c2ab7633e5e75b84a3d3986365b34420d8af4b3695a4adde9cc31b2b7a569ff977d754b62b7aa00a3313a6e2af6505c4927212e3b0,
0x2d7a114adca0f4dccf2c61719ecba79a8b6bd0a8d64d547dcdce9b948e29b6db6dd6e1351a6d371f57f5733a459ee4a568bfe05ef859652b5b1e19a8d093845d6855eca083d3cb18602bf583179a59339107de48f9a6ae3dac23a1351a5f92cd0abf5249a0b8dbeddbdbf517752301a87d2d7b9369a495cd5ff19167b92d7af65041e9e58c26335549171d81ecdcd384dd2d7a9e310f6498ebd9400fac770fa4c65b2f45692f12d351952976508c45ae6aa9268b062f267f34e0db5becd8dfa4e37407daf64f18865b60c5e7626b2e42e4ae4f743857692d7af65016b93e9809aa931a4ac098ebd9400c9e310d44d64ec472ea055666f485e27d27daf65024ac1a099dbecd4566dda5926fd3a458c5ce4e886a35ec3b11cba8179314d46bd9406aab16922e3769b053759b267a43b183f4df2932ab35d35f31342be36273980d7b282e5422735196d3,
0x2c294ff8af60ed82fc519009249cd4654a499690b66587a736b0798ec6014d3c187f281e3c6c1278b751ddb8b66d30f18ecaf4fe2bd9cc3494d762f0619ac05baf12f2aea6e314cb609ebb2ea3ba1ba1e8f18b98b79e4d82a0fd96e026126c14c94cd1e99d8c029919ebb28cf0b34f4e81e1d55a33d7af61a5a6bb17cf0846656b3d3af6585cb7c49346359337355a825d4c775672479b4c885c7e284e1616b97fc30caccb68cbccb60ffe10125af4b716bfdc9714ac7ae5be37383d4c96db2e33cb187b2e9edaff757b0bfe05cb2cf0eb634db0b9126b17c1e8c0f23014ba934c884d36a3d617235734b1f724daf62051b05f824d4ed4e1df2d1b4dc7d7ee7861f7317fdd5eca087d07d40a36089277cda6e3ebf6310e1817abdcb17ed22de63f938555b7e7064d9a069a5af5ec295b0b96fa0f4f2c61319aa9719ecba7ce1b5d315b6c1f6a07c1f56e
]

private def stream1_1 : List Nat := [
0x2916e83d3cbf1982e32498174fd3d923a929506024934831aba7b9b9c1f8fbbe8924e6163596eee3d8857315bf6a47b22eb2d924d43e9aa931a0d4c76a670fbf71249aa9acb12780c83fd10e595e952a52914d4f74c0cacd061d9a4aa07212e32495411c9fa4934e4ae4f74769a39925354a0eca8c988927d1c2ec8926bd941c050f032c927fb1e853fe4a522b996d674e14bc5414f63c82077d74d74572ec6249a83f58d65b061ecba6ba3630c483c8323b35ec333c22cc916cba2969bb3eeaf6369b8f945929afd30fc31da99c3e999e11632f355648ec6a0e8aa8aec9856320f7f15eca17dc65b0fbf82e371f688f585cb7c492a17462785bdbf5bec8e9c150a62d0aa822c744e58162dd74c5db9dc59b537d1522b58b7d7b280b65e85e360aba3b49c2b24f427a92e6d32216b95f851f83593a92d783f3b1270b1c8656a53f05691cb57f80b,
0x5392d0b20e4e4f2dda91bcb2438a157b283d1b12e294a85b1d93cd8edc34939164a7537af8c24c5d10f4ee1cdb1797eb659d8b66b2e8ea8f1aeab0696c39277390a58b59bd14f01857b5f52dd8c439ee5928b7a2bd9461dbd1425b829e63d52248db42f7a157b3cd5f640aafcd5eca0438618c3952f57ca9014af6285b1da94b714dee8736e4e5b23c4e34c94ef8276254298be8aa00a7a19858eccaf64e09c98adb798a4c963b4ed6db3755b9b04e363f78b35f830c621cf7270b16a151ed9eca2e8dcb1afca74f6d727543ec30d8cbe5a5250b99edacdbcdc7571f9ccb243d42a4fc4c1b4c885c7c9c69a5ff0fa596b94e4739735725394f9001cdc5ccf6d66de6e3ab8fce65921ea1527e260da6442e3e4e34d2ff87d2cb72555b04517f8a3a92d727390a2c9d51edf129cc2a8203ca1c263630894ca2e6d30,
0xb4be2d287dcec4d2c9cebd88ba64ef9317b70fe41119fa7295711379b8eb2ee5cea71e1d52655671e36152b2ff9d22cf2bc32f18cf9150de958edcad4a24a7265ada6408ac9c489688972190a3b135f1f7da534d90aa0222dc6faa4aa466950abd9425c8f363b69910b95b64991c1f9d89908b3666db3a933929387d4019aa638447abd91edf129dcb69610fb98f3125c8ce8a30ed9028d83f2652735b8887ab1ea0a285a94a71b97453765d8b0ea8f1b8c71132d6409cd6e221eae428d64cdcd56a123564099476c851269ab940f7f695ec91b68442f722512992ea85b1da94b3db717e39bb02d9961ed9319d89a5939d7b3625c0a20942d8ed4a539e66e5d14de2c94ef8254252e4cb5982712f96d5ec494c37d1e66390dcac21e72524b7450a1f58ed3b53256e5a1fcd836562fa30c1c9d92d48de47142a27660d461e,
0x13eaa02653992a0f0c2dd75e26a8dc63f53d0f9f055ac9f689f467e4636d265661b202df94445b9f84a3e819f571328f1325b6cdd49d42ec968aeaa30ec1457264b6d9ba93b686c66afef2d0b35f8fcaa03177cd251a379d49921c0cfd48c7aae436f3929ecb938dcc950aa1f7cd983d55757b282ac314c26724b61128d0998e430f392911116ef41be9d0b938e35222a2d3570cf94c916a43eee4eb16748b3ca9157b281da4c9d45ce14e8e4e533454a51aacfc22bb19faf6502d15cde649651a5334219f1f73b168d498bdbedbf4cc7479553d651078754e64155f15f51a75757b2821f7cc6826da9d3502a16870939cc45a676a5b2f4391ec9f276169d7b28166d95cc9dda474545ce1593de24785a75412343ec31684e6532445ba846fa742a4a621c3e6ac3ac08f2855ec28d19f75322407270f1b6d595316b6299a3b52d940528da,
0x78b1bd90dd77138854d44c068a66185ef45a70cda16b969d132a2eea45e34667c4858e54b5e8a6602f688bab365a75eca026709ac0aeea821f7cc7aac4b98d54b1c8e22baf6502015dd3099cbcc2c8112c30a6502bd90fbe636d2999e030aacec7204564e390aa063b87d2992bbb028728b0994ccd85a77476945d6496354d596df93c3d8c4a06ba2ba63bf632e595dd13ec58784ca62691c3a02d96ffe3d8b4dda563589d934a969d2c8999a9b9d88f19ff9dfb4a8efb1140cd57de2d3af65013c4ce4ca5e80b7a138915b179d895dd41fb30d64a66bd9415663b57133a0748644fafc753769e21c2a050f0994e649f694ccb76a881454a5b2732fcaaf20145ababd940444a772b02675731da85c3ef9b31547e48c4f3d1a145dbece8dfa455461d93eba1cda9b93293e95078a6b07e616cbb541d51e338aa94dc4f87072aebbc4,
0xa66c76fc27d8f133c1ffc5c4a3a163958f51469d8ce099c99ebd89be6bf3c28da3db2d7a3899ebd866781cab17a2e9d8fc51eaf6504788924d1eda6442e5664667abf1d8c1f990a014a946f4a6c4ce8087d8d8a94b65e87fe455eca02f13b157f6416573a459e558fc9443eee158ab58efe8984636af631d844dcc3200122936c2b0c6c774b0e75014b721c302952f140187d1f7295af4146c3e9aacf2a1a229d28da1f728d6513014e16e946d03c732cf99ed459e0c9180d7b1b6cea4a4d3161f50067a98e11d2aa01dba4132051115d821790088b7128980d5864ae33932f34132b83f661ab915798cb4f567068350c303339af650630cca2e65f5eca04dd62fb98607aa65b49f3b43634fb3572d7f78b3517597478c7556f4caea1f5686c66075e82f12f722b80b65bc38b4d687b585313dcc06b6e242c7fec90f0c068ccf521f7,
0xc7109906a5bb1d436aef0dba568dad1c5c30d38f4d60c6723ff255c90d9c3e981ad13dd3e53eda46b61738b3c0587182fabc7a8078e61d5417173af60b98f9b50c288f88f49318bcd84d7cb5f89a826581314edc2e7451ba817326558d3338585cea02d66d1746cea80ec77c4df0a2367e687d80ba3abe786dc375dc7aab32ea373120b1fa4ea50ab39220b2174a5e4a87dd3e4584eed6867230e36742e64ca3c58d8586ebb9675d4490527528d2846cc61e861db1cd7c1e399b2495c5ac7a4983fe7b107edc92ab1bc4173173a6515bddb8f620f187a078e616b65f3d898cc2422c4e30e67239afad2077cb6c5ce970510c5cc5ad16c5ae883d155144f6c1910ca569a5c50d32986c320f47728dada146937d7b15c323398f1379116e25132f3414f729583fda47a8d953ec8452b3b0a0f6d310b1fc94ad7b0d758bd37f886f7c4cba4ca3c1e31d55d93c11c93eb43d295a,
0x72432f40c624f0125033b8ce3897a41e189b1906465e8f61df4415cb33867465d21ccea58d65b064f0f62bd04940f44770efa20ae599c33a32e90e3374b175f32bb20831893c45d5351df3897a41e189b19065feac1a0fdfe59b3d585988b17835503f0b65a445cd8973280b1f98ebfd4796d2a2e7541834059339ea932a2ec28dcd5f31fedcac39b20520f1bd2571fb21d48dc1a8a95e8946b37e32de1cd6ed227b60c5ae6670a30b107ac6a618828c1aa80ec49bcffe145a5483c9d7331fdb18108eab3f0c1a96e221288b9c320fd90595d66c747894742cb1672b0a28c4f74fb216a0d95a44a37183d20f0eaa0b90abd9413c62030af7cc556091ea9669dc794598fc7a41e41741319b19d4660c6720c8c48d4a5a91e91fa5d906bfc4664729568ca4bf7f998c8a48b58ad88c88dfea6386a52b52a52bc6ac6a688e46c48ed2e52fd2f5fe1a966322922d62b6232231a9a,
0x443535406c7737bdc2df408a7eaa069ebd9406730c530c91a4bc4fec4154956c90a4fe07466676f42ca9261edcc1a811657224f339305cc74666b022db64e215330d8fdee14088b493ae6a7fd3678898f517b978c059155013b84ce83e5369b8fafccfbccaa0b273089ad48071add9fcaeca1d9e36308c05164a7368f1098ed4cfcd0fb830d48d896cb2cf47e29ab489f1da44ddd8c122c763f9e3dda8098ed929b1da34f8fc53768f778e66cb3b183f3ff65b6cd3d9897321eadc8d39f28e61ab39a86dd897318eacbbbd4d2bc70dbd3fccaec82ed3b70e8a9bacd8d59d8c1fb1d3c1cb1b1af62de8d3bdeadc95887cc7503c3aa8aa3574f033799fe2a57e29a8cb89ba9b8cdb2ebdd94b9508d4d7b280b55d8dd8c7e32f583458ccf07f8a94b65f8a6ad2232ea6e336cbaf7652e5438350f18ea9c4337433707e32e7e2ca338078e6695413417,
0x1add306de289d885ebe2cb8994d150c87681659b6e0e0c3c85ebd94172b02026bdf108909938f65690c3dd26519fd9a8c6c64234db64bedbedcadc6427540ff6746e42b8f7ade3652c52c7a36a067dc95c9c846bd9404a240a3e63f60912a93dbfdef8bc08cba50e4d6416a7eb36b48618191b906b48a88bc6b667f6b7851678a3750c729ebb71078de8e494a8f9d434a7bb6c3aeffe41b432af1b2860c249d64175ec85b8861f0d65aa69102d7b282e5604964d7be1fbaf6501fc42e45cac0761fd26bd48bc4bdc59830f285d92d07ce8b627372b6db71b6fe0d5405027c2873610abd94042c1ac0807f49af7ce81f333986518be2f13f8ccd315b07f57b092c89d1461f33573533356c0f9d330d8fdee140894e939b6c7cebd940ef1f3061a91a73573a33b183f8112ab2933632706dd025f4f1c1aa8070c050eef533069c69e864a6,
0x3054d22d2ed33d91328cfe08644ef82a3d53d9b78e8d715eca0098a1cd973135f0024a76ff6416a7eb865759b1d1a3a1654358b341df0c14fb38af21d719d447e0aa086181ad1a45b2c644e8d716f27e91c796d9eda2b8a6b767ffb33c51aac34cb93ee8e85b88cb63467b0ef906a1fbffb6c32349eb876a28e20d65d5655014497c6988501c453508f79048f88f29307fd307ed5ec21777bec34e7466af022ada762aa65561b5795c5126a668d83ede0943dc9a5c1541c4e053d561a461fb70dead8b6c3ae8c28b68be323c1437a7b0e4a298ded2bf9aab2bea0361d163d64f1e06d4621920990595ca24a2fec3a23ae3beca6b82ffacc5b1e78e8d5fc6f7f84caad68a63cfb55019cc30c48d251388344f14fd501d110bd7b28010fc6737310bbbc6ae74666a763023d0a8156dcd5ec7090494edfece8c87485cd968e85b88fea183091cbb599fcdad5e,
0x7154058258ad064b1c51bb4154251d12196ec86a37b39b1c3643e7540a2676ab8736e52e5ed22e5bb81e1201c7789ed3fca1c647e36281ce5fc1f1cb9975e0a62c723c60c3897a4674624555067715106a666763e35eca01e578198c3cbe5803df54062f28600f2d199a83824cb7a21df58d5bb7a15cbec0aa8ce90c9073955032d3929ca52bd83ae796763dc2abba03081addde2c127b6bb1436064d865268eeccaa83b8a4a6e11060e88a6951b76976991d7a265ee150e645cda474eaa0283287b960abd940f47126d67566d322168f71fe635ab959d5991c3ec30ec5fecc8537c1208ed858b2d4ad9dc8b18b8b2a80902c6db16586d30916550141920e7ce1ce848a4469c80ab2a22419bfeadd1ee63d18f9908f00e6f884c9cb85a43304322e8212ca938281227b7fb3f1b28c8d10945582339365216ccff60b0cf9eeb8ca2,
0xadf0e109b02bd9d668f71fe635ab959919cd9d18f08f79d8aa9d13ad5d66c77938fb7c38c021bb61e139b6cb6916cd697a7bad454a2fec76ca6f4aa23e1ccac88c9990c37533721a8a94e8d99ef2028bfd152dcac07ce8cd22d2a80acc861ba99bb02ae8a9ab271621b56bdc55015295de08706c3995916913f3314e695697a787bf70b271f1f3c36a714b63eaf650511662fd3e72d5346a50d1f15fee297e5a75a7e9eaed964d5354efe27f9807855f74e53abd9410fa5da76be6dc025d61c288e64c4d2274ec0a78be54e554e16781d88dbf5abd94172b026b1c57b283ace8df1da8e0a05963a73996053cd225f2aa6ee2762f01d7eb51e3b2d0b1d3c35b0196a3b5b9583948f993fb97d19cb646662b79ee8e2e91656b21bcb997478d83586c7245fc674ee4715ec3b51fd6c95bc7955ac714421b7c8d1e6c86062729b196c77c714f63b3,
0x70086db269a8d43fa3cba0f2a80c0467d95d5ac994e83a2437c256f31759b1dfa2306c1baa2bd9236cd46541368f99ecf4086ffe6c87f780617d0a58165dcb8994783c6616bd3c03898e467462455418833ff50f0f6da75d15145422caad7d0af65013a22594d8ed80577821c1b08e54180deed953564d3fcec6036087f9d05912938553453d3057fcafab224caa8aa0239509fa4753321881bcf2be8c8dac9f7feaa02ed7fb357239516f163db294ee10dfed5368ee242cb22a8634690819378deaf638fb3eb69b47f31cacc8ce8da4c784ec5a5d54c122ab3119a1f7cc0c56b2c1fe360c84a4d44cca3b33399b8ed4f26b06b3ed36d3e62aa044152f59b4e2249cc0c10e0aecd8732b227e667fddb2a6ac9c1fff13fcc06257d289b61a29ef5a8a95b4c86c131db29981e9550d4edfed537fe85868d210326f7fd5ec17f35757d3b136b553ff886,
0x11640586b309e029d54f368860d15de087032361f90356468e45d53b21728533f900e3bc4f7086a76cf608d8ff6a9b4742cfc2b2272f0c40d20b190c893e8609fc8e578ca9ab26762683c3742a1cdb48b4ab4bd3c695eca0723201c779c75c87049ff3253b44b4eb2255a4ca68a4277aa3f0dad034aa0257260f5a4b913a9e9a12a823aabd7af89a57b21f4bb7cdbe723201c779addc84aef049fe090a0d9db5434e6c33db477d1140fe4b07b0d839b29319332aa0efabd941503bd78198be6a1474761f0fc5506c160d42bd941b31ec825be1c3a1d89c5392f9336faa8c7dae16e1ee266fe6ef167457b0b7cb54cd46a746fa8c516503d07532653a459dc620db618f875df5199b2de1da21df60f619b186757ad514b31e3ca516e850f0f6c7ab74ee6cd56172e8331c868ce4a3c3db393dd28d4ada7b2a8d9a8c3e63c30b56b,
0x7b1f66b65a19c949955b65b48c91b3da5d9443041eeb526a92e923c27b30bd366ff4f91c7012cd5a018eeccaebc2ca3636911934b978980b4cf64394536596d0df55013bf263b4131f903bc79025c146a29aa82aa087df32aeb1a9b0d2781f207963ddcf085b6e3413d5b0574e094d95d66e6c3a3fc63a02c6ac994b9cd2bd940685767aa65e870c31916b05720797a967929945b2b9103291361d177a144af602ebed1230d2bd84e9c310a4caed03ccb5b6c6e78582ba6c093bc456694cf6d66de6e3a82b2700b3ac3b1837cc76ca6f266838a7421f73847b24230c511ee99cd1c503c7b252cdc263b6539495f470cc74288a0607c2aa02653a458a86130d6ad66afc066709017854ea6b264ca543d93dd86772bd9163b156bd17f16448572b04db2a5500e14e5d9540ff6a9a746ccf78d95b2da44a0d9ed2e182b34a44ca74,
0x3ff9b57b2650fbe632961190209a6655403ef3275f31b7893094e5218fd945015d966e9602532af6199e0ca2c5e809957b2818ee1f7cc653325112478d8e8dcac7e1f149b6eb70cdabd940b71109466cece576694c18ab3098d4a1fcc41b1178978b4cd2bd8da6d1ee56d26646d2e76307e39c0f08b1987dcb3dee401a44da9a655c472bd90fbe63d57820783278557c15eca07672bb34e076563f3cb18384e41103bc9fa47129ceda82a328f2f4d8aa5375b1432b93ed3e458ef6b86b92be63426943c63aab7a2caa0160e1027e92997abc547097c0d8da4464d2e3ae366d328bbc4ad8ffc72adef78f2cd8da65a45a5ebd448e9aa5e9b7bc38395ec664320fd354f6c8117616e23ed97e8b2a83805840ef27b9299458245e9b3a08ddd663f66350a3f82bd940a0fd632f184595c5ea59f4880b58dad8a4caae49d6a,
0xaf6505c91054af4b0ab0c30a9850ec5ea2e40762f125efb116b978829726473208c76a6a066ff19348f99c05a5d4d6010a6e5ef07f7b32ea998cdbc2c28ffccccec4229da49c6c065d4ccee8b3a6d8553c797d903c5ef07ea6e39da44dd944129e29abd94172ab0c30a9850e405efb117b2044b72a990231dc3e9fae4f08b199fe2eb2d1571a472772ae4040d8c1f8c8f6c9f53e2d1b95025c894c1294cdd7de26e44160f2b547f8fd5c83f37f8413eb80975968eb9b8e0e7361147e1a92673f51ad93e9d89759689edb7022ac15c4a636209c8aa036178a1c91f9132a6d322168f72b33d69332369783f3b11c32184140994d91054af4
]

private def stream1 : List Nat :=
  (List.flatten [stream1_0, stream1_1]).map (decodeChunk 11 256)

private def exportData1 : List (Nat × Nat × Nat) := [
(1096,0x22000140,0xc),
(1044,0x210960200000000,0xc),
(1039,0xa40000006000,0x14),
(906,0x1202000006120000,0x40),
(973,0xa01000006020104,0xa0),
(53,0x5400d0000c004100,0x48),
(414,0x24017300320142000300,0x4022),
(198,0x22013000304100000200,0x301),
(162,0x1200000000000020,0x6),
(237,0x220004e2421242004402,0x8007),
(534,0xe00000000000150,0x18),
(487,0x3701b00100000136,0x1d41),
(535,0xb100e200ae005172,0x8061),
(536,0xb004660066004000,0x0),
(345,0x2401a00124020022,0x81),
(525,0x960042100000,0x70),
(547,0x860006820000,0x40),
(37,0x1221096018e010337,0x9c0c3),
(298,0x100010001000000000000,0x0),
(435,0xa400000000000185,0x71),
(564,0xa0080000000001c0,0x38),
(646,0x1ae000000820102a5,0xe31),
(648,0xa0000000000001c0,0x18),
(722,0x840000004100,0xc),
(724,0x2020216240024000000,0x0),
(749,0x10000000000001005fc0124010000,0x2321),
(577,0x6b27111570154c2,0x100071),
(299,0x18e0030018e000400,0x1),
(334,0x400000000000000000000000000000000000840104010104,0xe8),
(389,0xaa02a4038e070032,0xc1a1),
(321,0xd00340172010140,0x208),
(395,0xe7086600b0004180,0x400),
(178,0xe7086600b0060186,0x2001),
(374,0x400000000000000000000000000000008210000286020020,0x208),
(303,0x9401040004009001,0x7),
(385,0x2000b14556003e001001,0x40603),
(14,0x6100b40061001140,0x284),
(179,0x100000000000000000000000000000000000060006020000,0x20),
(224,0x1060006000104,0x40),
(4,0x800000f5,0x1),
(236,0xa0000000000001c0,0x18),
(249,0xa0000000000001c0,0x18),
(267,0xae00e000cf200150,0x15008),
(278,0x680000004e0,0x20),
(279,0x1a8050064a000010,0x400),
(281,0x100c0284000000000000,0x30),
(251,0x86000000a2800050,0x94),
(335,0x602000004e0,0x30),
(368,0x200400000050,0xc),
(300,0x9004000088810000,0x7),
(355,0x7001040500000450,0x10),
(392,0x900416008e010010,0x112),
(288,0xc400000000000442,0x30),
(373,0x220000000140,0xc),
(401,0x80030000000001c0,0x38),
(371,0x8000b600b601a6010771,0x8064a1),
(407,0x1e00000026000530,0x440),
(412,0x2008200b201b3000321,0x10409),
(477,0xae00000086010440,0x204),
(481,0xc600160006010430,0x1188),
(482,0x860000002e010000,0x99),
(516,0x82010000d2018a000242,0x1204),
(517,0x2001000100010000200,0x11),
(528,0xae80300102060000,0xb40),
(549,0xee00b4018a010000,0x4c25),
(560,0xeb0a7401ea090552,0x1232060),
(499,0x80004000400040008000,0x11),
(35,0x24089001000001c0,0x1c0),
(434,0x2200020100000160,0x30),
(557,0xc000000000000442,0x18),
(563,0x4280261005e0,0x120),
(570,0x10000000000000000000000040000000000000005,0xf),
(344,0x2404000000000050,0x1c),
(338,0x4402000000000420,0x14),
(545,0x6400600900000000,0x10),
(571,0x2400710900000100,0x80),
(590,0x8600160006010472,0x2620),
(594,0x4404000000000440,0x14),
(613,0x42801a000000,0x6),
(239,0x22010000820405c0,0x280),
(393,0xe0002402000000000000,0x30),
(565,0x10080600000006000000,0x30),
(616,0x100000000000000000000000000000000000140108010012,0xe8),
(624,0x1001b00101c0,0x0),
(155,0xe404000d240104c0,0x3008),
(615,0x100642800a050000,0x9),
(562,0x1000000000000000000000000000000007c00100524010420,0x3204),
(630,0x1000000000000000000000000000000003406100524010000,0x801),
(645,0x26010284860405c0,0x800),
(654,0x2000000000000026000281860105c0,0x6010),
(676,0x1000000000000000000000000000000000601000306010000,0x111),
(677,0x82002000820001c0,0x20),
(686,0x1000000008000000000010000000000000605300536010007,0x7000f),
(688,0x2401700100000420,0x0),
(496,0x4680000012000030,0x8),
(691,0x1080000000000010,0x6),
(705,0x10000000000000000000000000000000006012005860105c0,0x4c10),
(465,0x100000000000000000000000000000000300186010e010000,0x889),
(632,0x16001e000410,0x120),
(575,0x2605820400000100,0x198),
(274,0x820400002a04820400000000,0x264),
(655,0xa605020400000100,0xc8),
(699,0x108840000000100,0x6),
(729,0x20600000a010000,0x5),
(417,0x620170058a060010,0x410),
(464,0x2004820401c0,0x80),
(100,0x500000000420,0xc),
(110,0x620170058a050010,0x412),
(177,0x401000600060100,0x60),
(43,0x60102050c000500,0x90),
(112,0x20102050c000500,0x90),
(302,0x10000000000000000000000000000000000002040a010000,0x25),
(313,0x102050c000500,0x90),
(436,0x604820046000440,0xc0),
(416,0x204020026045204ce0107d0,0x1c8050),
(255,0xd00008404000100010100,0x76),
(369,0x74004e0e6e0021d4,0x18021),
(497,0xb000a200b3200180,0x220c),
(530,0xe4008000e4002000,0x1),
(447,0x60084604820405c0,0x0),
(506,0x10000000000000000000000000000000b4004205ce2105c0,0xc8830),
(265,0x42021030403040000,0x0),
(282,0xe0004000e00001c0,0x0),
(494,0x8408000004c0,0x28),
(193,0xbe005405e82001d0,0x1ea10),
(208,0x108040100000100,0x6),
(98,0x4480000004e0,0x40),
(188,0x200020100000160,0x30),
(192,0x22000000820401d0,0x100),
(268,0x840001080100,0x18),
(352,0x81000000010801c0,0x40),
(253,0x84000000010801c0,0x60),
(380,0x2000820401d0,0x80),
(382,0x108000000010,0x6),
(418,0x900442808a040000,0x4),
(470,0x820022018a040570,0x1080),
(441,0x420282040420,0xa0),
(342,0x4c2207205c6870552,0xc8440),
(408,0xc000c000c0000000,0x0),
(467,0x100000000000000000000000000000000000100410060000,0x20),
(91,0x1090000004a0,0x28),
(226,0xe100140,0x1c),
(347,0xe000150,0x18),
(172,0x4280000014000030,0xc),
(209,0x920480040020,0x0),
(468,0x1001820101e0,0x20),
(471,0x8008000004c0,0x18),
(473,0x5000000000000420,0xc),
(150,0x40000000000000000000040c000400,0x18),
(175,0x401010c00000000,0x18),
(469,0x800042009800da000000,0x0),
(397,0x1a009900db008380,0x1800a),
(476,0x1200530053004000,0x201),
(480,0x1601000006b2,0x340),
(5,0x3100920092000700,0x201),
(515,0x1300920092000700,0x601),
(505,0x2300018400000050,0xc0),
(186,0x47b24418c65000552,0x270008),
(500,0x100c0000028400000000,0x30),
(174,0x9000090042004b00c100,0x1807),
(189,0x10000d04c20ccb00c546,0x28006a),
(187,0x1000000803100008101,0x87),
(245,0x700802100000000,0x38),
(170,0x100095842b25f7000777,0x34380045),
(197,0x10003704b325ff000777,0xd0300045),
(228,0x1200b100d20007c2,0x2408),
(196,0x4439e9104c2004313,0x42029),
(258,0x306802400000103,0x145),
(262,0x1000000040055000000540005,0x1f),
(96,0x100000000000000000000000000000000000020410060612,0x200),
(185,0xa100050,0x8),
(250,0x830000000602,0x28),
(256,0x1200120000000290,0x50),
(270,0x1300410806b0,0x400),
(311,0x92000000410805c3,0xc11),
(337,0x5000000000000420,0xc),
(271,0x100000000000000000000000000000000000000000010000,0x0),
(327,0xb300000007b2,0x290),
(176,0x400408400040,0x18),
(346,0x81001300000001880191,0xa09),
(357,0x211000002420,0x18),
(363,0x1210000000000181,0x2d),
(376,0x800042005b001900c100,0x2007),
(3,0x1208000000000181,0x2d),
(85,0x2000000000000000000000000000000000000813001b040020,0x488),
(402,0x9208000011400103,0x245),
(304,0x3001130000000000,0x3),
(167,0x200000000000000001000500050005,0x83),
(423,0x100000000000000000000000000000000000020500040602,0xb0),
(440,0x120491040602,0x0),
(61,0x20000000000000000000000000000000000000000000120012001c040472,0x2ac0),
(293,0x20c8c050602,0x68),
(421,0x140108010012,0x68),
(451,0x10048c050012,0x34),
(490,0x1000000800180018101,0x87),
(132,0x2040000930c0183,0x9),
(139,0x1a00000000000191,0x49),
(182,0x2073000930007d1,0xe011),
(87,0x601000011040193,0x511),
(235,0x4304a20143044547,0x5055),
(161,0x3001020411040020,0x20),
(291,0x20000000000000000000000000000000003001080490040452,0x1180),
(27,0xc010602,0x28),
(57,0x1c0006a0,0x60),
(58,0x421080000000000000000000000000000000000000000000000000000080000000,0x0),
(1,0x800000f1,0x1),
(13,0x100042900420,0x40),
(26,0x100000000000000000000000000000000000000100010000,0x3),
(135,0x201000b0002,0x32),
(80,0x400400000440,0xc),
(83,0x2010000410a0022,0xc0),
(84,0x24000002020,0xc),
(81,0x201000011040460,0xc0),
(97,0x9100120091002420,0x40),
(171,0x5000f0602,0x188),
(183,0x50a0b0002,0x62),
(136,0x240000000002020,0xc),
(153,0x100491060000,0x0),
(149,0xc200410806c2,0x400),
(273,0x2004200d14c07e3,0x21),
(305,0x4004000000000440,0xc),
(168,0x30100000000010c0005,0xa3),
(312,0x8204010c06c2,0x400),
(92,0x1010000004a0,0x18),
(45,0x200000000000000000000000000000000000000000001241100191070000,0x1401),
(206,0x1004000091060000,0x0),
(295,0x4400000000004c2,0x0),
(12,0x12080680,0x28),
(39,0x12000000421005a1,0x209),
(317,0x604000042100440,0xa0),
(331,0x500090040442,0x80),
(348,0x8210420,0x4),
(362,0x4400c000c1080000,0x40),
(375,0x5000000090040442,0x80),
(378,0x400090040462,0x80),
(384,0x5000421004a0,0x40),
(405,0x1240124808080000,0x90),
(406,0x601000008080000,0x1c),
(411,0x1000421004a0,0x40),
(415,0x1241120008082020,0x110),
(40,0x58000420,0x18),
(51,0x100000000000000000000000000000000000801c10162062,0x1800),
(383,0x1401000011040000,0x18),
(413,0x1000000001100110111,0x87),
(180,0x40111041421842000000,0x0),
(194,0x1000000001641c318f3544557,0x64007ad),
(216,0x1000d000d0000442,0x0),
(213,0x80504018000000000000,0x30),
(243,0x11004900000049000000,0x80),
(217,0xa0000000000001c0000000000000,0x18),
(173,0x100001010d748d300698a2521,0x530b0e5),
(184,0x100000000000000000051004100000000,0x20),
(201,0x13001200d3002763,0x2011),
(200,0x400001c0b00430005004,0x1007),
(204,0x8000410000004100c100,0x87),
(212,0x1108011000000008101,0x87),
(214,0x11001000530859002000,0x1080),
(218,0x100000000000000008011800100000000,0x20),
(230,0x1008011000000008111,0x8f),
(2,0x200000000000000000000000000000200000000000000001000000010005,0x33),
(9,0x242004a0,0x20),
(11,0x10001000d0040462,0x0),
(23,0x200020000000160,0x18),
(210,0x2200120446110560,0x1210),
(219,0x24050440,0x2c),
(86,0x36400200e20125e2,0xc280),
(94,0x640004e0,0x60),
(181,0x10a0f0002,0xc2),
(252,0x24012102,0x18),
(257,0xa4400000000021c2,0x140),
(260,0xa20093280180,0x24c),
(261,0x80003041c600c6001401,0x8005),
(264,0x10000000000000000000000000000000000002000a070000,0x51),
(269,0xb0009004e0002442,0x1),
(69,0x32410200c72125e2,0x20381),
(266,0x1200ef0005e2,0x4401),
(90,0x1000102515141410,0x505),
(221,0x44011000000004015,0x8f),
(10,0x1000000000000000000090007,0x3f),
(104,0xd200cb800182,0x401),
(127,0x3441c201c7005501,0x10409),
(82,0x30411001820401c0,0x0),
(133,0x640004e0,0x60),
(199,0x20000210a70025e0,0x40),
(46,0x1220421000000000,0x28),
(50,0x802100008a440140,0x90),
(54,0x8410540,0x8),
(152,0x80000000000000002205004142010440,0xd04),
(234,0x100000000000000008001800100000000,0x10),
(143,0x10100000000004a0,0x18),
(148,0x500000000c000400,0x18),
(166,0xc2007441f3003000,0x401),
(241,0x14400000000004c0,0x20),
(247,0xc600b201f7000521,0x1001),
(248,0x2100000831a01c0,0x0),
(164,0x920000006e8101c0,0x1988),
(126,0xc010100,0x6),
(138,0x200000000000000010011001100000000,0x20),
(76,0x8000000000000001121002018a0125e0,0x14040),
(144,0xa2010200830c25c0,0x800),
(190,0x12102200820405e0,0x1200),
(156,0x10000000000000000000000000000000000002000a010000,0x15),
(44,0x200000000000000000201021102110001,0x281),
(105,0x22000201ee0025e0,0x1000),
(134,0x2001820405c0,0x180),
(63,0x50c000400,0x18),
(31,0x12000001820125e0,0x240),
(129,0x6100000830c01c0,0x500),
(60,0x32001041820405c0,0x1000),
(62,0x820100002e0101c0,0x5c8),
(64,0xf3007400c2001000,0x11),
(47,0x2003000000002402,0x8),
(55,0x3203300106052401,0x409),
(74,0xb2011044860105c0,0x4810),
(89,0x200b20042008a1127e0,0x60190),
(95,0x2000000000200000000000000010001001100000000,0x30),
(103,0x8000000000800000000000020132002201820527e0,0x1c2090),
(114,0xc00000008010500,0x4),
(131,0xb2002201a20525e0,0x240),
(0,0x800000000000000000008000000000800000000000000000000000800004f5,0x707),
(7,0x100000000000000000000000000000000000020102040606,0x140),
(16,0xe0000000682,0x40),
(34,0x800000000080000000000000001f0064016b8127a7,0x6620621),
(38,0x80000000000000000041620542010000,0x451),
(28,0x8000000041004100c100,0x87),
(8,0x1440020900002020,0x50),
(18,0x200000000000000000001001100110000,0x20),
(6,0x800000000000000000008000000000800000000000000002000000800027f7,0xf089),
(24,0x800000000000000000000000000000800000000000000002000000800127f7,0xc089),
(32,0x4a200646,0x120),
(33,0x16011200ca0927f3,0x110c45),
(15,0x3010602,0x18),
(36,0xc0184010c00004c0,0x0),
(17,0x800000000000000002000001882127f7,0x21889)
]
private def exports1 : List (Nat × (Nat × Nat)) :=
  exportData1.map fun (i, bits, signs) => (i, decodeClause 263 bits signs)

private def stream2_0 : List Nat := [
0x52530083e61f5022bf30f9d9464fedb8acaa17dced502936d2354ac5d27f328c628cd40a625293b4bf9dcc6a93c5d33b5517930942a98c3ea0530e53fc28f8b44afe99062aca554e63fe2cc944c3f9c9ea57f42aa32f9142d9d3b666c1478aca928d1fda0ed52836a0455e55aa74fad40a76cb1e61e76ea77518a331f21146ea334662ae7234e4b2a753429dba814c4d1ea50c4d58563a968b59504be4fd29eb4a773ba8cc015fa8cce9d08a0ebe517657f44e2a7b4231ab67187d4eea31464c168479ca2257f502933d5cf7d44d4284c022519f5871a11b3a3c5e161fd4ccead58d174124a353b500c23d06c89bfad08a9ed5b384a3531347a948ed3a772172759392d9d5171e33b540a4c4564e6540d41bd5cf7d46c2de1cfa6feaf0b3b41c93891362914f5b94eacfa928ceda988aa0526a856418ab9d5d4490b64afd3be7698d299a87a84d9a129749878f276,
0x57f51573ab1671ff3b02457ec34c4d1ea8cc6aaa0fc520f42345f4e674f48659647333b528c9d4d04b45a8cd4c4b3dd4bfd0a942aa0a9a4162fd4669868d55413f9a11901a6961aa4cb2b4c33bb236f2f297422506a826287f3a961aa05269872bf4e46bcfab31b22d12d7e7351465868d53f94119012bfa61a77646cbfd02cee61a99ee1fd50586a1567a99586a3eb3a967b541a11612c89ad9eea9ae48e415994c296a1167fa46322fe8e2bf4e46b942b3d97edeca63143fc6eb3dd20fa13c3fc56d4c4d1ea8cd21a0fee1466a6acea5465466a0453e83ea73ec961dbd096515a6a650b15ea6519a814eca3330f4834fb4c27f73badc5617dced502da468958fe4beea94fb4b2b2ff3fa47530d40928c0c04edc6a95be22fbaa520d40b7e3a9e7345989d04ab276ea04e4258258ea7738b5e47e3c61fcea5c9dc94c3e9869f68463d4f142be546e5ffac31748eea41519,
0x198d3df2b0a11a2f26b635594f5cfed2c4999634d8e356845506376a051671ff3ab3eb30ea3347b1ba949579ab8d52b59c5f742345f4173d66ca62519aa093a968b9aba812b2a85f72af53131bb1ab67508d17d059b29d398a3768ea5a2e8ee346cea11a0b3653146ed49a48e4168463d17f46e5077b748c548b1a34a32c3506a8cd46ad9c7f34234d3202a3352641d5953fb6619dd2bfa4535c57a9fc528c3dab0d53b32bbf0b0cf7b05f0671aa7325f28cced54db4bb1ea71519a61a2de975f2989a1558b61aa3b5866cd4b28cd1e9cc9d4b69b68b0d502936d1191a256f88bee51484b540a4c4a31daa32d9b1a70fe752da2d16da6daed260e6e2b250a334b12c346aaa0d0ad08c83ac5ceeb3dabcd36b30dbd86a8149963590595e61d3855ed93318639990b5190fa4168e43531d598ee61aa1d69d6845466a6268f50a4e66a4c57f2ae6deb166291b28394b61a88e9fd,
0x2015ed685559e994b06a84412b39ff604d9757ad79df5469c6258e848cc8d250b52687f9053a9a3b8876e5fab347cd08eea37283847e9128d40a4d3b41acebc61d07c3392894295919b4a1b32394189d0497df3bb84480d2c19d39512b34054102e76a93160c179f5ce7c5bc27c5ac74b10a0d4d2c6583496b3a73e84613cd8d88583450b3a72a258341bbf1b1c5bd08c7a5b6ce851fa142d40a0ce61ccd6f429ab7d9c58269f4234177b135a72ac8fd44e58350293142a8cb30ce7c5bd29c74a80941d2dd8298d8c26897a1fa115457fda1d285aa3b3fb68b9e32f9466a050cf06730e58f67160d08d05d17942d09ceefb288f9d23b39a4d64cae4591fa89696e89c9cca169f8d46e8579d42650b4a8209508d17d05c5bd16cfdeb1644d64a35022519da74e54546595df863767f6354adb42fba09221b1d08c79ff4a1547e8de0bfa54634af43b49b2173b540a0ce61d56e826a74d6364dede,
0x2405f468dca0e9cfa5487b98d75d422ffacbb25ebce234c4d1eae9af498b9263970d07ea4cc332bbf08f5a0fc17c199cc97cd16da2d26dae0e9014b9f46c28dca0e9cfa462a43dd21744abdebe631fc921cb0d4bff0eb20320f42b4169751bd39ac5dece1737521ee67bf66ba895045c2507ea4d1571ff273202973e8b85d1b941d39f4a90f76b9c250466268f5965973a752f5930d5028197bb70f75208c7ce126fbae3f489c23960d40a4cf7a4a2caeb1b30e664e3645833c61f30cffb42b22b1964a350ff20a853c4a38bf5663b986a8ab2519d333205efccc2c34c4d1e9d4cd5c68c30942d059b2988946a05f7640ab502e8b049477e661989a3d9113a99aba158d1861251a251a612859dd39d251a8149a61dfa53855ed9330b066268f507cfacea65876eb2a1205b2ebfe88cbd6bce942c7160d491c82c7a2fe8dec0213fd97e2bc7c56cd70468d02ea4c4a250a7f273b3bb4853f18,
0x9315919b48998152fb18d224e7c5bc74d29a83d8148941d2dce026e90fecb18c6d4a8cb6fd10449e3b53f407b2dac9e5ddb2c97547f6a4c83f3a72a27f305f06729e5f508c78a44a0c20c5ac80f38af21a318d1a746f18da81498128b72518c396f8094fa0d4bf58641f9d3951334c19fcd08c7a0bca0e8dcbed618821b45a2c26cb996df05b5da4fb66d9070d98f58d4bdca82a388f98d9d499d5da1d1bda2c7cc68542cacfe88045d88ba07b8a3631dee32510240e98acca4963fa43bd3256a5c8d98d9d103913a64903d7c506705e5f1f5b45b4ab49a0fd408f29dd59b6e2fb2f91b986a5198334e19a35fe29dd8172fde70dca36c7f423611925fb5022fd2ff2f9ee739105de5fb5265392518d561a74e544cc83f1ff05f29ecae5f508c7a8dca0c20c5047216cf64a3483e7f331347ab671e7d136527a0ad07ea4d46e5074e7d2658e9cedd64b2effb3a6bcebd22fbc931c8beb67526,
0x2c98fd9754e2b32b1861e74c7ae1b50a6c7c4e25e91a32b3a6576417e11eb25161a9b92ae63b4bff1e30fe752d16d1e3fa4a350293419c17c7fc76bf0bde97d1aa8c2b6d1a2cbee55c8831a3fa8534a316f2db1efa2838c6d349d258fed40a4d06b0cf41f18631a3fb39f16f1d34a6a0360522506a0f4b613749861e92fd9872af2ad2112898e9b7dd9644d63d350674b343acc2fab42312ebe6671ac3d28fea6a370f4d40a4d2a32db39ff4a532fd2919872af2ad2118edd89acfcb226fa2761a9ff597564c46312d398ed3309b1efd4230c25fb4a3306730e7f32a33c683f3ba3faa024a2311f319a3fb526291283507e907d3ef22a6265d7fd11a25d1b56dd7d792251a8149938d907c5a24965225063fbd22a5b27dcbfe45758627df65d5f15f51a91b119f4751fda97d8f125d40a4cfc6eaed9bf6291283e94fbb68c8aeb0c4dae6db7463f39f6d91ba204be5e4481d104869863fb502,
0x11573a666a57f25345e24034918c6cc99c54ccde4d236675273b47b3bb48ab65ccb715b0db0de58a67e3e33aac323e67b5480c7ea13977ee06ce9be5c05bf4636a05267fb7e39d86ccc747a4637b69cf8b78b38e9a535076576417e1b0a37283a5b9c0f5f488fe61cab4a64abc847b159bfec3fc699d4a03a99aa19887861a9490bab3cdced54224d673ab29eb2b3a8146aa30adb46414897fd31360b3da89461514cf6a65764136358da118d57fd23fa81499d65868ab2b347187f3a99ab75f68b98775d9f51fd9d33eb30f9dd797a118f4f794898b5810cb7970b584ddb47a9a9c4091fadfae2f25db51148f58d5bc2982a528f991fd4997ac68738a865ff471dcbbe7ea972452c5a99647e4534986c5247e9734fd29c80f9497145ac69d7ac5aea7d52b68fe66268f7e29ab9d39879f5471a8146aa30adb48994b53e98997dce9b2c5673eb1e82b9873652b3a934fabf1948941cc3f4a7acee4c5ac,
0x3f2c980551446347aa3bcc1e45e2db248a46d8c32eb7667f50282f8338ff2f9a2db45a4db5cf631da3b6d907230adb41c93eb313a6454a8295d9ade65b73daa05263da19e3adef590595df86356405f452eb028d098bbcacc9bfac1060ab162bf13e3b2872876c71ed4a8a3d6be6bdfc90c7a1c982d49a846226b28708a6149977d0c3cc57729f4ceb041499fb2e1e91ef7eb2b3a5ef89f1eb15f5491e9aa3b6d90746a8e4bf0b2cc61cec33e7d7983c8bc5b649148db1865d6ecf6a8ff83318798d8f2eeb188ec467e86e8d8ca676a8149a9ddc848a76494d6b91b67b4699bb49c19cc3d3fc3398e9ed17307330b1572a273266a3d22419f6f918d8e103206c4da70b1abc240646ccae9e9447291549a64a66b3269789f31f142979787fa4430b2ee1cbeabe21f0d48d88cfa3a8cfd46a8d98f8d40a4ddb024df268e31a9c402af291033f07a6a4d3253141f6d502a559f5,
0x2e08f7bff99c3527bfac90326f7858f3e7926d508c476e4cf47479f9e37c9269976ce58f1188f5fa69837bac313f691ed499f548f4926405927d1b028d2ef26f7ed89d088a786153b43b15f7e723da6d9a4b1c979d5e716735865c924f215f4ab249af8bcc5768174c3e9331dc32c93249352677964cfe6405f452eb028d2ef23da932c4c3ac78c3fa15bf499a9885237bac31137aa3c7857d50c806a4c50e4d31e1bda59759844d6ef541ac33d07c61c29cec7e2f766f0609a397c6de36a36f4c7e983b6591c91d9487439e486d6951d4970436f5983c8bc514d7fe33c7ec7dd2c52cc6d46ddde1bd1d95a7439197e4920c6d6a04cb3d32721224d2492012af4cf4cd23d1bd4dd1bda930e4b6ccb2b971af3253530a1d14ea05266d168b346d7693070e499fb2ca7235e12a63641f1a3983990f00d1ea0526cc1e4ff6d0e6525e2fc2d1638786d9a4da5524572ec061ad4264f96b7,
0x499a491661df95fe0ee98fff0ff0c29329736097266c34a65c50fe218cede2974e491a8bfb6773e232df30f0527ef4cda8df7e74cba4b1fc4789ad2e69decb920eeed3ac0ede2f5c88eb1be2bf8cf89fbfcc2924cd46aa48a4cd311c641d2c6c12ecc13ca232d491a1bd2bbc124cc83a589b9d81fc97480e63e2499a814982628d3f5d89ad2c6ace65d58f11bccb5ab56b2f6331c2eb983c9235266943f2ea6238a41d845ee609e51196a48d137947dd920e8725f9d79d9615f358cc51d6a186ce65d5ad1191c6a4d39ab12d9ad0e47a7b17cafa667e987f36fa643a8def4b04a625d2734b8d2f5d5e935901c62a1926d33218901488f6a4cda2d16ef369b6bb49900c5591ec77924a86e5c49a4d268e0e7ff4538df8f3e89cebc29e327201a7858bf1ebb08b1453a930de939a9ea86eb23c51ea86102bf15e3d716268f4392cb2bcefd26b5314f49a69f559877e,
0x39132cd9ea4c99a37aa7a9226cecb2933824b9b04ba2fde064264e775dd15eadf1823d664347f3773f79f896be413368cc47b09270b5f2099b824b9367b03f25c76fa71fcab3bc0d9ea4d97139a41ddd5eb03f15434bb1899b56732eac7bfe88c6623d8d75e74391ed491a8d57214911bd48d23d72558f7294cdc125cd825d2039872b3a748da273483bb5827ba5da2901cc7c499b54c7e983b58f6599071c91d93db3d91a91ab445491a1bd48d4916591d96514994b9b04ba407307f3f15dda27ef2d748dacb89ceeebb217a7be41266a124e198b5f20923824b9367b03f25c76e4f248d40943d20d2453909581c3a8a045565246ace65d58f119fa4cc9c6512d7c8248e096ad65c7b730792f3bcebe88cb9eda468baa46d3f6e5d617725c7e3202923492247acb23923b288fbf330c1da23d46aac7c83a4cc1da239ec9ed8d4a23d498aed42c6f543cfec125cbf8d86612e,
0x60ef14298443a72b11bd8a90a7494d6f1a6852a0449a91a75256466d12c74e6274c1bde96093dd43f4449b4c087f3f948da8115919b44b79a524c4caee985ff4da2d16ef369b6bb49b6cd25bf09268e4a23cd599097cadf9bc97feb0c54ccb8a3d43701d21f353b5eb35893694ec816ba23d4986f54f7586235b2e27328f5ebc04782150d7a788f1a2ea5ff1b23c2ffa333f4c247d74c30fff8c1cc86ace65d3f911b01f168ade331529a8bc36cd6ac02d72d765f35028d52b2336896b39974c4c46a60deeb0c4c7ea1fc2d11a9952bc36cd6ac02d72d7649b5029341ad07c61ced0a67e2f761826f7fc8c2ff2f9303a62204dcfa4fb6b67e92c56c1a7d80c1469009b784748e548069de2ef26f8c708201a930da900926c55a23a469349d4c3f990a66d31ffdfa596563cd9d2e6c12e8bf7846f993fe23c474319db9cee9d6056f8c11eb1b5acb920f4eb03b78bf,
0x54994d322873daa05267fb7e30a4e7c5bc59c74d29c75d804c51a4027b1269a6c3abf0b20b2bc77c3fc69ac69d4aa1e1ca665df386213784258a530061ab163cd121c80e5ae422b12ad0d82952175643b38963506b186cbb6708c69afaa9325de7e37f26b8f820a4e9860e44ff975d75659ec61ed175d12289a6d2a2b2eac9937a9aaa38f98409bd311ec7256ddff45bd40d6f50e499a816d0ac5f6a6ac7e442ef3f2a1944dfd4ae284f2089a6d419c1797c5de4df1021049ab1a564629bac5d321650e50f24da8358c39d8a3d5149bf2e53584d08438ac26ef52fabbf330bc8c4b9079acc4e49b4cb2b1239306b1873b467ac78fd9ec7b5258a41900d40a4d05f06719e36a5f116b1271f47b72ef82d088813b18954bf30d221442609ed52683750b1b5a3d86d4c748049362adf858628050ea58026e443030a5345b68b47b49b6b838a15028d52b233689637ace55b3152fb,
0x18eddd60ce19cc75f867649a50f172b944c658b44c739ab8f457366b4385099eab69cd263a7596cd68722adaa72cc8efaef264a81499d9dddddee735b35a1c8971e8ae0a24a6b5d6db3da34ab4cdda4e0ce9fe19cc75f849a50f17330b07269b15666a2426f2733253099ccec98d00cceb62c56c206958bc319283274c1300c68198d6c14f471992a8d4eade2ca91c698346f688cecccc9069b54ab15688e69a50edf231b4c2b18e787f40f42f6152a5dcadf9708c3e7d05995eb53b358a1e9acde0c34cd449d053274e5cc7606bb8ea4ac5bfdbecd36b456f152986d498a1dbe4634ac639d4f61fd03d0bd857197715150d5bf2e1187ac8e59d5eb5e9175287a8d590140f2b1a3d99c4cd59bf456f152943d46b99a3869866a31a7b126d49996635ccc49b4c335839273087e146943991f943923b2b3255b5029346ba72123319ad30abcf618d4ba2fc0d202fc54324d,
0x1879f5b642e0fa77492cb94eced8f4a81419c7fd1da33685641f831313184e9aa42e56729b363cb9b1ef478c46f72951a69d8c19c7feb0c451e4def48f539bd2a04d3b4771aa8cda1592d1327e2626309d390d6a71714db52fbcd426f6b5b48c2b3ddc18aa4b574bd6bcec70c4f3c8d2ab34506953eb359fde77644ee2c185a52551a58e495a83586740d34d525acb943457e2bcd645351ba81499ff595ece65d5e77d59017d164a8de9cdc2ec290133ddae7094ddbe202ee36e599376903d046ce65d65857cedcfcfda4de3e610b86bd3c926ed141a568eeb68d569d34d54165d40d6a7618467f75394c1b89ff5a9533da862c3037bf89f473099f47f283250fc4c77253a68be99f5884474c1a9da1640da3f13b176b76f34da2851db4abf0c6aaa53b0cf9d89f5f48c53ba7953de5d256b47a5131933ce6ae3d15c929ad7697596cd68776d75b6cf68d76f7732ad337693,
0x16732eefc236d0acca25f644471a4cf539a11495495a87f8f13a95ada7e3048fc5badba5b94d6fcdf1151067d13f937b8b267d56c7c49587f54165d7fd87511979d334f64626f8306391852568ea594635550597446495a83586740d3f144da8338ff2f9eea81499a2dde6937a3dc63ad2a507e18ff4c15ad9873327235cc3d2c7d6d90ba7762c73a6065cb97478796c311d9bd2a05267b94e525513661ccc9c8d76c85d3ce3e2ab2ffb2470ff20b4f47b194751bbdf9729db8404c2be7e42951b8b3dd5029326ec91c3fc78c82c796377e661a46322fe8ea374c170bb03b708098fca377c184bf8af972eb85c73384963b008f98eba26a1f8c4bfba26d267cc3999391ae92a2e495a6d18338ff778126416577bd6d77e18d5072a0c808f5be8b24bdf4e6e17487bb5ce1327a80fe66db6df43b439639eea8149a0d619d035b85a55e850948fc56ad305b9e8edb9661ccc9c8d72f9,
0x4b9b022ab39975ff4465a72f9a93393bbcda250721ad9f27256d76e16d9e79305134de5b9758626e928f26f6ebe9478fc541e3c62c7e7974c3987a5274f44827473cf53f0a80a26c1aa06ad59accba7dab6e234c397cdc42d2c0e6f761187e2e498e9dd497e7aa0ce0be3fdee50168b2851d9adb42b2316ed6dc6279e63927766a814988f5e8f76cd30e667e94e0b9b24715ad57f31d1f15393a95592857fd39da429fb91f4460edde04a7a72b391d168cb7a57c53bb22673b4231e875ea458fe55fea4d06b0ce81a89bf1260bb5ceec899b7bb79ca84478a451c6a05262f93051356b51c4c754e53752568459877e57f39d9dda429fb91f4460edde1a71048891c4a7970b96858e3e6c32c72f3bfb8f0a1fecd5e6184309819fcab7a74b92903e64047135a67c4cc57ecc4146b451a67d483c80900a5d6092b492a4ce7e28e2d3ad4f422d4ad426b7e6f892d3ba73a8e3502471,
0x69918969b47b18fa810dd957a03840c7a1c852f325448118fa1bb18f9ddc065063ea044d64ca4de7e1bba881085372931e1f989570481463d88c63ea0506bcf20697eb2ebfecc388c53255e3764269158142169531761104df97440c51e4481cb4c90d30f9ea932278e5b6c9022e62eb0c28fa8daa87dc6590e4111bba816d0ac8c22313a10b93f4a6c3ee7aa05067f47b788182f2f93f4b4c20fdb349bed0ac8c31358b1721c537b3541aa06911584dd9877ed9a44625f006b0f0aa2a3fbeaecd480438a6d05d60c5c734eeaa4903beaa62a63de43760f107b1c9b7b3529ac18aa4454f4721048c7766e78be530489c9484182e525aee56804b1d4c1a9fcfc5807a534ea26ad69f8b53b52b509bcd0897cce99adb1ac389105c7530aa568992f9af892d3ba73a5f34a0244afa446009b98191541ababbacb6697c91206a26ad5d08b70b73b729caceea0fce9d40de4e9343,
0x4ee9f49f5e8bad502933e4fd29c173644c253f16b08f94353e685cf540a4d30f41367252844fe4e762d3bad948ea73445b231f51e3b44659c7e3413f1508b53ce9b529adb50e0d4a72093fb9ad830b48c7c78d9cb8a119d35cd3eb9dd5c551daf5c249c3331c8d231f47e367375d08b09ba5685b95386b6b8a7e144d83540d76bb39dbd65d6778a55d34d65a33c9ec9d3e74c5cc68460dd4cfadd54e54e4f31b7245f5aa050671ffb3433c9bbf0c78c80d33eb85cb8da15918627b3549ea5cb89d370b70940769769b43943743b19b5c540a4cd2a3fb476fc3f68f194fa118f2a0948ed0ac8c08315831172a45ee4c2a8bdcb0a11daecd4b89d33e93eb3cbed502933f1bd273e2de2ce94e3a4125018eba5b291507b09c04c403b33e431ff65ad8757a541afd86ed975ff420465b73d93d763bed50268be7995df861d48fc7ac7861fe3c661d6fca64abc5c31e42691465,
0x2a93bb484c10795b5e12e65ea2e27b573e94e99adf5aa052653552b944b01ea8149a5de40652cbd6776902e31532bdc73d438631e2c2db4ef9e59e1d0c90cb23c9161a3bb3bd16718fa8149a53e3fe0cf66867923a4f9779012f594b174eed20c54caf70b8a695a3bfb6cd502936cc28eb433ae063d3079eaa2b1b873b28a116c18f59cf9362948d1d29282e10646771dccbfd0860a1bd6a8149812e7965422c23b792339d9dda429f8c25cf09431fcb138adea6acc3bf0c08e911e7aa4d67491c82ba8c7a8ee23a79489dbacc114250dbe0c39e41797f3bb9ea81478c80d9d4ceb2a63172e158dc46189ae2863d63661c1eaa2b1b873b293422f90c7d40a4cb129c8bb6c85c53ed4933b3964c24f907aa051e32030eb4ceb2a63172e158dc461898c7d40a4c76e0929fedccb2adab7ad1714506951c3eb260a26ae306a3b18f987e7a844e769e,
0x81a7f67e618255f48c2b2a4b1f8bac098483ea05266d168beb4e7c59d29d24d1bd2dcaa907957d2c9b1cc397c8251d2a0ef9584e1645529fa2e0f8a4cb1ceefa5a28357e139d9dde21129e5333b355f1e25101db55b75b7d1dd1ee80fad4adf412943bba813f4c258ba7053e5f3502a11082afb39f283584bb988fe7053f1762e2afa833937df99860d5034abd50551490f00a903259d644ecd0ed627f957d18a84b06766546a94eedb1074bdcde39a8aec1be593cabea59d525006f5405c54a5474a8ac0c02a485aa9322276738fa0ba8a7c643b5979152a7f8d0a028645d4575011e1243a8f15c52c9b1d9d412b2dbb68a5e41f502935088459ca83067b42b230e94c565ae502e5018e98592e9b08819c7d3b876a5467e535226021ab2bbf0d14a0078598d15d16484c8448545cc60d345715026d168f6936d7eb524d1b905e360c2e0a3c5841d0cf247cf59c73b49eb2,
0x6a3c061c88664b7a72b7c5a32cd7e487a4e2aa8ee32e3ae3e78e78be30d0b0c8e8d433a06f61eed1f6a048aecc3bf433d22a90767534e6a72e452f28bd395bd690c18163cbff8dd26191a146d4391d71d13c51d1a1c3358f251b696bd10c78470cf2516690b7e29d3457a39d44d40d76b39576f3e9a816e1d9682556f06867901a632e91718af51194d2092d306adbb71b459b7147d383216b3274c12f89198351b1a609ad9f8b72b75b74a16d17c983831f8c83b759b9b74c59b955bcd6fa93a7f160d489a81a982b566c65f024cc3e9a7ba0ce3fcd8fd0647526a118f3a8948ba7841dec339e5c6ac9b9d4be544cfa463233e98bb4e0b98fc986c0986b7e41b6614c14173baee91141d181f4d2a0d9cf749b83083cf2e8ef5f2b3a3560d4ea5d8f3e76175d3c38bb4e0b98fc986c0ef68dccbe8b2609fd9f9ddc7875066f73ae831d85d8cabe3c483d504ef68eacea552,
0x90140573fb7a807c79ea5c0a1c4504d86e27412d8fb86e1ce824a72d92664e48baacacf8f0ae2a4c63b2460919a35ccd45d0e6366a7e73b485c549abd76333291d1090cd7ad4ff6f467971174d417597149330b917860c8f9e9cf8b3a537a573d1ab06a75273b44e7a874691ecea5f722b6944cb9f3cb1a7d2cc3bf260cee92da2bf488ea42c183ccf73d4773223a70c15bc96eb9e975457514eeca5f3d50ce89a81adcedca3a33ba8ae8fb4123a35a91f4ee0746a05261d19cf8b3a53291a5b9555c1919b1cc397c824a0f382a917163a1c7771ab06a75273b445c55d821711ab06b26eb1af94c397cae2a4ceb252277a796a83674e7c59d2ca06c19bdd5f03171bf33092dceee0107505c305714a9254682fe3112f2a291a71a145b25ba2613231d18d58353e93a9a20e8d40a4d6760c7d33ba3a330f4128fa752440494e4cc9c8bbf89b255917520d61e129f2f553f,
0x1198053d59565b5939877e91e35077c8aa4c8dc45b8ac7159420cc46f09054552287116c17156c76cb917eb1bcc3dd4236e09d9bcc8ea4d0fef0acb7563171f33b96fcecc61ddbd195dacaa68f90cf06a7f254752697b81d2dd5078b0e8d40a0ce3fe3dd40540d415906074f90cf06acb6b2a821e3dc33c8a19fdb0441b1da15b2e45facb846158c4d0554e67631b2cd033dcd7497ae29dbda85dada9580da9fad526549e254fcf95269d3a377654e77a908c39523fb65bdc42abe1c0ac48a8a7763f64bf5c82a81499d65b35a1dc85cb4f9c0f46cf68d72372f494d6b4f99bb49c19cc3d3f99da26f5a2e648e955703a2e2282713a09355dc3706475273aadb483327235c984cd5b2174ca2c556df2f4a9318e8e8a6099df3c75273b482612a37219a99cc39cca3e170c6c6b8195ad628b0e8d498cd3a69d2ad7162a3a9361c76716bbb2e261a810cba09ca66b3a63a35b8,
0x118561eb31358b20f172021f47fe9a85a8da957eda9ccea3e433ced06ab897b88f20b4395147fcec63156658b7e6617d5f197cd76d6e4ce5c549a3fdfee7681d833507439662db3f37c56c09b9a791582c545646111fbd8772e8b35444f70b95f24886474870c21648969e85dbddacfbcfcc9edc0ff8ffd41fca09c08c082ea4d2bb1e291545ba29ac409581281d18431682e36f41391368565f101e567f5fb6096791671692b75bb5ef18317f17545d179b4889d99c87488486d34c7fead22092254d9b4a999d3248747fc82d8ced2a8165c7f708307fb83236791433fb6088363b42b65c8bb02acc666b82b23159cc4ef265f060bad26034043eae28786d23e746f1a1b4a86c5fee48f74cce8c5d61e17fad23d759aa05b882f14b285f4ee988ec4886167d62e29b6c7bc6f66475be044120aabcf46553502935ca8463cff63a252308210822a353953b9dd,
0x51dc47834b77cd945235b64e9a1a91ad107a069519f1135495eee5ed304de87b8c5b61058bae8f936026ea6a6135029343aa609f8b75b74b729bca70cd1aed92bf8b883e87fe3560d59877e58d4c13f36eb6e96e537937b8b1fdc9df52ee9113b93edf7a0fd206a69ff603ff5029332ed9cfaab8dc43aa609f8b75b74b729bc9bdc58fe5337a8612b2e61674a2e2e7514878ffd206ad59a6ae2a3fe0ce3dd70fc2caeb1ac823c31dfb81ff90159bd14cf22641e3d6883791efb1de8a816b85d27a8c2b189acd54cf2263d6b17791ef9bcc7484907d40a4cf42ecae5ae6be444117320f43dfa42ba85fa3a977738c2fd142e63423069162e750293107a1ed7df48572f942fd062ea411f398061641f5e373af2a671ebe750d08c1a4d907d65d43a62b02f92e387067a0ac44419f4519c3feecae5ae72e6fe444137bfa21e8b98d08c19efa45b1c54bc87fea04762bb6ca7b4,
0x7727ee7e8f93fd38ec066ea4d972fe9fa104ee4d6a397ad50e44466eaf6588de594cecccd1ae3cb6c65fbdaa0526d49e87a92767767727decbec967e8f87945c6a6670a454a53b7b38ab313fdc44125075ad87f4a48cb048b48b3a39af58cd8c18d3a498b28bc9e591b91c917a6bded4c36c3a43e7975d629b14b842950eab3cf599fda1443ad502334388242e4a300c2ceee9e872e311f8ea73e9194ad59ec3849c351d4a962d48de594cece35c7968e1732f9f78afc7d6b2c5502d49c55c456b4c5accb93ffa9c24e3258242e4a2a6ea54777a96a55268b40fa839ded40ba92767ee7e6c96cbf1f0b8eec795534ce4a1aca727775265eb9116385d550d23f88944133bbacb8c47539f51106500f85a95498cd6f4e9824a0f233164134034a2c55267e16416578cf041e1213318ce2359053b354377577376b5b13791ab3346baf8c888b8eec0150bc566a,
0x41fb8898ec829dbd1cb35488ce9ac4b3300b9d62a81371e24c2f182e2e72e7a59899e2bd4e64ec784d63b943f83f7d550d58aa83507641788b352c6942ac5f52774c2635d66174bdac46065caf0285a6797118f193371594758aa05268674e42457acaec83216d93520fce0566a8eb049c4650dc54c269391aeace2e785ac57b53a66604a50ea850b4ecf0eacbb672609de8ffcc3917acbceef5052cb8fa6104a15b8ac4213293b87fea44d182e04a35c52a8149ade33024dc56202ca31845f4fab203b81ff597913467535c97208b84b858ffd117ce9fdc5ae3fe3373bbd4f7900c7fea0526405f78af5b250748117d40a74dd95d9db84b5ce95976ce87519b687bc3fe82254b2762e3b930b3313f301375ff543d79da65e9861e4917c7fea4ca0e5929019ba1ff9873098d5835599304ef6f66eb6e96e5379c4938668d7170cd9dc54ea178ded42e65f33319b93b,
0x93b8233b983f58aa052628590b2b2320fd59cc4e50772a817772d65454995041253f1eb84b4859c3e0c41942d41a9f1037d050acc311f2f65ae8710596ec4baa28f09ac3d68ffe8a8140ead207e182e9c14e96bd4995c56550759860fe776444a16314b5d3f541fe850b52d3432c196ba00b5e950657ca16b71e876597b88f20b9c2cca8aa22b02450ab49dd3fff45114b5d8474acd40940fad22dc613895b285acba0ffd1989dd462018253884bf45408e97d05696b31385937ffa7a2a4ca5ea7e763dca1d64ac3d15be048415035011d164133425d0d7341a9f1415657de59365bdc7d078e5acb4544561b9007fec133ba30b122b777b538ba0bd17b4338ffc779429dea60accb1753523794e46bab38b9587be82a588eed92c5c7be5cec058aa41412a3b189c3b77bf83f4ff3dfa936a5971bcc1fa70ee559e8e5629fac55bf330ac5d459b2e715,
0x1a87d150b2a469af1248357b15191fd40a924bd30182157d59874ed349e1119d4baee14470a42b4a840d5255c4629f4aa53baf77e8adf02280bf49b1ce9b30b2d515be041d1bda8aa5049269f76933d33b83341549ae51e7fba3708414e7d2dc59caadeca8f43f091fc3ab20b2bc67c7798c42646aa7ef13872a1c8cce1004854b5e5063a52c6c1055a94acac59d9950856a0d4f9e865db38bf48563148ce5ecb5e504b4d40551f443d70c2b72b6ebebc97a2a4c466b271d2a0f07f613829388d172cbc38919d42599a70b2f11a4675260494fe12cb5ccd3859788d215a936e3d11d2a0eb1f61382b2323154dc885d07f2836b1daf73d15097734b5ce14480be8a93419fa1635905f8595e3c77119ea82d750758943918b16a8a814e7aa2967a9276b11d2ac5958854c4e5ae1663a7e845b1025a6ac24569764667bec4e48249e48e9bea8a1ab1971a34d73dfa,
0x753e24573bb233a97b3bd6417e16575ff1e11ab338f74f846858e43d4433788feb7c0848ea72467506b0ce3fee42950440d44d4c120f93b5494bde247fe8fe5eecde97b9dd92d24bcc107d3fd91f9f2767bb9dd3e9913466605cfb23ff5e8971b399761d48cc83cd253047fce14ef62d03e09550e7652e407d143fe3065ec0c01738ffd49d997a5cffb202fab02730e45eab265f5d4a371ffe92c0ddd742e7a731ffa815231873afafb817185dd2964ce1463f17429531daa3feb4cb9a70b4971dbbc09e567813ba541fc20bfe9a898ed51a65cd385aa73a46317352e69ac09acd46a05be0453956551b873a6268c349a2cb4c120f3f17d545742d4620d1fb3a6b1e7f22efc883ea61c83c83eb7c0852aa7249e48e7f231f89c981d351ba503a0ba3ba2965d409298060185927d40af63f94a6018061648f506b0cf6732e919920fa0fe711163f181f6a73796a5
]

private def stream2_1 : List Nat := [
0x1a4e0861c94c652a5167d33bb5452f4b81293b7860d2f703b03e308b0b9f8595e4c562e48494c787a4a8ee22e2ae32e3ae3e78e78be30d0a24e0a959d5bf2e4e3ea91cb1b15e99f83560ba848e3e38360a9805ce48f52693b76576753f53904ae876f48c65dd07eb23e905b06495b024b4ff48270be3654c19d360f6197fa49570f06ac11de8f8ab2a8dc3293e95793ca40674c16427b05a1cdca0e0aa4cecaece692a7e095216903a302d73e9170f88f8d4095bf2e83f8419b930491d5863b546e194ab39259f49e499f202626b9a8223863abc24495e99d3c11ade0a9a61eb5cd24ba931239339a4a9fb0bbb3d231924e7d2822976e1addad522de23f527f922d9fdd0fc91e87acd4491ea4cdc2b05230eacaefc3217370f58f0a1fb0bb738c28d4b72bc46667e4499d336335f0d88be6ea2337214a923821fcc9d9dbe03e24573bb233a97b4fd187e503e2e57f247a23f2333f9,
0x2d1e498654e2da4950fcf1c70cb6a6987afb23c91a12d1a786301e27ba2d8785724b6a6987ac7cfb2265a7e16416571e11eb44561943fe488494f467c954985cecaecedc2d3af4cb895538e4ec91ce758f690d47f356b255a81480ee144c956a05261879e59ff535cba90f097b5174f91740ea07ab5f09b11642f58d67b7061630f50285d238d84f64aa2e233a936f810a5cc659048ee952f8c3cf2c5a07690ad630f5029313284cb26cb73b2e41e39d32335735958d798787b5a51872191ccf15a6187a8149a5d545b86790458dd94fee538b54b45a8467590f8a4ee74d8f65365ef21527608a5a41f43e27f32f790c854ee8c02c73b981ffa937c48aef67a23316c8f8d40a0d619f06ec42d276c6e7e2c7b30edcf2f6dca7273ba8aff16fa74d4c67648ec1a8fe65ef209f33b226bf7907e0d5be0481d2952974fb2d3e874b213ca6b33bb1f790a1ff971233,
0x14cca63c2b6eb47710bb8bea3ce42a44597d92d7d475479665d154596ace65d265c854c26b5cbc01b8dcdccf70506730f0ce6771732e3907219ccbdc7c082cb3ba73a8ce7a615029316d32191b20ac8e4eb355637187db89de74dc4d98dc41158b65f711786307949ac9b559d5ad66d694d61695eb6151831a73c51b316523723961f165a66b621d8888d9a46ceb2ee48ee66530231a0699572430f5be0486329771123a64e27302095831179a4a1395eb70122dab9224752fc1ab06c84eec899cee42a4ccdfae17338b83bf48c681a54cd0cd041240f196326070e8b60d52687191d1b339da461ca86a7e7670bbe852359443b08ce5c454ce5eda8e26f054f40f36148642aee67aad0daad3e3308b0c8d3fa295d5ce7054ff72f3e8c1524bf197a6030e4289233c1a5c47ff2030e48fc9107a96b1e93d96d2f730a93be4a9d9db85a75e93b29ff2773a64aa772ae7d2,
0x91341d987fe3b21c561540c70373430e99589ad8386f928fe26ed317aaa2a04a86e16872f6e34c19e8a261e79fc7643894cbd4969c22c0faa2a05268f5caa26f68413e148b2d840f1cc277644d07661e79fc76438a0c96f8e06e3a1fae1c8899589ad83865d28fed32a2a4ca92c96390e2a16a0a7498520a60929cf8b37fba53a59a49a5b544aa9b1cc39095e5f8590595e5c6775ff4787206bf2f62d3c91dd9dba13a51054ade3d6912c2e8fe30a666eea8caee2ed62d359083f981cbac0eed3fd09e864a02590a9316ba4a2ce845c809283d2dc79a1d2c3b8c8541a9f1034853ba291cfc1f9afcbdc7d11b4e718a42ac814a9afcbdc7d712b79a1d80dd908b4583d86585dfe2155c45a242619617333215408cc61ba20485cabe8831330b137b8aa050f25a25262e87129d619210eacb290aa4d07f9716bcbdc74a83824a036087137a9a89b95951f20b26390c1165,
0x48c866cab226541df5473b326372a54afab738ceb06f052cbd9d22638a8f90ae0505a011c97bb3a1e5f9f7521230e28ef931105985b1226867c14bc7c34cc8d4adda42a051eedc2a84934397b71b3e99eb3ccc3bb21c7f93c2997a92d384581f54549aa263d728413e148e5c103a32f677aa0256eb4860c0b5ca85510f2dcbf4c9bee995bb1b1442cd99d99b5e35452a28e2a3c89ee197e03479470561bbac762a8a93370ef950608796e5f8cade25209272f6e333b30540a4d5131eb914ae1c3a307e522cb6b0a103c74310a61e1c78453ec9639226a8690aa01595f791904b40a801c5a110a9a143280d0d487e88234f42adf59c384ffc829525f30508744f8b2660a93370c7baa21e5b97e32b31791924f918849272f6e34c19e8a3f8aa6a8a9347ae5870e8fd0e94f28325be90f78a84855265424a3d51372bda104f8522cb6103c7309dd,
0xfba73744185a9359cb2638a16a0b162daa052654bb07c51d2f0dd4b27671de8e282fc2a3df909ce6c734b3c30e3fc98735d2f1f8b7cb7497e724d877d0c3e27992164a6fc2fd327f8a332715147151f7122684a37158ec7f153e6cbeb0e3aa370e17e965245498e8f8f844296cc32be36135dfc41ff228aa781b87904849397b7199df0549a3d72274d8f8522104887198736d24540a4c9487b0e7dd53f51da24fced219550cdb471f25a5cc7f648a8f76e1e4249cbc01b8d9f5cdccf59e704ec9877a94f8d21c211f22a0526164d89d347c83e1488412150948796ec39f754fd47689b486541d3b39f1bd8a85e3c8a811819877e1c2613ef8dbe3d354518383f3e54a53b21c661cdad515b89133a5305181b8551c09272f6e333be0a93544c7ae4dc30827c291cb8225ec744ef4b74b5c610cc8150c3cb72fdc0fba5e3c2,
0x397b4f9aa3a13ee1fea8797e7dd39ba20c2d409b84615fe724e48c3d597a85c965c44d954e4a16ec31ea89cbdcddb8ab8cf3c72672edca38513739f9d529c6dc75b8470430e28efd09c7db9db94f1d73d76460f9ea5d15dd21860d70c86a934f2cf9d521e5ba8862f54a813b2b70d525ed3ee2d88be40fb1b9a5b83f38fb6eb3556e96e5aa540a4d3cb3b27f2b2b3db9727c690e2a9be63751358532b31527a361c56550553bee42f82566350b26a9502930dcff42097912590e1936acab88ee39e51d879fea8149a5ed3ee2d7c4ef1c3a8149a7ccd956567b72e8f7dc6f94755cd3e1c9c750be7aa0526295841594f9940bfc386cab2b3db9747bee37c616ae79f510e6dfea3bd4f3501363663fd502930c2ce48c3d597a85c95c965d3470d9bf282c89ee144d8dc9e515f0e44d4e6ed43e7b5d3f7cea6616acaeaa446a27cad659ecc185a1ba104b68797e,
0x1a89c38cff540a4c890c28b2a23713cecc273fbf2ca9121865ecbacc5d64c7bdc165a814998dd476164f8d94fe673f5136a2cb52f6b4be16ec2d5268f7e45520fd910ba6b6522ed6e885a1e7ddc3a46fa31ed52a4d0b1ad941a2370ecae5b3ceaf6e5e443177c9ee31efd25eebe83da0d85aa052651d3a151f6374f9dd471dcd42ee6a7985aa0536f3e72f65ba56eb4860c3f263735729d2cddf22370d816552935be9552a04dc3f8494d6b978037199eb9bc38cc3e093e34870fbac6fd8013fc676b26155392858e5d08689f8a8112c93f8e2ad94ff09bee3e9936ff033fd51eeec4254159ddec50c29cdceea13a12bb2a9502a89fc5521c661dfe9c9182f50b92cb1b9b0d2ec0c2cf9fc5f8a8149a1046e9f31857f909cbc69277fc4d0624f0bfd50293420cf994a8c2bfc84eb2348a07e21c2c729fdf4e32e81f5077fa9d95cb5d9da76ce593e0,
0x9a72dd56335d6379f381d184336edf4bf94e92eb614c6aa38aafa6de5ecb761903a59bbe1c5450651b19107e6b6ed7732bdefc38a824442b0657c6bb5f540a4db87ad51f3a163751d3911ca4285bbad3cbb9dcd735498aa63d72291087c4d89cb1c94d4f526be6cde94e8cc665fcbb4e964677c44b3435040152be2a04b09434aa90b1deb1ba0dee162aa883bb8aa549a9ee2510c5cd2a814994778883b2262aa74754a93544c20b209d0ef5f0a17874c8ac2acabd6be2a0526e0fc370d5124e5e00dc667ae6f0e330f824f8d21c31bf6100cec1f549e365b908782a05269b0b09c375521c661d8dd3bd10696e0595a13ceff48cc3cbf0c2beec1fc8c72f54a3f9f8a5ee2d3bb3e65bec8df1ca978951fea62342785a151ee749e1165a935505960fe174a45d0ff43cbf3eec8d44397aa540a4d6732e8e3eaa85ee18dd476164f8fe6e6,
0x7c5498aa6e4522110c58e4a6be6cfa93526625da74a7472fef97be22534a684aaea0b15367658415396413bd867f274f7d3c24f865286a878e7f2a4d3926cb972ca948efa44c214ee79539b40249fbe50d50f1c8652caac2bd6d7d504a337ef51aa3ddb86be49344d6b978037199eb9bc38cc3bb279fcc116999cd11f0cf2cfa6aa7e408439b998140a934330e3a320cd1a0518a45029f4e636895269c3e44dbbd2bd3be9b2096fcd3c309e5437939a3df0e48cb2545865408a65ea611607df144eafa1c661dd89f479f15f5720d5d9066c9f549bf9722910837d5441fcd99054e4e877b31b870326be6cc93f005da84acbe3c510f298df8cbd690238a2de2ce8cef8a847585b609b9768329f1c8af9904595f513aa249d5c83639b4d18e2be34906f70f5a7235f557c0c3659a7afaa05172b2743b2b96bb3b4e945f01b0d965ee16,
0x37de3459885eec32c26f67dc1ab7870cb15029331ba8ec2cfa6b2bc960093d4b58f67c77ce82ab4f725d6a7dca69b137b6c7dd52629129574762a05b8637ec4e7ea26d75153601178a554e5651e6a42f5a449af39b56540a4cf8449590b31ba78ee0737e7c5221586c56549a96fb1bf3308e430be469331593667f6dc7d353f56540a4c722a3b9f3e99f6ab159463266323252a0526913dc3d6a8e9c8d2389f1762bf9be1c2caf2449ef4a88a766e1eb5f5cbcce448838a9b008bcc82a734b677b387fcdf1659279a4b2a736f5af8a81498aa6e45233174b610cff0c67936db9a1697f7f5ea29fa8e9fdb72195227b87ad3a3b9aa0526587c225731b2c2cc6e9dfb88b1d190470b1502931b2105905226b6e876b3a6e1eb54758dce4691c4b98e8750eeaee77352bdefccc2694309d289e9133317654d8bc6c6023bd365,
0x1502935c8aa55889277b1bac9a1367b8ec1b27cce7cd2f8a47690f4ea86f01c56d29f4e35195471498beabe236233a88772a8149ae53672d4ef6374f1684d9ee071f2d50d4f5f4c88dc39f7956439ce24e6fe4b954d8045e6415393bd9c3eb52dc90e77fe34a4766d502913dc3d692fa9cc8eaaea12c059a53929cf1e6f338aa692540a4d3b26c2a770939243792995076a15333babfb52ccf9a4d4f366827d6a935c8a4420db66c026413bdd40e29ec89bd6f5a11d65e62e6fcd267f78d679b95286a88efb51502913dc3d6c05824b0ec96cbf08e48fc29229c3ca5326f3d6eb52c396a49cbdb8ccf56289cb11e160c0ffce4b20a8a92c9b0bd3a337a696a164a5a30e4f7716577e8b6207207d0c55b670dbae3edba4d6db9562a04cba88257859f558df71a8a814996274e18f8566a112df998564384cec1b3ee9b39f359539f97b858d263d2c74ef,
0x39949276969f57558a7e37fb7b9de68be62c47a94c6ee73f5947683e7628ce6540a4c829cf8b784f8e99c7d1ec6feb037f28d098fc1045c1bf4b3b30c1dc4be00d61e154547f1eb58a5115952d965fc4726c1c08cf4091fb22d2117874b3231e0a2851da0f8e49ac8ccc19fbfcaa482a7a143983926b4796de53fcdcca9cf84f9c21c7f14dbd2a4c501c9a3b3596dc61e62bb29ba67bd8742aaa433fcca81499e882b27338101621c661ee4929ad72f006e32f19db9b9548260a6cc21d89649fd486105904726bca7cb1f84df7be6ffcb80d16a261d64a7203ec3199ca9694ab88cbd8c3b89821aae5c3204a934d8590830bae82919b549a70de95e9df4c61de0a8673ecaa38692715b459438a3beb365ea913dc3d6a139a5393d29cbce1c1fcdaa044eb947858303ff392c824b2a2a6c2f31bcded0bee0d253df8a474727055b62d03f72,
0x9014bac06eca342608592c59d89e4831789b2ba543ad42b1660ad462be88313ec70eca1cacaa0456466d10a4bec8832a81498585090131d8eb4bac02628d2b340a8145bac495919b4313a6112c2c95db10595029341ac33a06ac731f8dfec59d69cf8b78b3a538e9b028d1bb0988042163ece65d7fd1196dd00725fc61df01cca93186ef86ed0e58108c3901524993f188a4cf5c7b502a05b42b23215488bec7b4c4445d540a8149970fc5b85b9d3077cdcbf10e5ca3c30f3e4a67e23a486334364e11eb646de1f3bd23ea4bd6a934da73e2dde916709f4a71d2c4b036320128d7fd085bb8971652e226b70b73a60ef9b9507c72e51e1879f2533f4db7ea3b3e966168bffa0ecbe23d9b540970963cb306c64daef1d697897d2cd39985d2cb23923b2bfe8ee3d7632ddcda8eccebd2d72a15fb6700b94728de40540a977d51ff06705fcc,
0x3f11cd087f8ef3e99aba7b8863a64e973c01f69d9e90c750b4fc5badba5b96487d3356446854092db44615bcd0565f66f24f111de387925479f45d9e90edc9eee330efc7d30c30763deffeef1ac3c275287e3d632e3564b695760a4a07d87f8ef5ad9ab661df9de31d1efa63ffc1d9ac3c287e3d632e356f9e7c67bbd231288a8d8c01f681f59877e861778804ea6c188c02209b98183ed41da5cb1affe47a6b1b99e1c5b191bec4a81498762b18ea33689631394112d320a4aecfe07da2677434ea4a9009f8d8353a5cd4a4f15078d4265bf11bdd310e3f8aec76a933feb2ed9cb1ebce2311e8e4a1d8f7b1ca1687316f315dba2a04b1ac82caf1deffaef17c47ab1256466d0c4cbee98c822478e9c9cc8e645100c2cd81a7fbd384b322a0ce3fe0bdd9cd89276969f33d3653f1bfdbf0bdd26ecaeef4778f09b294e73ca063b202fa26ca814990064b1316e50,
0x11653aa052630dd15bc875f10dca7f0e1cc6300e207ac6450ff114bd69422eb88a81499fa6124e531b25438b51cfda76e7e53aa4d7f100d825d0c42f2a201257189978745a194dd7f1374986a1cdca6ee80a933f499a99f724ae3150e1947e3f1153eea4917fd1c95e7bfaa05267e16571e1bb47862885e7c94e73c8e3f466c249c3311eb647026deb171f07c501c5772bd31d781dbca25976a935da1fd6b6355de682c4c7594233e73cc68e9b02116a1468dd909842c58e7fca86a6695f9c1e240dda86ed9952630ddf21c51a6f387748c5c4a38709bcee484d2dd2d48ec87d2f5a95267e93311ea14d3150c57f8060ed0a875778806c1a063b769cf8b78e9bb519c4a234632e3567c27ba3b2c70c49eaf1d762533f466c249c33234ddaa4d0be973f4c5b999a14c543b663107da159890141f68549990ece9831660fb1e1879f253,
0x2461542f3a95eb1a1b1aee678ca4c0ec148863921ccce4f9ccd63e175d1228f32a4d872a1c5a1acc361945636f47cdf3c26fb3352b56ff12018494fd266335a6093a04e724a35878566c1f6a4cfc6ff6eb20fb764c18b38647861e7c94cfc474923bd6b61fce75d7cc4f5fc4a79d74de4c9efe31d321bb50c134a5c50785fd57f3b3a9c63a7e2dd6dd2dca6f26eaef47c9c3243e93a922492a04fa37f1dbbbd20e7524d3a7424cb285e3b21f150785fc50fede30d1ebbe14fdfd47b27aec707d502934249c33365f7459e0acf09549a18eb263a808ef5ad87f75f283bceba3926b190af59bcadfeb0c5630dd946846230038a8f9761d9c43a1947d6bd36f6885d5147114a71f8a00ee2a600bc501502934249c3348fb651653aa4ce430c8ef5ad87f26972728392a9d609745fbc150cc9e01e19502930dd94684c10a732c8ece21fc47237f0e,
0x69f68d2ad33733b693863a7f8618ee1d16b6186c904866a753d0261a652f3af6bf38d58d4a22db2a4cfc6f576c31d3fa3bd6b61fde1550e6ada2ddec3a98d1f167e930d3793eb316032ea6549bb91def0a9978745ad9502931fd0c7e7c3a2c99720292a972c7c4fb2ed811e8ecb30a3426085619a35d0e47b7b956721d8d38d08f9b1ca1e7ca7e565523185c70ca931f8b75fbcdd3873728e1bd9bbfc4663faa2c7f2837c47f7bc537ef540a4d06b0ce81ab0fc6f56ff7767c43273e2ce2de16e3a70e84db01c548804a34261bbb3997420465976e186ef8fc6f29f6628a2d3ad48d5dda92654d4acdca5058514e549a3fe0ce0bdee7a97e350568b84dc3a990970ab476f8abb43273e2ce2de3a563ec0806ed5d69b432a4d05ef52f7419c7fc26e1d09638a920f8cfddab986c759bb24a6b5a25d6da7dda400cdcab4cec1f5cde2e595f04b5a63abcf24,
0x529c74d804ccc20128d7fd65d58fb38216dc462931c93f37089526015950d1ec7cd05489aed6982edff4189b46b9a7b62a11f16dd4291081b362fa808f4305d74d3cfe5d85c26a0e82ec6e1a83ee8ae1f807496591d91c95c774b9b53bcd16b8a3b4454e16acecd527bb3f9ff8304c0c4dcfb635fe8ca23b23ae7bab6e3566b2fffd28a0ef3fe8e4adbfd28ebcec552778804fe6c0304de34b2fa3ee116dce2a052682f8ff8337b9a2dde414e7c5bc5ac74c27d83dbce3e8f8e51a13440841bf9f8891056137661df8e61ef5b735878633d8947dc7ec81480d8c531c835055c46593b11d91c98cf1f73187ec8b48ad2fc874885103c23969aa88a62547f3df2052096334452a512bc4a81499de285051d8e49acdb2db9df8c583a1a099851a133a0f982113d12ca4c5e4fcbde4456415732ed76a8b97fb493b4b4f99e99dc19892a4ceb2c831671fe9834c9ad68975b,
0x20456466d0c4ea1520ecb3bf3308f7ce2bcc6635b1daa3df77c40b25dff1b29651ae6ee6f316778805334ea6c0e1c7902313302ab2a37b8b266cd58ed0aa5689959543ab0cc88bbbb100d81a7c7dc2b78b6d029c83119b76a81498d905f1ff066f7acaefc2cdef74778f0bbc5031d901649f46c19cd002666146b3a842c901d92cec4f24199e3299b540a4d7686783517206eb961f8d05369cf8b38b7a538e99c5804ccc20128d88158f65db3820462933f3708952c0300aca86756766faa3e640ec5698afb682a7a98338b77e384d9c52e541cb4fc7c8982e6b38188638f4d8ec570cbb671f4938c6b8f988c447e593f4a554a6d5269c2d59d9aa4f767f3c0378304c0ce54b7d40c4dc20fb4a3635e3eb034f9c5417c7fc19933bd4bdc2e779a2ca1476393508f3335876256855831a85499f187426aa433e67e83f50a8149905509cf8b38b7,
0xa8e4711d4dcad42dd2d4addad52ddede2d5687ec43d91ab1a3b7a1385e6a2171c987edeae59bcd8bf855076342312c72c7aa3a1eb908e0d8f9c7ac6ad5bd18e2cc4a9346fe1d167452489bcad6c3f989a2f58d1ecc28f8f749d09463c287e3d632ea2286fa2e9549a0ed8e54354743915fd12f4a1b8f08cba1fba292563bd63d854cb2096fccc23de415029346bbb3b21304d0623cfa317ef090194193efccc27d2fff60a78784d632d43f963ea902b99a52c8d23bd6b77e6611ef7ff1e13590fdf56c61ab3dd3e3317494354446069468694ef100a4aefccc275360c45951a3a0d2901e23bd6b61fdde68b284d5b47bf08e49acdb46b934a60adfaf59df9bcd8cce6d6aa66756b9c435dffd1b281480e5bcc4c1d71f8b75b74b72ac8623c6c660ec6f2c27247c6eacb3389359071c91d9d11d4928a66c516750dc72c5eec63c740aa81ce9d49123ea,
0x6218e3c77e7830c27d23576343fbc2d3d35695663a6946863a7db476786d1669468f0afcee834a8611ef34778804dcec22d17f6c34a8efa84d9f47304f198cda9a24cdebd502933f1f70d2824052552eb39975d0ec0467416604c51a1052ea767e9b61d13efcf16564da857f80b266037cdb90166d47e2dd6dd2dca6f7163f941aee4753315f9658766d869502937319bf5d402e34494e7c59c5bbf1c75b2bbf0d29c74ac4d85419840213146bdec3a8443f9499fa6c3b28f6c70f7a3caa3e03994b7e3d6356a22a1ab7a874da8d1da5a7dc8db3dc1d9c624cab4cdc1f5ee5ad34b31d8d733b61542f2b140f3a95ebc65dc3433672578f245e5675665b634a9361ca87161f356f9b53f1cd900c74d196584b123b239240983d27796b4ea50bd9ebb8ca4c0ec1487411ce48f0f0b310ffcc1b1ba9a511c3d632e356adeae7168a6891ac36a049ffc3e,
0xa348c5323548d29964ec47247b61e4ce5b91e134a812d0b5ca75b02e6577e1190f0a20a1e8c18d0a2aaf78bb8bea308baa050ce81a7deb030fb713c826aae5d2c6e5e244b032476361102a631147bf8b2faf78f28f5b04add8c18bf8baa2e8bcda444ecce43a4424369a62ea7596cd6877215720b994c64166fd7500ba3fd3062ccd26ca7b1e75b6897076e32ad89333b3a95ad31d86342f65940f2a6314ec987a1cca933f1933a037098e9f9b95ba5bacfc56b5e14c5ac66147c78230e53b8b6032e8f51bcbbd0c67526ee91b163f53ffc1db2c8ec8e4a02d6bc2bbce83798f6b198814982b1e85eef431900aeb9edba2c2ee1a98bf48740aa80c477a07b3ab9fb39bf1a5d36a8128b31042626314d9afd247b5e7e39b0519854f5d9ce61ef34
]

private def stream2 : List Nat :=
  (List.flatten [stream2_0, stream2_1]).map (decodeChunk 11 256)

private def exportData2 : List (Nat × Nat × Nat) := [
(633,0x800000000000000016002001868165a0,0x1c0c0),
(1273,0x20c00000124,0x20),
(1285,0x9400900500000000,0x10),
(390,0x1410401800000000,0x30),
(1260,0x8000000000000000c618800182010102,0x2405),
(1327,0xd000d00080000420,0x0),
(828,0x5000000000000420,0xc),
(350,0x50000420,0xc),
(459,0x12004210000004a0,0x80),
(831,0x8400600100000185,0x181),
(1194,0x409000000000104,0x14),
(1236,0x80000000000000008211800182010000,0x201),
(651,0x800000000000000090018201820104a0,0x1008),
(516,0x24400000024,0x18),
(351,0x200000000000000000000000000000000b002f10041090441,0x8819),
(728,0x7610b0000e010760,0x8028),
(381,0xa000a20486010440,0x4),
(253,0x100000000000000010011001100000000,0x20),
(397,0x401000000000104,0xc),
(597,0x20c00000124,0x20),
(180,0x19200f400f3000100,0x8880),
(275,0x100002210f215f201ef100124,0x8c11008),
(197,0x500000000000000000000000000000000000000000020000,0x2),
(236,0x44020420,0x14),
(66,0x1220000000001140,0x18),
(243,0x600360000006e004200,0xa01),
(374,0x995005a4,0x270),
(385,0x2013400401134001200,0x1001),
(414,0x100000000000004017401820182001041,0xb001),
(218,0x90200000c0009020,0x8),
(219,0x20100184,0x18),
(221,0x80218024,0x8),
(291,0xa6003001961104a5,0x10271),
(307,0x18600800086000501,0x445),
(418,0x196003201b6119164,0x840c0),
(552,0x2012a01320136012184,0x5a418),
(285,0x41000001104,0x18),
(569,0x1160000000e004481,0x605),
(576,0x31001144,0x40),
(612,0x8e0030018e000401,0x3),
(613,0x2011320100001140,0x110),
(434,0x86113001b6011545,0x18451),
(399,0x8411841100001504,0x4c4),
(546,0x122000001140,0x18),
(382,0x8400340100001585,0xc91),
(581,0x611300100000085,0x281),
(89,0x800000000080000000000000010001000100110000,0x63),
(217,0x40030018a008a000401,0x803),
(255,0x290011c4,0x80),
(599,0x2009a00a800ff008300,0x42806),
(229,0xc0028020,0xc),
(341,0x4000000001100110411,0x87),
(39,0x1000000000000000000000000000040006018011841115e4,0x46020),
(293,0x100000000000000000000000000000000000841184110524,0x1c48),
(343,0x84012402000001c0,0x140),
(389,0xd00000001042,0x30),
(322,0x100000000000000200000000000004000601a411861115f5,0x18c1085),
(52,0x421000000000000000000000000000000000000000000000000000000080000000,0x0),
(88,0x800004f1,0x3),
(304,0x800004e1,0x1),
(306,0x800100e1,0x11),
(353,0x800004e1,0x1),
(1,0x10000000000000000000000000000000000000000000000000000000800000e1,0x21),
(421,0x1000000000000000000000000000000000000000000000002421200124010000,0x201),
(517,0x220000000001140,0x18),
(607,0x22000001140,0x18),
(657,0x1000000000000000000000000000000000000000000000000600200124011140,0x508),
(683,0x2008600410886000000,0x0),
(724,0xa621200100000140,0x2c0),
(367,0x2010821001c0,0x80),
(549,0x200202100001140,0x40),
(725,0x22000000821001c5,0x201),
(585,0x86010000260111c4,0x1320),
(614,0x22003100320100000301,0x415),
(567,0x1000000000000000000000000000000000000000000000000200601186111542,0xc020),
(702,0x2201680186010442,0x108),
(11,0x300000011001140,0x40),
(220,0x1041184,0x0),
(10,0x8011201500000440,0x128),
(60,0x300000000000000000001a01500000440,0x328),
(198,0x700000000020e0000,0x10),
(175,0x100000000171f2105,0x2913),
(222,0x900000011801180,0x0),
(288,0x8000a621a215fe10b575,0x4c44060f),
(379,0xa40900002120,0xa9),
(342,0x801180118a101140,0x100),
(533,0x10000000000000000000000000002001a00582051140,0x2008),
(144,0x80080000000004c0,0x18),
(499,0x1000000000000000000000000000000000000000000000008004200182051140,0x808),
(554,0x10000000000000000000000000006001a00182051540,0x4010),
(555,0x4080000040a102a40225,0xf),
(565,0x810000000002840205,0x47),
(9,0x120000000c000410,0x30),
(231,0x10000c004690,0x80),
(336,0x20030010c000550,0x200),
(339,0x20040050,0xc),
(408,0x5000000000000c200000,0x18),
(260,0x12805e000410,0x220),
(273,0xd0008c004000,0x31),
(200,0x1000000000000000210001000100210000,0x43),
(5,0x8200600300006000c600,0xc4d),
(184,0x8080200a000000000000,0x18),
(82,0x100000000000000000000000000000000000000000000000a201200124011140,0x1a08),
(281,0x2040000aa00820000000440,0x68),
(477,0x12000c000410,0x30),
(476,0x5000c00004000470,0xe2),
(484,0x20002900290000000900000,0x3),
(204,0x9400c000450,0x40),
(347,0xc000800004000560,0xe1),
(387,0x40000000000000000000000000000000002205860006010501,0x1309),
(401,0x100000000000000000000000000000000308020116011140,0x1888),
(362,0x140100000030,0x1e),
(321,0x201360102056c000700,0x10082),
(417,0x20076009000ee000610,0x12002),
(494,0x94022000000000000000000,0x3),
(29,0x10000c0014b0,0x92),
(265,0xa0000000210a05c0,0x200),
(287,0x1000000000000000000000000000000000000000000000003201200124010010,0x582),
(294,0x1400000000004010,0xc),
(419,0x201000086041520,0x109),
(286,0x100000000000000000220130018e010431,0x8415),
(56,0x320132010e052661,0x806b),
(292,0x20000204000002042204,0x87),
(290,0x5401000000000030,0x1e),
(247,0x10000000000000000000000000007001200182051540,0x4010),
(254,0x420000008a050440,0x124),
(262,0x12000000028010b0,0x8a),
(280,0x150a0130,0xc2),
(316,0x3000011801180,0xc0),
(359,0x20000000000082842204,0x87),
(213,0x1080000000000010,0x6),
(54,0x400000000000000000000000000000000000000001002100210000,0x20),
(81,0xee30e0009a008502,0x1c08),
(181,0x50010000048004b0,0xc2),
(194,0x1080000000000010,0x6),
(32,0x10000000000000000000000000000000420010001a841010,0x420),
(216,0x20007000700030005000000,0xf),
(176,0x5200d00004001570,0x702),
(179,0x100000000000000000000000000000000000000000000221700130090c011200,0x18025),
(27,0x60002000ea004742,0x804),
(45,0x1210000a02100000000,0x40),
(71,0x90106000600,0x70),
(94,0x10201d00b901d9000553,0x443011),
(98,0x1001900c200db00c100,0x7),
(101,0x30006000f0001542,0x4),
(31,0xa0000000600804c2,0x100),
(64,0xa000410804c2,0x180),
(33,0x220401040450,0xc0),
(50,0x12004304d3044446,0x8012),
(106,0x3000a000be000710,0x2),
(159,0x1200000008010410,0x34),
(183,0x3000a000ba000300,0x1),
(191,0x1000188900091880000,0x0),
(209,0x800000000000000000000000000000000002acb001918d0121,0xc400f),
(193,0x3200000011040050,0xa0),
(57,0x1000000000000000000000000000000000000002000000820407f3,0x3049),
(160,0x100800000690,0x30),
(124,0x2004000000000050,0xc),
(122,0x30049004490804c2,0x2000),
(26,0x1010602,0x18),
(99,0x1e00510051000212,0xc00),
(128,0x200210c01050650,0x410),
(137,0xa01010c00000183,0x289),
(47,0x41400c000452,0x180),
(97,0x1200910091000103,0x5),
(107,0x1200900496010662,0x22),
(111,0xb000b0001100,0x1),
(114,0x82020000000046c2,0x140),
(116,0x8000a004a0040050,0x0),
(69,0x82000000410805c3,0x411),
(126,0x82000000010c47d3,0x2021),
(148,0x6200000000004290,0x20),
(147,0x2c8006c0,0x80),
(68,0x700070002020,0x1),
(25,0x1000000002100210121,0x87),
(15,0x1000000000000000000000000000000002000029282506b1,0x8605),
(0,0x10000000001000000000100000000010000000000000000000000000800004e1,0x3c3),
(3,0x200c00180011247,0xb51),
(8,0xa1016c0744030407,0x53139),
(14,0x1000000000000000000000000000001000000000000000000021000000010000,0x18),
(16,0x402000001042,0x18),
(18,0x4800000000001006,0x18),
(22,0x82060018c200185,0x1),
(34,0x1000000000000000000000000000000000000000000000002221a001860111c7,0x52081),
(28,0x8200c2018e001504,0x2504),
(42,0x8600421000000104,0xc0),
(53,0x200a200860115c5,0xa1),
(13,0x2600a021ce8117a5,0x1165),
(72,0x8210860088001504,0x184),
(75,0x2010000a210e4002f111146,0x14c060),
(80,0x1041184,0x0),
(87,0x2003602100000000,0x20),
(103,0x2400a60100000100,0x6c),
(102,0x10000000000000000000000000002401a2210c011142,0xaa10),
(93,0x3002a62100001100,0x1b0),
(109,0x61000000000c2100000,0x40),
(85,0x80000000008000000000000000870080018e110501,0x18c9d),
(61,0x2000000002100210221,0x87),
(70,0x841184111504,0xc44),
(113,0x30018a018a010305,0x111),
(125,0x1034012600bf401505,0x20029),
(78,0x20212a0100001006,0x130),
(86,0x1000000000000000000000000000200122218c011006,0x2208),
(100,0xa01000000000206,0x28),
(134,0x4000e0030010e000401,0x3),
(37,0x10000000000000000000000000000010000000000000000000000000820001c0,0x68),
(141,0x1000000002e012c02540f0001,0xac1f),
(35,0x86002e010000,0x99),
(49,0x220160210e030000,0x11),
(59,0x442080240000,0x30),
(65,0x6008400ae010400,0x33),
(74,0x8400000000004100,0xc),
(76,0x600000082144100,0x80),
(46,0x601a001ae0117c5,0x21161),
(17,0x8400840084000000,0x0),
(55,0x18e0022018e000400,0x41),
(67,0xa421b400a6218e001200,0x1c0911),
(77,0x100000000010000000001000100210000000000000000,0x30),
(79,0x109000900000009010000,0x87),
(84,0x1000000000100000000000000411bd21a6218f311200,0x1c039135),
(90,0x2410f600a6808e105200,0x301341),
(38,0x80000000000000000000801180010000,0x20),
(21,0x80020000000041c0,0x30),
(24,0x100000000000000000000000000000100000000000082002401020041c4,0x1c00),
(2,0x10000000001000000000100000000010000000000000000000000000820005f5,0x3c8d),
(4,0x100000000000000000000000000000100000000000000000a000d794a6145777,0x38d01d91),
(6,0x100000000000000000222146852e0157f7,0xa001b11)
]
private def exports2 : List (Nat × (Nat × Nat)) :=
  exportData2.map fun (i, bits, signs) => (i, decodeClause 263 bits signs)

private def stream3_0 : List Nat := [
0x119af531e857d138ed81ad910ebb6c4ce81306a228723d6423526678311b775b0a8cb94889fe9e36094f05e25419192878e70ac46c3e44f4926885d27fa17a0936b45585955d5ef1c3a083f98331a73ce1482c82462c14cc3ee2b1fe8cef724fac56fe241a44ee83a271de855a80517d1b4845bf4bdd78c60552f5ab12b03ec1eb211a6239a362562d62b62ba1ed57114cfd07a66951b8ed0bbd6be0bdc9b5a0c8c338d053c6c12b4bb3fa2aaf6ba7aec91154d034cb69a2ad249a2c0609f499c20a0d0177e53c7c5d76829a1f5d15660e73ce163cdb6626d95df8792b1e1aeee89156924d04457699ae3a29431b4de963c8ab605635167b2677e58ff67d5f17f9a07fd455a61d3196d3a49340c58369aee9a893395a3fde0de9d7c580b47403b36378c8aa5a7b8455a68a62b85c57e55299ae83a21850e9adc2cd089fd57676c9fea60dd0673e3d43f19bd0857b027f995089cd27f,
0x4b3d24033f5c0e2e3275658601fb046347a7c71dd80058716924d1c32f9ba5d0bd049b5ba3aa0d833f93e8e2933840bba83941c53de4190130ca84a6d595b17f4d6e0145e04d9ec5de9244b24a24ba9c332e80f96eaf8c5895a11ed1c5a4934043f8b6aa83941a0c80aca7760257ce15776045b6ddbdd747b5b659ec5fec67f869d9f504efe2adf320d8e2a13a058bbbaf91891ea458bbd20da0e8b7a0dd71d30335a77187aa0d34baf6aec914aea9fb0eb4ccf7a9fd4eeaf6aecc239d2988daedafd308b1133c31e53fa6895399f25f2735881f51b69e85f5d0e5d555c8cfc746d352563c56ff9856d9226db7d10595d4f229c467a61d69969b69d9af439a46743953f8379a9e38368b3c6c39ab85d3a6aea95399f4552298395d9cf3478479d717233d251a56fbc8ab4a7f35330fc70e3c6a1cd249a1e7e22de7619e18cd1e67f90423791c4e6a3e34c7d77a1227a0f57d9ab27f671,
0x2ba94fd19c5de576616d29917e98459bf889953231a63adb69de47831e1f194781759b6fb3c875db639540da10f5a6a8bbd344c897fc65cc29739749c4795f0e9fc9359899593951d740da10f5a6a918d20eda4eb6da66272a6462ba284f2c70d7f89659df07db4a9fa6836774d2658d3884f492689dd98595d5f3e19d2e85f12747b027d26799708283405654d795ff1903d62502460cc4e9a05d4cb4a54e67d2cc9cc97ce93703e9ca989cd8ba380ad2a492f9f0d690f5be44e284f7c3a147d410cd874c5ed2a71f9f99fb7f3759433a49344ff91ecae95f954a6bb8ff98c5421c53853959fbdc175979f6109ea51e5a679e59cf05076924b363de3864a37c3a7f0a3d01ea030f69219da54d057e7126b954a59f9a8480e72a30f362544153e76c128d249a07089d6c8f45ddbedfa6116224bacbfe3d0df02e2ef44622ee2ef4c3a632dae47b4926895399f7d126126d26f4eb4e1a0b,
0x3df941bd7ab2cfaa89a80c468c3f8d772d2b838c68c1903a17a3ba3e91795a9a2982e9832739d35699d1b58c4a26a033911bd340e1120ebd7bdfab2ba5c46918951965bf2ce3e1c22294c31486c44dd810ab0a74f116d12ef0cbe7e33abad2ac18f6914d3f88db93d4f3f1a11afc90590490e906a2fa31f108a614eee7072412374951b147946f22d1b1a1bb1c342341f33908e924a0777383976920f111fd1c46dc8b51e46de8a1c9642107690e4c4e63e60d88e61507587d09ce0654e67f8e9e388d8494eb032d2c7a18c4ea6b66ae36381fc1c0d4cf8ba9930b3af3a2e224be8da7120425317c71c0cd6a13d344d2cc3cd48041bf1dff4e993d11b0caa74cd8b8d6e0e5ebc20db49f6c10768708ad29537d126f7e58db8e88d2314e200d34c4e8b2d4e181a6918d15a369ab05a36a9a9177e394e40446965da5469e78ac3ec4ec4a2ef504aae17775561d6d723d3178479531c95d9f1,
0xad8a445d6900ce319b046bb30aefbf23245612da80a20795399f400bad05af7aae8e1cc29fc8f5916b0eb10ab5b12b16b14a02a64e65cbe37da0fb0c67612989508a7cfa3f822d4e3e09a5b0fd0ab12b14b16a06a058c3916d417aeffc01f60c607e0cc8b6a67d0e596678d95ec1957121eba17fc1be9a5cb1c468f5d1a69fca727de58da9d7f5aa4df68647ae9a2982e27327125ffc03e8baca3c2caf7cc28e18f79fc9418748f55bcc565d62345d69243140f892f7c35a7cecb03fc29751d7282069488f59428484ae873602eb30b40a78acb2caecaa69711b2ebc71c522a2eb54073ba2eb4d038444b3416fa24e24debb2f5ef5abde4dbd21c31ed3a717516f3ad3af1a3417713401a6a02958df7e51d0e45de6150039c74d5903d3ebbd0959d559c50e4ad492683136718cd823919857b027d2672b4a9ccfcb6910e251a56937ce3a498669ab42b570cbe6ac706e5622d9839e3087f1237,
0x100e6129c777a22f8e71f6c7656ef85f056bf1ac67f907d0bc6eeb6291e4a97b57667bc5d6924d0809bf88999f8459917e91eb8f0bac66c11c2baecc2cba7af6d841f8eb933b1c3ee41a41263105bf8a30a34ab3925c32172131ff4734937788151c543c9e405343c4a7fb1d4b2a70edf27931c86f630b48bda41f2543562eb30a69e6261fd63f2b8ab2ab12b2b8ba51e83e566844f2e4a0b50e6fb4e3e0bf8c109fbb14b2db16b17b2ed098bad4a3a6aaefcade0207f92a6862762b3c71c3959585174d5aefa71f05774f0cf2175345305c5cea1f3a6db1e472eb3eb3a78633f633fd11b5044b4c52951792d960e69c88c8948852145d4bb30b2e9ebdb07e3ae3ee4173468d269edb2dbadbe70eb2adf279724356c721bd8c2d22f69063574d038453925c6df6bb25fb35a5f22eb9f0bad338b0eb6b98b8f5d249a23cbba70ee169c3130feb1f9605dddf38be2c4728f0c2b0a3b3c284bf1ac642f5fd,
0x109d1cc7109d342f9f0caca3be3ab48b10fe99299a7a7fc5d76010996f983ffc4274d0a287906303447ff86edce484e9e747ffb63473497676d5db4a9eb081475dd3d5865ae51d4357e63bb6a68767d130c8169f5e0d7b6eda9a1f1e33a0a678ffd76daca398eeda924d0f8be3a0959f8d4d0c1e62d6309b0a8ecd20ebb8efd130fb6ae4a34d8077ba9372b748ecd342c5238ea66a61be075e92460a5e31a7b71de9e09bdc95465cbeb38b71b738bcb748cbd361e5cd8b674a05e6a5dd38de6dde9ca49370b78cbfb4bb29b0dce5ae3d27fe86c8455c56403aab38c55b0eb6b98bb698baa1cca9ccfca3cc8bbc7f29c7d1fc4f79112b98ac46d425ccf94df567d589f2514c66cc1f464b3a4c78376c32e34e84a83f630cf9d1cda8bc911910adca42912a729a1f249cd7753b7924e25177d3958c439734f94d7d9e59dd9d5dea493411270a75e33b0945dd,
0x1e8945309a32b3438f8be697b5d3d76552c465ab6c71a36cb3a96cf6d114a9a09df8e8e787ffcba47a6bb2e9ebdb07ebceb56231058cd8d19db9d49dc9078b78c6adfa2cd1083e89f78e90f90d37b37d94dee1b194ad46bfe4bb2a9749d8bb8c149f69a20d5f5c9b68e15550b84137fb633cf7136d71d1cf0fff946b8449dca69e99a3996d41a858e0845e26e9f1b3936d341169b393ca230722fa49513885b245b4c972a6c1fac316fcc26427f910b916ca3a82c91aedd2416a86c67a6aa998e5fa07607d66d67e2a467559d7c4e9fcbe47a909d30ab18911b0cc72fc78244b19e9a277bfc63b35763963522daa4587c88969a38ee1a43e9160f4df2505964e4baf902217794cf2c1f356d2624474d053e58be6221a7d7835e3a8e63885e884d7657b5f7dd3e9046639fa65ad3457e947331f9c919eebad9d2c1500493d3f12df2e9cf9dcc7a512706169415213a7d783561596b,
0x7c0add623bf0493b94d22f4f8d84d2ea54db265ad83c26e19b1d84f586261531574f8cf8f12242c5f30d506b1a7476a477add2dca62b4d1db189bce8c39398abebca3c16aedb96a97f8cc37d0d1fb6a6895372752f50d7e972f3ef85986a618c54d2f30cf69cf718ad1de9a58dc6974c96c1ec3327c69b28c78b0d462ac31a5c869e19a6aeda86fe5e3435bc462b492bbad85b65f6dc78746da49a20cf69667d3a3a347f1a80e1ec9359ecd368df4d8d52cef5062a3b3f266b7993bf66979b66533134ba96b95364b74f09993ff2fa6b0c4ca26ae77ac6ac76c72c3541ac699de9e5b0afe4c26c1e68fe3501c3d926b3d98ad1bd19ecc33d313aa45825d14abb68dfedaa3d1bfdb10993694abf49bec20afd246f1252b452b1bf28ea0b2474905a8748fa999fd9ee39d9f4f9e43e434deca56a37ca5483e43e434f4cdecdf61fe4ee537a505629150c24c2ccc411a1c2221295a,
0x36398b584b69be4435a1fff23f135aa354cdd707e319e7de5b363a5945e9442968f0ca4b6630ed32c39ad4a06bea3e66b0f0ac39ccad896c5b5340c4a6a85c6fa1d8c7952132f97e8e7305921ec4879bd909d3430cd1e69ad231af15ed26d2a8237d425363ee15144f72949859bd8249dcaaf490bdb084ea5e7a760415205998c67a17d47cf3684f5603129a6f7153c731cbf212d3441ac699e5c57f1cdcb19e2ab473749bca98a978c208d8502db0542a53ef15134680de24152cc667ef205d7a223d663f7a34b34d7e954b37d8cf858ef4d368d378690d3c38fbe38c161fe384f4e4ee537a50e39f1b39a6d1beaa5c67fe477acd6833349bd9e9b32c9dca6995bcdc7c69b4928358d334b34d8cf6e53476e93fbe056eb10249dca69969b3d40fcfb23d3678d2e93e22f3f3a3cb87ffca384d1e4ee534cb6a0d43c92c767810f4e557a445e6ce9f1a6d248ef633db94d1dba4fe,
0x366fb4d304447349b7abe0c12a33578cf447a49307c85b08b09b0a9aced2e925efb7223d34142925ca6f6c4271ce52bc737d98abf4a859bf9bdc3c427547469dd0f2dba5b94c56a0d6374a569a183cc4b26116134d1e19855becc5576633cef61650f94104829213a6866171d5dd6fbeda39c84edeaf8304a8f106aaccacd2cd6792796b776d4d095e692bbad832f2f80f8de66135566566966b3c93cb5b884e983d92cc52d6c22c9e0f3289acbb2ed2a0ff4045eb7c9c87b6a8351d935a924d0ed6eaa52a2976c827d79472135db505c4a0b61c4cca165e66b219c6bc57fbd2baa5e542d832759a4ede64ded11b8679095054c3486b80f0d1f70d67330fff9473a9d996af69a3ba7c9df481046a812fbb98f49ce8b4e0c82a8674a7273284b276acf0dbfc3a5f2624e66a07e475b61e93a20cc0aa12d2f69a3c369d24ee474e66952cdf4dee33e1af80a921374986a9536c9e182670124d,
0x659c6518e924d1c3223bd592116517f8efca1fcf4dda577539e7916a596a1e0888f44b2b22958e7e3911e924d1db38ebd59217752adbed11d18d17dda5d25c6373b639f9aac679fccc8bb54f8d7eda924d106b1a6bba957a9300bc4c176ebb8dcdcff92ff8d56de3f8cee2461fd18e9b2583db1d84d854d67697493bf71a1fcf05cffe06ae88f4e43b71bbb8d492682137ab9b12111d18dc66fb50b4e7db8dff4e7e9ba469909d3438d1aff943f9e9c54a34bb4aeea85cf29e878b2cb9c11c6a49469ea4c02f1305dbaeea78f04ef4b7cfe042b7469a4971d06b1531668be7a65ef29a09e82f93578af71aa33fe1e871bd14926860f6116136154636fb5dd50b4e7db943cf04120a649db2fca33f206ae8c749268e1bac8b248729a8bfc77e50fe7e2ed2a170f53ce128c74928a98b32f13772d35622fd41ac69f1da943fb00f4cc169e878dcd166924d0e3a99e956bbb7c,
0x1c71e98029df9300abd407ee404bfeda924d082e0b2732705c7e37fb62135dd71d74231921eae6c9cf54a4459ba8a85c5add2e444709415249a11cd767f24638a98b34e72f282925bc14c59e5c6a0e540450f463a46371b75146f463a7837118cb3d18e924d106a69469d525e511ee86ea5decc2ccbd28db2f333926a68942a85bc24a63acb361fce8b88147cfe29f7c49aabe251ad3477a39d249a247f8633239ba1eae6d744e7e252381166a6f0e2a1f020453b74524911d767f246f8a98b33752f72f02282be4f02a171a39d24918e37ec8a0b0e25eb912192ea981141d1be9e1482e33752a46dc68a31d3441ac69d52e86eb768db2f475a85a23d4fd8e084e924d04265eb9121a9bb64476fb5dd4e74637ab24237c1ac59f6d4d08db16afd26e6a1e6fe440460f90b8f18298cf92746faa3a34f5246da4912c92e82135ac8a5639cc55fa538541cdf69e,
0x143dca6894f288e44daeec95b4d0f4244cc58197d984de543d995966673c93cb3bd2124ad3438ebcebb5a57aee9a4cc6b60d80de0f9984d0eecccacd2cd677a7936c1e1b5a49d249a25551bf2e60d26747fed9765f267bfc918f8e48b4ffee4e5893accfec3aa9a5ad6ac7467ad20c68dd8563d03689f3db5249a300b71e9a7c984a0262bb0a6be41217cc55e6b35b31a9e4b1cb1da45d248a64a76b6485aee4e47ca90749268197835217473661fc93351fd77543d3fe7939300bbddd5fdce4599d9951fe924d160ffbc8007a6c0539404abd02b64bf47fa49172974b00b64b77708e7440a3ae8df49268ed889576518c817f2e391bd7767dcbbdd8d1098a9f281db5249a16ec027c9e9a0184a62bb0a6bbb1e427dcabcd66b66653c966966b46fa5f98e463a49340cbc1af6cc62bbaa1e9fee3b393028e729e38bbc8b678722feec6ac6fdb5249a1bee74fc89869a6f8,
0x2f8ad74e9ebdb2d6232a7bce9969a3b5385502c7b5ab865abbb0d19d49dc8e8aa7d24a3c966fd2a82a7f2827f189fc0add2cea105965fb1230b512a0d17c6fa4460f8f153fafc9d3e5acdf552e10520abaa2f4966a2ef3a626a7ee9f2d741668eabbe3259d249a1c9fe8c62a7e566bbea6279737296b1dbc4c737cad98d4d4d4fe92486ea5a307ac61307a7ac859dd3da5ef2c53faee4e589296d343cba97a1bd026fa82cdf5dc768946d846405413185183437183a9e3e194e58497ff8a0b37d395da28bd504c35a5fd7e51e74f96b495a0b79d55d34775b4b3a8f70c92bf833d347f78846b692b540705292b492a45814a5563ddb586b1255765f2fc8aa524cd8f12dbaeeb616df6d5dc2a28a5575c92695a7a727e44cc580e44defa49274d0612b8f31aca69ddb8466a95b454a553904852a9a8354734934954ade3bfefc8f4d3362dc2333495a685dd,
0x1d0530d45ebf25df4c57633b9286f6a2f52d72a6966e9efd2a2e40a9aa86354136b62449f40849eadf32f1e431df6faa78d6e69a06278d0c52cd5bd7b5d3c4654f79d3477c3a0a61ab7d467902fe4a72adf4136b4afc1f8fb98c4128caadf5412ad75dc5b1b5aa5ae54f8674f2054b3a7e951746394137d84796b9536d9d3c70d67e33c81478d5dd3565450c6ac12cf7cfd2a826fb2d72a6db0e1acf9cf8b48dd9dd927d0893ead65b98cf56bfca82f7d89296ad8efa8137d4166faee2d9adb08cd96826d8e30680bc73c430a31b08e1f218efa9d3e5ae82d6871252d5b15b9a51150c2d6c6a82d57558611d686ad68cf56bfc95bd4b6827122a288c2ed6a68767d14c54bf00b7185acad249a1984df55bfe8f3aec2b33495dd343ad9996ec1058ecd2a2bc266bc013c7c2adf52d3c73b8caf88ca9eadf4926864b96b953df993db61c3e1994566ce7fe8eca0915f2b3583941,
0xd8e545e7fcafedf5298c5ba8bd341e19c5895fdb41e45b983a98f62fea37d5cd329a4315175bb32952d5c32b3c174897d53de74d24cb4d1da86f3a09a1959d3b3106866934b9ad9ad96d8ebcff9154959fd028a62693b40f94a4ace924d1c76d129807633d3529f3159a69d6c5674b11969a3f0979e8d8cded44b9b492682f3dbb80eb2722ccaccecd2b4fd3337ae1d34318b47a879c46faaded2ad26d237f2a787c6f3959e49a1b1db1ab1c994d248f0c97f1239540102434b33db3e994996dfd5b1959e4b32b35b34dfd5b41e174e256c56fa56f5ed74f11953d53ebf256f2a956fa7e936337dee42d082a278937b391e92ddd249a2c25c665c99d45dfa518cdf545e945d016eff2205e1b8ebb1cbaa5805bf961517a39737bda1cbd2a580418e456fe97b5d3c4654f8fff183e35b5bba316b10c50c692b78e3d3c02b7d3428baf6ba788ca9ef3a68ef8,
0x1a3b5010de74127b343e9270d1e5f1c6f3ce9a3a59d467fe479694b48632d6c1f2a6db0e1c85f0cafbe3249d249bcea18a9ca18d2f395982289caae0924e9b1e575e76123336cb3c56cd601bf972ffc7a6e53c27b9431a34732d6a5438458e5675be5d98cffc8ace3c30fa24ba4b29c20937127a52a6aaef851e74d8cef54fe897f6fab69233f4987e02887ff08f790f88f1a2db869b1d34159b25b07a18ca9efcc9e4f6ca20877acd66c6cd360cca49f1eeeb665ed4e1540b1cace9a12cc8152e5bef20bba9e654b9f798efcd8e9a0acec0d8d24cdf5f26cd046cb6c754fbfa46c04b0aeebb0ace8f2f8e66b34966966554fa24f52d045172a925d82b493493a7e96fb36337dee2e19b1d249a099d6e4814acdfa518cdf4aceb86e3aec566a96016fe584ace9a2fe3d3042a948bf32ee959d248bdcc3d117f56fa554ace3c30b724bfac9b81f4ca5b34f0dfa5b2ce5712,
0xe84e6ce7cce465347996b48bceb63caeb49b65b4ab678c7abe9d6be8ac2f0c3463366737dd1c8ae31f4db08cda286a75b43a23862921a9d699c31e23206be892cc249ab370c7d1d6cf58f183e92f9d6d159af38203e92f996d24af0c09f6fc4aa92fe0979e574846b62bf4d08c66115f60f9536116136158f166766532de19444de71d31485a66aeea7a823dfb016c4dad1949268155a38e44bccb976ea78f04effe065b4926815f155a39774bccb9524f302bf486265a2bf492683bb155a39774bcd3fcb97309272d7ac6d870c9ece7d5f411182beeb68aeb023c68ca37937f6e96e53cb7f79e249d249996cb5ca9b6c387c32889cfabed0bc63bb5811693bba4e14b361d3472b35e732de1021e9c9fcaaa39ffdd239132da4934363cae90a126615f93336cb3c561b6cd604f29e99729b0ffccca5e6ccefeec3b5c281961ba04a097ad5ef1c31d15ab3ad3af1a35f9a6879d32d2b35e7,
0x231a37bb0ab1a329a118bb3db123bf4ed0b8f18eb2722bbadd37676372af9ab18ea8efcaea02a329a091c9eec14c8c68de6f7805bf9fdbb0e8cf5af9ac78d1923d194c16841bc923d249a3808376c6f6a652d82d2f3edab68fb25c78ceda924bbf82467010637b7d9c617296cf61194d08c5bb5d952dc4a0b54c544722bbbf4bb7995a5194926867fb05846f463267971404f9dc150f9d9f59ec84ce467f5f66ec3a33d6be6b1e3468ca493476dbe8d38354a546580c0c7933ccb923a599d69a39cf9a1be1d0530f7d492e1aec687f03f9622b797104343a343184f1629710484735b55340bbb52343a212421279de18d6cf16ec80c0d48eb692468e77bf03f8de588ade5c410e7e924d0c1f2a64cfc3288b08b09a01898565553d63c411806f27fa7bc9a42f7048f54731c31f4cc28c8f0c7ccbcb5b07ca9eb070d84584c94d8566e8f12476671bb665,
0x24f7990425f065249a183e54d84584c91e3c30e8f32f05a66d6179929caad08116c4be3f2effe4abaac308e7ea49521106164ca72a77510fcba60c55d5618473f57e40cc826a9fdba08329245a248e81b608c7c3102aaeba7aecaf6f8c231a8a5185f685ba5e2c338ce02029c8b72b74923d341a8aeea7f851d07446629d3dda18d469a10ec01ee9f8c7cd04d3351045328a9a8d218f0cfd248ff926acab923d1689dda18f0cfd248ff92efcab968d34397b95aeea61c16d8218d24a16e020ca225ee62049553bba4934168a06d81dda31933a88a018a544e54e14e4771d8c616d968d34416927a968227f93deb1036924d161088c64cfc3288a01029caee0a85a67bad53cb1ddd34168bf4f0ce5ee56986bbb6105a5a3448ff94679cfa1d05b8c3db67f2d167d67b2d1a689615dd74172f39fa8599e1561247a225a4581497665563df9154a3254f5862,
0x7ee54cc5c33e088535e183fa3d2842b1290e2d67ea6872b4d195337d8e7b63f4c8d773dc7ce9fe3c3f5249a398f4b22ecc96b8fbe2925ea27691b5dd94d2af28b76950768022adbe4e43bea4934208f8f476b755df4a3beba30fc0c32d3bb7e940dfcb6960a5b05b89127979aeea881380ec2a927b3919fdf3749d950549268267205539da250e5549d032098bb4a49342aecae9a39d3c6847be2c408a3a4f72e3c0e94169c8a06d249a0d47f28cf3bb5cd82d24f52d042f327be0748e44eee925613c68c640bc329cdd96fcdee5c410bdf80a92aa72ba777528eabaa972ba6a34d08626fafd3c3196c16cb0a87fe54c56185975b32dab09e3bb196a9cfe4ac30b308f076092e265b4d1b44a45896ee30e45d64e7d77689422309e201996d340c47b1282d33030df5fa4b4491f6894395307fc0270cb42b2a0cafc857ccb5e74b4694c54e5cbc91e8a8a2,
0xf9ee521e9a1611bc9ed58cc539280a35d249a246e53637d33d76d3248ea48d349587a7256bdb975cb6ed82fb1ce65ad9268a9cc57a35dd8d1d21d13ea54cc4bae9a2a02f851d87f86d5f177b57d18d17d44f17da9015f55811f36d9e8d4769a125533e54cc49a2a223ff792b3c808c12569251ce65a7cfc329c9729ddb646fe8d64f5d921e2bca84a6eb6495a54954df8243d48292ba0235d141af1a0432417297640da38959c1100a0ceee9e747fcd1ccb69a2d9773dc7ae9fe3c2e5a49346fa08e0957b6465765d3e15d57446a483fb026720d3f1f278c7ec82d186faac32a643ae56e5e98654b4d0fbec7421aeea87ce08e044851fd2a54d55a188f753cd5843b4d13c48518163a6cc24d4531f89eea79a7c3fb56cbba462e51fba84187a7256b8875d704b64b89bdaafca9cecf0cf8465249a253637d33c8e3f231ce4ad7b743cbae085b6abe43b6c87f46b37b,
0x125be2a67c8dca6aeeb12e628b2991554ab6846d908a8d32ea00899bc15f92f8aacbd9aefb4d1eac027bfe3057392dfbba3cc8549268823825919857b026718f55b44f3e235ccbaa9bf8a4ad22c266cb8a39fd920c849fe7cbff5ac3a3f6a49346dd3943c5e6a02807266b63cad8f64854d0a1ea27ff201439adfd8746b627b1fb1a7bb108f9c789eec070723347547b21b2012414793ede27da8853c588d67e042a5695f3f80ea8efac8ac9e0c34e83e34f4ac6bdf761d11ef1c33ab4431a3338ea4746a34d56d2554e520d5d5404d1d0152cd6d256a12212939adb01014055d69a3a047261aadd343ce9a3be130dd0554e94e786bb24a8fdaa6bdc9a3ce2790914ea4ad24952cd6d0140544d8008a4ea742456ea927f2a6d24ab621158a9cb115bcb8822a5d24954e83d7bfe07f0e895b958820f7c252e2aea92b52a690e8d6b0a272aa6246bae19446846b7a2,
0x1c35631ed7a37c3a0a618e8d34139aa9bd6aed9f2af7825ac38779220c288c6ccba9cac9aba9a18bed343a7aaeaf6c1f8be9069048fb8e88e024cb939905ca9a31f7c69d194d0ad6bb2bda34eedb2a74166fa4176cbb9185ee4ff1e0e8d34395b97a618d3d3431c8c6fd328e232b0c2197f9bfb7faee824a9ce1cac5f47f48754c3d29e687aac221eb8bed248a0c9a65bd005f6a46e37e53576d326905f57b5d3c4683f20d3f1fa9a063e0d634c5f47ff869532738e7042e53e74ef4ed2785f6869e54d21c5f45f69a09ce39c10eee82469e92462e00438a7287b6e17d2dbb60bed483d04c3fab3f05361e5cc1a826716e3633179415249a10519bc13676b16732c8f47c54ab9d98859252e99f50fbae517312e82a68fb7010b996471f7c52135dde0a9477d782382555d2153aacc2e45ee6591e924ae3ef8ba89d8d07ed492682a5835fb731e9c16492d71f,
0xfd364ab624ec99f728b98bb08a493446ffd933e46f7c496c4b9a0d54c55e516ab2be2d0603d9ffc4f39c96f822c265982c7addc0f1323cd0ec863f5249a208e095dadd5616646615ec099d56cfd385d918f83546042c0a52e24e6f8efe32a68d6be6acaac6383bf412996307e121d1ed1c321b5a583f5c7e20bf906915afd8452c1abe8d190ed0f68e1a1e90dd4698e8840450eab8ebe27cd194d1c34a99398204137c46918a98229a2911831f06b1a63a23faaa64e7c30204504c4690dbdd9a3ce21229d9c5249a099cf9c876705ca9daba23c278c2d4ed3bd58a65274f15a43100d5d28420229a12bd77530d683c27949cc2d5843b511a4166b738182014ea9dc254f2e89b99a190dd342eea57bf0c247f25ba939acb03a5765034dfff882ea65d4e47eeeca9a40352a68d7c30e0eaab5be0e2bc87c55f5b61e97a31fda684c37411d5a6817d5ef95346b,
0xdd475d0fcc6ac6f38a49342ecbf4a75fe45d6b2db8bfc89559c113460a4796924d0f0a4370b64bacb353e679fa5df46e9c184c7de687ff88a2d4657c7215b47694f9044ec57ce2924d08c21350b5dd6ff78521b8e3a5b259ae84f961df49ce1fd64aca8ca4641a94ac59c87cd6aec987a82ac811f29cb6271d5f3569e18797ccbd79022148546534269a67bbcec544668c5d94657e5c745be21d86aa796c6ac76c72467492682f5c89876214896497564a626b0422ba8df65f63124b4c9285532308adf0f8e3cb6373798d626f52465249a1c77c9c746bcdeccec73947822c8af7865f36a0f2af5b0083542e1c7fe7392df22ba87a9e2df20da8d31375822d4cdf21d1f0decd19492681ba8e155d49775ba7a4e3b24edca7eaa1ba97597797b3059a9f3beae23e28d9c51e5c6bc469de9e4b3c7ea4934338c66843d3996471f9c17c57bd7c35dd6fb213,
0x1b99d1be1d3c662a2bd2e254e388fae7e4a53f74a34c92bbf7b894bb2a0a94b28fc4a8586e2217d38a4c9455745249a2c8f4e64e0b8fc6fbdece26c48261461037da73ba06ea3b5220a6874042eec5abf4b8eba1a8796a8217dc38d3ce13c8eb4cea68bc5052e8aa4551d45fa62d7527d3709223a292440e8b9119921a9b88e3af871776f330a4cd55a8f36f2657608415c7453c56c51f12924d0426bba9cee3b547445aac287ba2924d04564b2467c44cf7914abe3af8f26f110469ea4c09c8c1482925e471de3a35e6f6674a4d73c138857ba93518114e45ea6e25249a096533d775e452adda5d278ebe3c9bc4b009b717b92cd3438ef938e76999d50b0487943c966924d04269cea174822ba4941ac58c59cd8c54ae7c61986976cdeb7d9098217eb8d3929890f91d6d89c74f4ccde3e46534115925942a9918df6bbaa16e3adfe3cb38,
0x25292c945c6bc46c3f9468214caeda86bc8b92b939a592cd248a66eeb6271bdc5b7b8299a2893bf87a9e373299a78d2c73332c1a18a36b8e3cb31328ba07d9b91231473ae8f1cf3a51349268155a39a7cbccfcd466267eed4a49a084bbb88417b976cc04d97309f12cf6477ea5ed840b259a684e32ffcc12ed248adca24fe4649fbc511a1b260a68fe09368d9576ed678d78919535b21b15306af33c40425f955460f0a7da86fe3894d128e30f2fb2a7ac631e19c9de74c4de3cafcef61fdf0c766aec72c6a3c34eab2fa6f66faba229749e7635d0be4fd09c61e9a119387473014fb5db567e1e24936034bfcb6d62e6b0dd28d78a7bc85ea5294f50465342ebc53f8a3e94e14f3484fe519e66e5b363a4bd23c3292d98c28c3ac396d514fe1dfa53ae09669bfe10538ec08ca9ab30b747301567129f4632631c97426e77120d66ad4179d5c436d50de1ad6947727313,
0xf2843be16eba7fe525654b9f622924d0bb6a1760031e45babf3e6ab0df478712d602298ba4e2773be1d3f9312536234368f4fbdf91f8e7c8922d7832bd8f2d3adbc6ab38f0d3437da82aec942bdeaeebb079461ea90895416107894d106a373ebd1c2aac62cc2dc29fe82b0d61f89b59928a9c388a8f0c0a5c4259e7126e2010954a6651cf0ca24b561e1871e19532a1b6f3a9a0f0ca24be37d2ffa7a54c784db4785ab4925dbc48c154361c558e4b0d6715f21f7f9e314da19fbc533449e5f16ad3d28f6ca0b289299953098e8f86515333c474bf2331c45340c2ede2460aa1aeb6f1b0e2acfc49bbc4ac248eacef2ab893b49f425d17d14bcb569a270fd249b28f05abb6606e8f01a5329f0212eee21dca97f286924da77b5f186d45d4511852a5a24f75b78d37d5679533104c53347e6314a53136373f75ed74f6351190f50d49346347a46141097ced66e24da7d78d3,
0x1fef114d041f246bb6a1b2a64e608f1a49af3ae4e95e41f528e4b27878879d27d5d120fa6e1e3b868d795334dc4534622f84db28e4b251241ef3a4fa95e65aecbe56b0c440a34ebdb3b70db0fe4fb5c371d2a64fa41e41f44b2bb3c77e44b3548b0bb24e2467ac289a689235db505a450d953bb139823c6926bce9a4996936d71c87416c8f9f3c2354f2c49b4fae49b7ca48d326d4a51ff79d347953316b1444764a26eeb61c4f15e5a90243fbfff49e2c7a6016f9492dba72d48b6dba6d8dca77a5135c3136ca9936d12cdf0a149b786595f29a251c7fdc7597c21f0d34de204a09259a58271d61198eba66a64df0e9fc8735d720d605f29a176d42c9369234d43529654ccb49b49368934116267543634f8e9534a532d24da49142938acb58a1a4668de99a74fe1e9aebffcc02dd2d92dfdc126d346238830efd23cb0826fb2a662d60d3a688f0822879c560,
0x59c6146245bdfbc8ec8d572c8547248f48123916fa65f69f18724f5328aca7adfbaeb528f8b51bb0a098f48f2d5307135c61e944ed6eaa8cb89104c8d535728f232a54c1cbe3e3eb254f861d578f7c40ca6bf129a7e9160894525d92717c7eb7e5ac2053f2f9ab18efc07bb0caf987adfe01a96045a8c7b504cfd535728edfe389167ea68e713b9fa6b66e71121b2737c316b254f8830f488debb2a0bf94a3911f3a9437869ab9472051ff78f045d95ed74f22187f11a189ae8263d230f5c47896fbb016ea31ab069d34461f1294d1bb81ffca33d356077894ac2abe741bba494d5cb210dd54b3411d3c6edb638bf28cf58b3a3b0c07ca6c888c3d3448bb7fa85e229a0decdf49cd4c49e097ca68be0a5889c1fa8e18f155d6285a76b3d6c7b8fd4921877e91e59478414a53f1beb84ab0af6ba7989eb0c54f1fdf01190f496d6b4adc7ccfd441efaf1a7884a528b1ff727
]

private def stream3_1 : List Nat := [
0x319ff2d59e999c3363470c3b75a763563b63920fa6879d1899534f54a1dc616a42acc4ac0814f75a11f25b8f9d3f48f9df254c5bd18d506c05be9a07bec093f1272b5ddb0018b75583e7434e8c63df4d09da6fb60032fd7ca7153f3f4f12f862953d62319128b7cd5b7f8e37da6ac21fe4e9e7ea16f56155d9e175b1c16fafca33de89aa73e38df72bf03aeceb363da2df4d17c4edc05f286275834e8c7c4a683f711f345bc6249cf860495f1ef5d95ed55d78d82956134724f95d8a580f4a0ca0babc8cf9fa9a3f28cf1e5b0530f7a9ddf128a4f904c3357f35d92847be9a0eec02e70ca4e73ebbb905bf4c7bb7992847be997c93f1277137d39f43929803c53d35ab6819c662b4ec6ac76c723cb4d0f3a95ee82ec7c1a38c4d6b254da7f8620579d1d51a75d95ed55d74f7c08c3caf231678d88d72390940352341b00a25bfa1a045fcf126a51ef7f16a34154075af,
0x6b2796cbec62c6ac76c72635340f993dd31628253d469dcaec1774db478ac4f8c2c7ceb58512a2234e38ad63e74d094953273a62c0f99078f2f1d9c5ef59b9fd1e186dc618c5c694a947a0b56be3aec6fbf90fdaecaf6ba788c3d2ee687e3e234677241f4f5e3e728fc7446fe4f1a6b63e743caf9aa73c718c73f8c82d2fac2ec3e63e74922a6e093cf9cb4d9fd9f59ecc6a961771c60f20b4f9e13966a92cf1187a56f466c68cedc7cebf278d55d1e5a680593ffb02df4fbfc37e4b0acaf8e94a688359b13f13dd31626adf34e5657c5bc7cf865918d6049e6fa944f3527c029da9d0c1e53f534107dac49e42a944f32ddc0630c3e0fc7dcc620946531a924d12aa9da9d6ba38053b2f730be010aaf6aae88cb895d8a241d6ccec7a6ec832b2e3e242b5f946790ab41687ca6aeb8bb19d90ad344e5dc4b7f347c93a7cb768a1ab90ad32fb18bb89bea5149cb7416,
0x864259e5910856aa0d4e1163b52924d111bf92ecaf6ba7ab088d086eeebba3e2305852b7b18fe411b1a9ebcc583107a5ccabca3bc505233b6066ad06a540b1c6769a25458e2153c97753cd58446bb2bdae9e232d48c88d09d89d99db8ce8ced24a33d294d4c895b540f5cadfcc4474baa9e35b54158fcefc30cf31f09eb910856a235e37f235b20fa841658e5706a689557c7d631c8c63c2f9112a87a898f7d80f27739478432df74f6d870d5894ab0b1367d6360c8bb9f52f78f2e707bea98392aaf8ea27ac4631a7a687e91ef6316e1e23ced87389ee9849ee56e5e86296efc27826356ca7163f12928f3a3132a63e634e3ca41ef8e627cd5838521572b43131929492b5893f7160cff01a5a640b2667bec33e9ee90ad671d157c577d66c7a4645764ec48175841f54c1c9557c7d6288a378f9d4a38f9be3bd7d32825cac69cc6b0fc9e355860f469e9e2f18de737,
0x5d8fe1195dc5f6970ccf8e9536a1a3bdbd07c24e5278f4f27c6e66cf76191a58321db896aee2a9534a318b30df3865111ba145edc7f5c75294d161ac1e14a533336d4f527b6a2b13e7b730b4a0f1294d12aa71139a89eb06e953233217e18f87ca7c0ea8dd47ca446f88d2cb5f31829c3be43a78a43626e7ca7c77af65f6315820f8d3e38f2ca2c624de637eb189e26354f5a09601c8b2526dc67d4d0370aa8c7aeed87129834e4e7c4ae2251a7e036104e45a95a8cf2dfde237894d0c62cc2b97c1e150f584a53336c3523ea0fbc8b2cb1c7c478e8657d89f29d6d82887a32234336e8ae94a7c77af6315820f4a53cb637635391841789d6e0f7894947e9e25f254c69f3e5819db1893d18ec2f94921e11ef947b19e2ce351614cd48552e5214ac54c7f26c9e5f998ecd658e58d6c6a2154d11ef3f95acf2c88cd6cd2ccaaee2e6ff19c89a42b4922917e77e15fd,
0x3b05e3b82df30756fc6469a52f129a20d66c529c4be127cd597c72a3cae8ff8e19c9de74c4dcbd0dd589eb9f183bc393cd4515331e913d59f6b0d5d2858d7a4c72a2a98ec77805c1ffe7d4306ba26c79f53cccdca91caa529a251dd1e0b4e54cdf89bb86be393ad8a97b97f12a98384bf7ca683f5f1f5f887ca60e3e393d939b8aeb254c7cd1fd44690f949268cf8f94136b2516234d294646c099ccee39d35e35803a2bdea02d417d3e52a98dcc632a6a222fab46bdef1a796c6ecc6355971737f8ce42b33a8d9cdadba6ed2a6dca51631311ae9afeec080d930c8d344aa939eb254c8cd286db1a7c3288a99e747546e17d5157932bd5ef0a3c694f9e5d0d0c7f97ed4a50f68e1bd18bed522c0ebab1a66bada52924d03c27c588d34a54a1308c4a59f0d11a323602faf6e4167ca729181658bed079a3d3c75a6e62fb4922176a0be905900d3c307853732b757d,
0x3338c1d3ebca38301959f3ebc16ca3927f11d1dfa4df4975dc479633ccce4a3232ae66e9aad481dbc9c7c7c478c72516ce8468f3ea68cfa0d68e15519d4a57f897460de75c9d47f3ea85f65a106d66613656656673cb3c988d19da67b30f73fd42e6666d4bc9e21f11e320f57dfc2c28cf8d1a2b8c1d3c6c14bc42e74a82fd3c42f9294df7f28cfb04d8a51bfdc94ef5e74cdda867f41fef67d4ac2eb6d4333e2513dc4cf81f66e20f253287310c1bebc16ca383093d685d1e33ccc323634acc23af78f6adea09c198b9bfc74a4f51c5793b8c0ad8d4d0e5ee56a5e3234517c7469b1d989bcec45927b1ca58b2fb18bc4c6bc232b183acfa5f460d8c634d8ec93dc24786883de787416e4bc33ce989a909e0b1cf098d4cbf3ea4a528b20f78dfc199f0c6dad479db58f0683e196d83074faf28e49e3de3c39f5249a298397c25507d9b8c45a2a72e4ef3af0e556ba2bcfe356cf81fb557531,
0x4813d939eb16444397c27b908c6a2a48b295c52afe9517fcdb48a9447869b15bf1b900e685454d0a26a1e714d8e0100500ce84f534109a95a87c06ee22d4d10ff12b27b1632197167394b2250b438db4f75fa48a9a06e4d3388af4288c74894ea1bc88b50ec6067394b060e5f2bc904013e38792a289a42924f221b2422d28e51e656642d4fe3050e28278094a77e97d9e41b5ee14480690a89587f32b2232f791a652286bf49ee9f8c388329c74a8cc859e6bd4ca687553672197d8c5b8654d9c5b8d8ccc7497d9e602529ca84a8e135f045487c715f0fe607c327c663f17f88a924d0faf5434870dc2dc764e63d0bbcb262544dde362fe50097427bd6105376a9e9f2881dadd579c7c188f0a44f4e33ea60e5f09541f66e3103060cca5fa79d506af43470aabb592a8a44ae94ac62cc2ff12ed86b39ccb4208ceae8aeab24392ba816d86653ff,
0x1288bf71d593f5915344a3913c6a00cd6a40c00c5397fd68bfb2a6e494139bcec6bc25164ff37fd3bb07f2454871099f1b52f21e31f156d5b76da2d4b47ab3c8798ce18f8cdcde75a928a0fe42d29a17746058eb43e36a50c53a632145326cad29a0cc9fe643874f968fd3c33cebe25141f465a534446963a90a76bcead28c69eb4a6867385b32f3e30621c664ffa3392509daf3afd3c329d4d148b05cea1f8c065248a9b83e380d6abc6354966a429a3f06040167394b32f3e3438cc5406241622dc33fca2af720c853bc60a727ca4a60a7f99e4dccc74a7489096a4a93465153ce995d1b90baecf292ef8bc872478c7c507e2d4d060e5fe7127cfd20ca4e19f0a5ee820ca682a32cb6791829d5e52f5037c190c5c194926843a1c41912b0fea66bc6f1a5e665727a7e3276fba65ea6b465017e984f7c5e43923c701673a90a6804,
0x6a16636e76eb3e112c103eb98ef31e9276f62f9f3702143bd2a237f22020a3072251ff231d587af9b9628c6c71601f4a1ca0e901824395af40fb91dc61c512c4af658a490ca8c4c624a7cd7c77c958af540480c9537711898fb8e90c1bd8a0d628466d95b4194d105b2c2a161834f6273f3f705ac7ac7f50a495ad836e093cb4d7fd7f6bd42456d11878d67c494db3a9bb89e4a1a24a047c7a8578707297657b5d3c4656de45392a128f0909390642b83a1549108e641f3e93865f99685be28773013b8729a3441f06095fc25492e42ffafead293865f99685b064b8657b132f22a7ed3e603770b4a673335e4194938bf4d270dc8a257253bda52d9e529e526b6a85248e2225ad83ea8498bf0948f997f4c857fc49296cf2e4ae63d1767f231d93b7bd9b9f3ca1c10c14f5663b11bf91018d9159398f489587f2c97c3,
0x4e4a8a6733335451e1b588ea8cd2854c99197b5540f091d6b2b59ebaa2c91d814ca1a4deb2e853439177f289930ae99ebb7d21e9bd88e56b57d3bb2833e118de78ead5fd649a2f855933b565dd473f8b8391f920a3ba3e8d98daa48b929ed47848eb58f85c94926816139c5deae6d1bf64e6130920c15e8cf8b90433b3399bd7e524bac4924d6a6af545c99d84511021aa9abc93c4c982ba17314b8257e5a835722ae702411af6c8cba7aecc6fc8b8e48da9af688328383f7af1f72286d88d78d87f1e58e72c756b59397a68f3ab8849e39564e62c2ecce0fe5249db506ae08311e94b33b67904a683418df5dd7e17ba4e9299f35738738e7404a93b7bd2879b962a33e465d3d7657b637f9922ee2bce91b88383f1f72286dc120141d8127f139d536335721f046602aba61643eac465c488248a9251af0fe3ca55aad67f2b0f3a904d3e11ce8ab,
0x142cc15fe5806162ca68a3855645cfa542cde6d91ea4934411c92764abe646d8c50c47858ce7297206cf3047f94edcc3273238db22a493f39d06b1a645276b1cc82391991791b8df7af31107941d82f3b39c2ba05c5188f6aeb656ae486158e89756a0a74595adf579d54f5b13be2d4d0a1aa17761e1b2a9d4d0cf1e49db50a3e1f8bb8aca38facc16d94f277b929a1c964e6496d43f292467ceda85f1559226051c69182a9d774e51bf1c6acfd22f137943925a67c8dac8e9052676a2b1eafe34f03ce0f14247e7b23bae28e445519a311e94b8c567953a81246637c8e88d87f2cba85042acdc98147125a64982a9a724cb5673a11d4faf0472331bf22ee2b236e488d87f20f99d78d28d2c75db535ecad71c2b24d97c1c5790f1c02b6c87a3d290ea0347392ba0472f8aef8f4a9af6722a2e65db57d56be7959d5ffe0e4a5594c76051df0305567,
0x298ccd897315ab129a28e1554ff925288a80d1d3b53446bb51d6cccd33d4d7b4f16235d4c7593e13659149268823d449233e76fcac9cc5dd4ab2af92d2f1abc8d925f48ceeecfe22c9c5749507c043cff2be2bbeab2f9341a6bba3ce3d459492688d38351551c252c938651150d5f15595152af69981774e4ff2e0eaced023f8f547747d0786cd7045949293b6418a39c605964e614a8246dc96a65aec935c69e8ae511f17267a52e7418a4948da64b10e8682672b9e99b1f5daa8522e4d10c0c1580bd60f130e67a33af5811a1d156dd791f593078ed8ae6b1a2f639685230aa38556e8e4a49343f245ec246d9ccccd661c625cd08f06b1a62ca38554fa546d42ed9b71bf8b2925733da8b0ad618e47d540a7ad89faa2a6fe3cbb1b08b2925b74e4c4b9946e1949249926b5cfbb6dc715e43923c6ae27362fee4a4934133941a03f29a14e,
0x8a95082a49338c66f388a37c61044e7179b12059ccb2022a1886af06a8daab2c03059c959cdef81fc56fcea493411d15316661e9ceb7312924d10fe5973cfb92ad514923579c73f8def815b91d5a88cffc8d5c5942c415939925abb20906a4743fa65a999cd26d054d122f23710a821c5d974f5ed535ec23141aadaa21b61fd90abeac2feb0f285a0a92521b21f2364d238bc6a066f70feb25155f86ed585347e0f84c533b1e97f142157916519b16b5c923f24148948d4711b3545249a18c5985b85051a706ac45df5f11834ca6bd8a0e484ceab69f3f8aa14554355969e879fe7803e3d750f4ff8477c1bc592acbb8d5e1b5c1cdfe2855f480c584f65c54153ebb38c7eacaecbbecbf94d4950c0b98c153255aeeee086d593f8402aa2951cceccf6e67c2edf0cd953cb240d4fa99ccccd51611ed656718524a1fe35d9067a68faceb49156e7650de0,
0x1724cb42733d2975c27d4d0497136992a65594cb8a2e22ed3e15550b5dd87a3e8ed293078e626204a7d41f5db52604e460a9f5286a8ac3c1f543faa132cbca624b9e548b8c46bc3fb20d1f5862d43ebc1ac69c9199794a1b068f0c46907946ac94ca23202314ad76b5cca6e91b2b3295aca0d435657353446bb18b30b70c9eab0aecaf68e3a7bd2d6a091194cd0aa16bc650698fff20cb250d5f8dbd405a247a5a1d125664f545945ae8640fd450c6a2c0706106a314926869f62133bebc1ac69c9060797c7299a8cde6a53bbd4a8258060ba8a74f5d95ed1c11a1b54d21b152abea065066f6b25155f86ed585345f1f04c54131e962549d989f960ce66665663881708fef3ebc1ab02bc4c136b3059eb8c51209ce2ef5736e6591504506b1a68db94d48d26071c60acc37a7293322a493411454c59987a73adc4549223a28d59e2d5c8752859062f7,
0x1834df75850640b25f42a8a91615e39239177175b976ce54decc2ce9ac59508817869135fa854928b3e6274a83cd8586a4ed4dd2673331c0545399649c1cf9f1477c426f1a68328389bd1dc7971a6e92ea34751a46671b3baa4efa46af9f53e0a1e726e69ddca131c9abb1abe284dca1d5648880f8a7c7f320d97f2be28d3507a23849f4b5bb5a89bd372ee37d3cb8d3d3a981d9e58159ea63b3cbee534423b5245d76d33dd89a2d977320a6bda28fc8a54a5997dd98d59e62058e4f2d8efb9572b033194bbb33cc49c52931cd5fcd7633bb95249a0898c5985e830c83ccb22ecc96cf20d634d3e93b3146da65935f0bb868f7204aecc0a9938739182628a2222859828e180c167d23153943db71bb9129a24ccfade250bc628aa1fe25e23d7052fdcae11d0a5f854be29f451aac9a54771c7966f27d513699aacfa927dd2,
0x5732c93c18a68b06b360369f6616a16638f91791831d7c97ab7b18e9277e6030c4fc7d7bda82c93f1281f871b0a68fca35e1fc81e2e23650576583cc2c7a1a02603690bb67c7463327f8c5249a237c6233ff2c0508c82cb6048273b5bd5cdb2964749a3a347809cf6147416b9179235055cb094b24f6794561492685c2052692837e1ddaf8c36dacb3631bcf4f5acedccb241bfe5f8f24d93e1f8a3e684579628bd8dea25a228b38b4a16ae5202a048f18bdd732c91416ba4934469a52d50709cea165e165a2d75078718a5248c9143a202b59dd93499292432fccb2143b1889bbe36e9ca1e227d3205eebc6a0e5e406ca1615524b5f15c1e5c7699fa2383cfe31df36e432053c5266acef06078db6058e52f84de84dff874a243d5cd8d5c89fc5678a54c0c961296cf452c9cc24b3252b5c99c5229521b27306b421619aba09917717,
0xc2cc0558b94a6bda84b8b9492bb732c925a4840b9b6e878c3cbdd96bb509bd09a1276a6fa457925dcc5eb9abf99f3e28448a8358d34a51c1a574f8ba5fc4040aa1a45eed06b1a6fae94b76a68243adb53f899eec4d18f99972d65ed41666376bb529ba4662cca31609f94177b5d8cbe3ea90da167c6fbac6852b5d0d4d04e277512b3b0398981682c9149290d9399ab9617ab06b725049d492243d5939dae6c6afccb26a3f9f48afb9a7287b6e3752f71553c8c3e6d4926856790da14b0f054c9ce9b6875cd4926864731c65d25d4539e70511b88d1d4541a8b2b22bf28d787f2218917d4322826e634756193be96b0c8315412c88918e1561bca9e54b58628d3923ebdcc6e6c1bd678d511901b9a99068ebb7ac316a1e2ee660dd45307c69c91f5d9921773541ac69bebd04ea4783771929d6da8666b2,
0x1d86c1f7a9a924fb2b9e7de1b0514dd4d4923f12f7ec6e0c2e6d492a2700bdc62925ac3146c8e521795849a7a4bd28342dc02f7b0a688476a2a1acd0e2d0e7e2d179868d53743828a6b49492a118995bab086df729ba00b2c455611571be30b84536a48358d3bdb99649c15327d42c146d89b911729247f1bdf02b7a1527c7971b71caa6a493ebd049e5bc47f1bdf02b7bdaa5ed767994941322fc4535ecfc625254db99645d992d408358d33cb4faed82f8265cda924d1541c273a85979029b95ba5c860ac0d4ae8621c1a3f1c5176f57cc0a7d2c12c1776a92391769f5db75b9b352b1af49a8d8e7ac397b311f936a8357d7ee75a9a26c50238cbea6bd988fc9b541ac69beb8aabc4516a1a60bc75add6601b29a3ded5f2ebcdaa33e6d76642e732c82d6a0b2765ed42e53448ba85aeda82badae6250e23c,
0x32130a765bc7de48a56b2717cf13c09d449f89438d1984ac72d3015b8d94922f530b4430a9e25673349da81d1aa6161aca0b315467cbd9279bede471624a0a5f66243478e1c4c1559d5927648f03edb0f4a09eb2925fc8476a29975e918d58e6645e2694a9cfab62654bdfc0ca94b576eee6e1beb1df71b24ef66adb1db0e65530b05dba0b535248cbccc46530d989a692a0d634d295f5f995f946bc3fb18b30b70d23d20d6c8f0fae567ccb033d6b56b96bb8d9314dc6c44ac9530d630826b0a593528ce1e6c59a365805e1ad5aedae799492e659132cb2e705c7c92c1f7ee8d9782f45eae7b5ad51ae5aeec9527abdabb223730acc72928c6c8d98eba7ad877f4944527a3961463629a3669292924d10ff27a3868eac267b462f1b1a1e364995a2ff0d1b8c303532fccb27ba9a924d16b0c298a0c99f71324f75d5543,
0x292506b1a6acf944a5e9550d24bb4db89d2a4dd8ca9259f4be92199d9abbc1a35ab1ab5cb1ccc24e64360d62cefe4dd8c14f92fb4e59c581a345054cb958f91beb25af59fdefc0f130e6f326114ce9d6cc6a4d2bb91d6ab2774c2924d1cc191889c6c2f134c9dc6ab43b45cc2f25672f8e21e393961486b469be99b19332c8413c12e3cca6a5ea53b9c608f6d014fbc615b082382a688aff78b1cf7d4d5b182a765bc7eac8a68b58d7da37186073093961486afc304853753b5c4c2924d0a8b302f35d7dc703e9904f7ca7e3a497330a5f981d8673fc8db4622aff03b123290d6a6fd2987bc7ded84bd4b5
]

private def stream3 : List Nat :=
  (List.flatten [stream3_0, stream3_1]).map (decodeChunk 11 256)

private def exportData3 : List (Nat × Nat × Nat) := [
(872,0x1000000000000000000000802180010000,0x20),
(788,0x3000000000000000010021000100210000,0xc3),
(274,0x100000000000000000a0018410a4004114,0x2100),
(318,0x94018215000001b4,0x804),
(263,0x10000000000000000000000000000010000000000000000000002000820005f5,0x1c89),
(553,0x60002140214,0x80),
(539,0x100000000000000000001000000000000000000001000100010000,0x18),
(562,0x160000000010,0xe),
(524,0x40a0000001e00000000,0x40),
(225,0x240170010c200000,0x0),
(285,0x1000000000000000000000000000001000000000000000000000800180010000,0x30),
(295,0x60012600b01186009014,0x10000),
(12,0x10000000001000000000100000000010000000000000000000002400820005f5,0xf489),
(186,0x1000000000000000002001242124010000,0x201),
(196,0x1000000000000000000000000000001000000000000000002201240124014290,0x6810),
(157,0x120000000c204010,0x60),
(279,0x16800c204280,0x200),
(447,0x1220000024204010,0xd0),
(525,0x2c04284,0x10),
(218,0x100000000f621d01041004110,0x19e0),
(528,0x20010000064200000403,0x187),
(215,0x2000be21d7537f0f5555,0x239ca80f61),
(275,0xb0002c00be041604,0xc),
(282,0x3e002000e9005574,0x1c0a4),
(168,0x10000000001000000000000000000010000000000000000002002400820005f5,0xf089),
(258,0x100000000000000000001000000000000000002200240126000554,0x6010),
(89,0x106202621ee011662,0x4865a),
(244,0x1000000000000000000000000000001000000000000000000000200020010000,0x18),
(212,0x100000000000000000000000000000100000000000000000a2042601ae050125,0x1a0035),
(4,0x700000000000000000a2152621ff311575,0x1d0200749),
(214,0x2100000009000185,0x81),
(102,0x10000000001000000000100000000010000000000000000002002400860005f5,0x3c089),
(185,0x200022102210021,0x3),
(219,0x100000000000000000000000000000002e01240002040004,0x520),
(113,0x420000000000000000000000000000000000000000000000000000000080000000,0x0),
(187,0x4100410011,0x3),
(202,0x200000000000000000000000000000000000000000000000000000000800000e1,0x21),
(213,0x2231201100002420,0x220),
(234,0x22008b0021c4,0x412),
(235,0x20000000000000000000000000000000000000000000000003211201111012420,0x4908),
(249,0xa40000000184,0x38),
(254,0xa0000c000584,0xc0),
(257,0x220009000100,0x18),
(266,0x2003001090001a5,0x401),
(271,0xc02000008024,0x10),
(273,0x8200000082002040,0x3),
(277,0x4260000000000024,0x38),
(278,0x5220000010428024,0x280),
(379,0x405008520000,0x40),
(387,0x424000000024,0x1c),
(347,0x82042044,0x6),
(392,0x204082042020,0x60),
(480,0x610000082040104,0xa0),
(504,0x5202000010428024,0x2c0),
(506,0x424082060420,0x140),
(516,0x21206060000,0x20),
(530,0x500290040420,0xa0),
(529,0xf7003601c6001321,0xc19),
(459,0xf700341186102721,0x1009),
(226,0x20000000000000000000000000000000000000000000000002211201111012420,0x2908),
(329,0x10000000421005a1,0x109),
(393,0x20000000000000000000000000000000000000000000000003a01100109012020,0x1904),
(555,0x2201200191442420,0x800),
(558,0x32000000410825a3,0x811),
(81,0x40400000a224,0x60),
(563,0x7201601111402464,0x12004),
(338,0xc600000041080103,0x285),
(565,0x3200000011402020,0xa0),
(264,0x801000000000206,0x18),
(560,0xa000000009000185,0xc1),
(568,0x12040000000091a4,0x80),
(576,0xa100240200000000,0x28),
(577,0x8024000000a4,0x20),
(339,0x1204000091a4,0x80),
(597,0x62048c068024,0xb10),
(606,0x820000002e014100,0x164),
(661,0x8300000006020000,0x28),
(670,0x8000000000000000a211004182050000,0xa01),
(713,0x100320000005180,0x50),
(727,0x8102000000004180,0x28),
(679,0x8002000000004180,0x18),
(692,0x8400000000004100,0xc),
(731,0x1041184,0x0),
(294,0x8200000006024180,0x80),
(734,0xd00000000c400000,0x38),
(458,0x5200000042900000,0x20),
(694,0x8a90000006029004,0x2c0),
(736,0x200000000000000000000000000008b0100010e010501,0x300d),
(741,0x8210000042120000,0x40),
(754,0x210c2120000,0x0),
(419,0x221008500000,0x30),
(403,0x2100000c2120000,0x0),
(650,0x3101120000001100,0x4),
(85,0x7200000000006280,0x20),
(678,0x200000000000000000000000000003001125108110000,0x841),
(432,0x92140840a600c7c5,0x58145),
(344,0x21082124180,0x0),
(593,0x1041020100002020,0x8),
(763,0xa00124018e108551,0x10037),
(780,0x500200008020,0x1c),
(584,0x20000000000000000000000000000000000000000000000001859080188110000,0x10a1),
(174,0x200032008e173144,0x4822),
(198,0x2200000009000185,0xc1),
(236,0x92410000063003a4,0x3640),
(462,0x8e0010018e000585,0x11),
(290,0xb300100082003100,0x0),
(423,0x211020006101104,0x80),
(149,0x261012000f003120,0x500),
(16,0x200000186010165,0x239),
(252,0x410000000001104,0x18),
(369,0x1410100609000184,0x300),
(405,0x22008e100584,0x400),
(653,0x7041c600c6005601,0x1b),
(578,0x32000600ae103001,0x809),
(676,0xb28082122060,0xa8a),
(680,0x22008b100184,0x200),
(684,0x309000100,0x18),
(697,0x3200361007083120,0x2910),
(10,0x100000000000000000000000000000000000000106010005,0x75),
(94,0x1000106000104,0x30),
(8,0x34418201d7005521,0x21011),
(233,0x210009000184,0x40),
(268,0x4401041000000001401,0x87),
(269,0x240000000e000e000000,0x80),
(261,0x4420000000008024,0x30),
(280,0x20000000000000000003001020109010020,0x222),
(289,0x410808008c008400,0x0),
(276,0x100000c080606,0x80),
(55,0x20006140614,0x0),
(65,0x2040000082040000,0x18),
(183,0x5bf00400b126f176,0x20a1151),
(173,0x1441800104424590,0x0),
(301,0xa800000080048014,0x40),
(324,0x3041100182042020,0x0),
(337,0x5290100010004200,0x3),
(239,0x9000040090004110,0x20),
(104,0x1800000008010510,0x48),
(220,0xc2000600c2000000,0x10),
(153,0x6010000c600000000010104,0xe4),
(194,0x900090004400,0x3),
(41,0x2000000000000000000100000018e0105f5,0xc191),
(182,0xc1000000d200100,0x20),
(241,0x600100006004030,0x20),
(251,0x900138010c010184,0x208),
(246,0x1600040016004430,0x4),
(181,0xa200000006800185,0x301),
(262,0x100006804030,0x40),
(272,0x3003be0104c06020,0x11280),
(75,0x800200004180,0x18),
(159,0xa00009000184,0x60),
(176,0x60020012e010e000000,0x400),
(189,0x4003041820082001401,0x807),
(200,0x344122019f0165d5,0x40249),
(91,0x90044404,0x6),
(148,0x128000001e000000,0x4c),
(203,0xb700b20186000721,0x219),
(184,0x9001240100006010,0x10),
(201,0x2110000000000184,0x28),
(205,0xb041000104034195,0x6041),
(9,0x80000000000000000000000000000000000000000000000000001004100410000,0x20),
(19,0x4000000000000000000000000000000000004a8128010284,0xa10),
(132,0x8600028098009010,0x0),
(98,0x8681060000010135,0x1301),
(92,0x82010000028003b6,0xa00),
(93,0x208000008010,0xc),
(33,0x200024102410041,0x3),
(95,0x860130018e020105,0x801),
(99,0x2000000004100410241,0x87),
(37,0x55004010,0x1c),
(17,0x2011001804100f1,0xe09),
(3,0x200000000000000000002000000000200000000000000000000000000800000e5,0x1c9),
(14,0x120046b0,0x80),
(18,0x200020086024180,0x0),
(15,0x30100000602,0x18),
(31,0x41194006b2,0x400),
(36,0x100000000000000000000000000000000000130111040602,0x440),
(38,0x3c6002,0x68),
(62,0x1000120196216790,0x2180),
(74,0x2080000008100010,0x18),
(103,0x24c000000c062400,0x88),
(115,0x404000040104010,0x30),
(23,0x3240110408510500,0x1404),
(39,0x59004180,0x20),
(100,0x8400040100000100,0x1e),
(58,0x2240000009400000,0x30),
(108,0x12405301af182777,0x145006d),
(66,0x1200000031003100,0x40),
(70,0x2200000009000100,0x18),
(117,0x100000000000000000000000000000001000120096024180,0x800),
(28,0x20111402020,0x60),
(63,0x1200110091406103,0x5),
(64,0x1200080846a0,0x100),
(5,0x1800064e5,0x20b),
(7,0x1200080846a0,0x100),
(109,0xa000000064006400,0x80),
(77,0xc20000000602,0x30),
(133,0x900090050c000400,0x0),
(136,0x8400000041080000,0x18),
(22,0x194071004100,0x110),
(131,0x80000000000000000001001104100000000,0x20),
(152,0x9500104182102020,0x300),
(111,0x830000002420,0x38),
(155,0x114041200420,0x14),
(158,0x501000000000103,0x1d),
(172,0x100000000000000000000000000000000000104040200420,0x4c),
(175,0x5200000040014181,0x95),
(154,0x20000000000000940090018a010680,0x2408),
(96,0x600000042004622,0x0),
(180,0x600000042004521,0x5),
(188,0x110000805100008040,0x3),
(46,0x820006024180,0x80),
(52,0x600801111406120,0xc00),
(71,0x8400000000004100,0xc),
(80,0x104250200000,0x5),
(34,0x80000000000000000000200104100000120,0x60),
(35,0x2000000000000000000000000000000000020000000000000164092418b212420,0xc8418),
(40,0x601000008010400,0x1a),
(29,0x1640100100006100,0xc0),
(45,0x804000006000,0xc),
(1,0x200002000000000000000000000000200002000000000000000000001880064e5,0x780b),
(11,0x600524082046420,0x280),
(21,0xa044000000006000,0x2c),
(24,0xe220421000006180,0x880),
(20,0x1112420,0x38),
(0,0x2000000000000000000000000000000000000010018a0764e1,0xc885),
(2,0x200020100002120,0x30),
(13,0x144200434100,0x4),
(30,0x200040083056520,0xa0),
(32,0x80000000000000000000300144186034401,0x5009),
(43,0x6009201861665a1,0x4001),
(47,0xd002900181004520,0x200),
(48,0x5100000000004180,0x10),
(26,0x6009001820545a1,0x4041),
(50,0x850224400000000,0xd),
(25,0x2000000000000002000000000000000000000012418a0765e5,0x1a220b),
(27,0x80000000000000000001000114111040103,0x805),
(6,0x800000000000000200000000000000000000001141d38f47a3,0xc10111),
(42,0x2009271d18a2123,0x90409)
]
private def exports3 : List (Nat × (Nat × Nat)) :=
  exportData3.map fun (i, bits, signs) => (i, decodeClause 263 bits signs)

private def stream4_0 : List Nat := [
0x4cf5466c6ed96d0b576c2ad52dd2b87cfb56ad799d5c51b66b75b43c75b0bd1892c933983c64c37d5cc41bcb950be2d5af31a661ccf8571615571ed21b7778ec4966a48def5515664d6fc7cc267a80f3079237bdabd5473099ebf6adc964c9769f7b01e1a0cc966858a6eb57d9d5a4bf22be564ec9cc2353abaae7abf07197c11c60d779fdc32c9d7900164ec9cc2354975df99443c11c60918a5c95ace2e65c7a230e276336d68cb4bb5434fad854b7948d31cfea7a27e71d25e964e2556ee296305f8e32e48d504ceb275e4abf5df5f999425926c91c52d792486c0e08eafec1552665c8a59b889354bcbaee6a4baf7529fb96eebc95cf53f3224d945cdcb3c2c9c11c60bf1c65ac9d297afcaefd2cc259bcc90d81b598e164ebc917761364e611ac8bcc88c6704d773461f2cf16175be660fa29dc6b0d0d93262c538dacd3ea78710aa9dac076b294c4f9322963fe2a6a4564d6ec645a63ab3ab,
0x8b154315fe39f15ba696c7ac7715f466438284ff16344f2a19990e0a13fc57d792d68a75433307d14b5db6c2a0b5bdc56acb3f471ce18e2c54d455c52959c54f2dc46296ae24978a7a3915432b455c52d46cd76c4fd7922cfac89eea22c534ca2bdaa48c7969c3c263c58a64a71b59d3d37e38b5950c28f04389fd31ebc800f2e8136b466b598f0a85b698e88e23dc98f5e4009bf91a721654c75d92db8738489e373444e4bdd54334b10250269accdb4dbdc1ec1ae3c7873af2002ddc66b598f13e2a13c5b6bb2a8688063c1495e5ebc937f232edaecc516eebc8c5a0663970fa0f30744f7c12ff182e228892c9d2a1892426b44fa00a834bfbd1f4e69d5deca64bd3355e330467a27a75cd3ce9d699a47e9cf3abab60b38b29c4bfaa863c34724bdac695789a59fa39c71513d1346d513eac02c259292f44cf1662ceb4ca3c4eae8cd6646090b8cf32d,
0x2d82cbc7473d574cd3d49dac4ff53f193516689ea6163a8cca3ce30daa671cb3c3cbb0fab8e24b38b18c97e39ca466b3355873797a4e34c9a78ee9b79258c9a5934c94e39bba7a336d66b38b11c2a1bcbd3f1bcbb59c66c8d391aac39ac9d31cb87d18ac9a63d79000885c756b2739a98f192f86fb2f826cd8a39e27e7163fde2af18b1347add63b63d3abaf200478a72a77d134e4615ec7fd790033e16b4d57b859e3c69d9669cdf6365e2af18b1347add63b63d8e7af20b5e7c5f2f7232366bc801dc4f9446df586fc37d4d3249a8f844d7226a99d5e59ff45acfbeb6c286fb4009deecaecb5dc4f8dbcdbeabc632ebc868e692308a7a112347a8a58c99bf9a72f78c9af212cc549c4ae8b1b58b1f3e16b7ba7563269e9cc2c72f7a78b1e8cdc70aa9e59c8b88b8ab88d569aa1ce9b1dd78b1ed6ed70a8a2a6a7157f4e28af1e1b5a2a629cddd50e296bb53e8a5a8af,
0x68ebacea4ea6874498b12b1683e672c4d792ba45a5454aaf7450d432cd397ba6dd79241c9a536d87d5c5bf308a1389911e6fc722f1932231cef10b3be0f2d52679ee2dfa00aef2b574bc5c73b8d512f645ea97d3ac169f7a7785985695d46eb8d0eaf1a9f4bfaff408f3af2480d81c508afc8cf7450d0052997ca75c3d771dd23ebc670aee354c125fc50d790028ec92e39e33eba4e24c31371695bb045bef702c2be5bf4f8314330a3b8e79a7ae95fd38aa4c7852ff044a6109b6fc75de56e3936ebc902f4769b7c085950cddc3e405f5391658b7e757b9c726dd792285f8e616325e29f59118e71677c1e5ed1527ba2869dc6bc6a7eb76bfd8f58ee3268009a697d3ae69ea4ed64bdaf1a9faa57fb0c81829f78a1a63970fa316096a3a0f30777144f7d9319319af200263ce6c99e5e8ee41c92c9a639e33eba63255c71259a6189b8b4adc1f458e08b7c168a1797a004ef4eb167,
0x1e4004a54bd991d4d79001f8e05ca66824cd2629d319a41b2c83a5e9b2d7914c5be89e53bc876d993713a4dddba493534d29d5cde3b49c3e8b779c8b768ecb31b2d51c2be78a63344d297f382dfa3ab8177976076a13199316fa985889e31afc66ca71464ab9e2331a599f53596f16ef6ed6e976d2f7155aad18daf2004e42cb2338096e8afbbbbdc2d25efc876d99461a59b54a6babb969c2c9bc1b2d278934ce0bdebc800752712feab962478790edb328c38cd6a924de59e1acd3e1e17ba98e9d4b28caf52db2dd36536b600ed3859118f7f8e9d1c51bc634636802a4ed6523af1a9faa575a98a928e275550c881f2faa98d4d4d2fdad192b1349b6c3eae3a9e4275d2fadc26e2d323f6075e31427535e4a5d8c34b36e96ed3307cdde9873826b2694e3995dc77269aecc247531434b3711b0a92cbbbb8bba9fd5cab123b283a7535e44d33794ed059bc65ddbcc70925893b16035a3a9f,
0x58a67df4cda5f31d5e744492d4f94ad3f18c6bef8b2854c74d0c59ea7d9f59fd2c78e8073ea397400bc66822cecfaeeecfe9618daa1b9ff27a802c0827be5967fdf468a5db58b5c3e884bfdc4e4e670e2a4a254af2004ebb1b900c6e32befa13c541714c998a7690396753d6530b113cb7e64e8694ebb2d53384e3d3aee37b26b6b378e58c3cc86a7d8bcf1d8cd8d45d43c29126ba62da01a09a9f8b129160756304af78e5b6d941cba171126dbcf935d07d04c58948cf5ce8b54b558babc800a46a17dc291af2004e69d4f5a2cc58a644f99466918a64ce138e88a47b7700b949ae9f2c5c447573424f579000a9230b2a859528d945c44f327564d741f4131625427ad87ee54af2001d4ce6a2794af5a2cdd4458a66c170167962b99354c66918cebaecce18ddc34a9b426b18d6b33657822e58a45f44c8d663787631939126ba6973a9eb4598b14d328bf8bd3aba,
0x2bf89325607073c7d7238d4ffc4d4267ff43f693a8e2ec6a644f7df5652c998af39fcfe27fe3f7400663a37631c2b14652768028ed78e6103e7475e400aa238bef8b1d454cec689ec32f3a61c0fd2f9208e3d1e6a9157301dac5de53a3a24c1fb9bb848e8d6fd8e1fbaf200201b53cc0b4c92e7b5dbe51e93d79d1bce4d9e549ee471aa1740a3120bb98fda37d2b27ac78e6ad425a6d4b0f1f2969d791dbd7767eee25e746f4b552929d2b10854a12f425c7bebf1efd2d3cc93a7ca814c34d68df503f4bf4ea80740670fa01a0971377192b715a31307717b997ed4fc725c6555dc6c91ebc9f8b989048f7357900319f4af8a64cc53b482a1b2d00d04d108524adf7d78dcd5587c66cb400edb261cb36592b3f75e3a4d81f73556350b539f1b529b2d3ef8b0c7697ea7e7e4fde8b7c58ea2a62957df6a14cd61f31d5e786144172edc6cb400bc6682e6acfaeeecfe962dfa,
0x31dd6eb1ea8ed574a5abb8d788c2a7c5850f5ff192c762cab731ed83b1f943d002f1d4e8b2a5ad003e24c9933f2bf74b28de69b476bc667b42f30167165644dc6d68df4002c44f7df471ce28c8b2a37d1ffbb89025aa8e8fda37d74a64bc528334eae1fbaf200298a9fd2fcc092e93f8e5e7943a6bc1a9867b51bd1bea9d5e2c19cd69ad4fe85889efbeea2c3350c30a98d12cbf1a6bd74a64bc528334eae51daf20026ba85bdb95859c57db2ce4cb75b46466cf3cb4d7ae3a08c596726ff6c14b8f15b15b0d42ebc84b22ceb29913df7d30d79d1c4cc55d5235561b1fc52654277b0926bd003d899aa8f84b51fb4d74c9a855e333d9839acddd2a5f649e23c18d92d6858a67dfa5f4ed379788f069b535eaba5e23c15b9326a4ac7ec7ee801f8df096b50abc667a2ce2cb3774aa74f2e96cf26492d6858a644f7df3310d92d696de23c15b92d68011c546547459ffec492d6a8e,
0x413ff1313d4522ea2874031839f54ed2957c44d547b16373df4c9a9d8c9160c1d790014a5ce56e1371695e361f7b94d4aa7bf529a0b49caf3b9a94ad14972b9cb1bedcf1266d78a9ab74f2d8f59663bba19338f12ade4c295a73561f5726194a992e8686e17ae709295a5fb1c91835313dfe39cd69d697e93e60307400a527bebc67bf50f60c5f2a5354eb4b34bf303dfa4f777a6b5f8f7e801f1135518dd4a460d78dcd706a6b183a16299f7d13e97c905335efe9b512460c674ec460eab7738c7a89ec7669aa535e40092b5573f74036a798373969a73d3aaf18e2e2a51f4799b94a754a5b8e12548af501f4e403aaa24eaabd79000965f8ca1e4cd82cf2c56a7e4f6517eda14ac2ce2be5bb231e5e71a2d13da24e4ca1e942d79df7f2948df5dfc71594febc801230b28b496ebdc2be8df4e9ef6313199f0c6e8dea3a50f53e2caff8c963b16563d40d63f287a005e334d165,
0x106376cb4bba999bf2553671fb2f94e393998530be0affb68bba8f2b678fba0f8fdd790024cb84966ce7cb9c6e76e5f37a2b1e8cdc6563d0a17c454da5c726582cb08cb7a82eef143d79000a1c9e7e38f522a98f7cac2ce2bebc65ba603234f0f2c9ea00e3942c5967d53ccf7ebc8005616715f40b2dd918d968c04c64d978e3c59c8c06bc80056167aab2dda71918d968c664e6854d0e89fa460343f73ff45250f5e400a45ea4794d4b74b34bf3024ba4f54d3e3939a9f2574c15779bd098a56358f460f820cfc7ee882c27fe57cffe5968a6c2bc8018cfa57c532661fb2a14ac98a1ddc4ffe9163ca64c12a500316b87980b89c9cbefb8ad1892892bc78a569db4a1cb7d4d48b3ff45250f4012567eebc6aca4d73581f6a13e36a76a5287a202a4f7d09cff952801f8c60e8264ceda396ee27ff48b1e532608fdd10584b28c1d0b971e902e6ca48eedb261fb183,
0x1547a1331a4af1a5e831cd6934d2293335fb8c119e65a7e5e99019df77d5fd5431e11bba387bc715137dea5755771bb1bba44d5cf1e51c97449ea8fbde30152a3dcd78e529165f7abc8009aa9e69df9f1528009a4905f0e39f0534e712feaa78f0b9aa798aadc42d7a92a19f83e8e31ef1c541bf7a803de8faa04ce66abc6fc30467b9aaa7a948b2c7d5e400817b93e2a8f6266299af8a92676d24153260d1cdcaa8258e683e4acbecc1ddc7f1c3152802e52676d2412a299f8c9e8334bde1b193ea7be9e62cf72a005eb4c1ae9c647393d51e4eb4ed9f52a5018a56e5400f45c8172a123c99db6c1f113550ccc6f48b1e53258a60cc28dee4fc6a3b6151eb9276d2fdcabc8004f1ffd83b8b65d22c794cbd69834b33ea3f6fc67be5616715f3932dd6d1919b3cf2ec28d9da9e6149e3f6a525a7c70fdd4f6bb79438fdab84628f9414170d9de4151fbaa59,
0x82d23521d22c6f46f69d3ea85f25db5f34cd51f2f3ff1b9272f9a682ec0834d25340574b7fbd489e2c533ef920c84a4fd73d22c5bd8543de7b1ad9f08e2661651677914f536bda2baa8e966a4d7eec2bc8005bb236d1034fede7eaad5c9ea66aae946f3c137be03e2a3e5df5e7fe520a02cef6e563431040d67d83167f3c74b7bd5e42b529d0c18faa2cb42b5a8579002c3eead93251c6e45bb236d0f2ec28595e44f2f6972a53f4d74c35fb7bf1f7583b0a9ffa07a13a1ba2904a17584eb9031bb65b429f23d7204b2541a5e28db35a1e8269363e7df44fa21307aa42fd7c5222ea005e3c6183be1bec9b2a3e3eaf2004e6ba892bfbd321c58f9f154331a4af1a52b1dd26d418f6b754a4596a15e4002598f9b05c059e58ac7be75d3cd355a174e67b3e74daed918f2f8e68bacb6898faa935cd78e5291651efaf200632be4a51c5af2004c3fbcf8,
0xa891e51c982f20b2157d12b54affe5193dea1c7df687922aae99fa8cb912b029e55be11a9dcb651276e77911c82e800f8d53689ff49c97a92bd1cae4f7ac7a3740e1c6f6aba6964f8c57e803de1bd15f8fa90dcfe2f19a08b3b3e9e2b3fa5bdea007b174f5e316516720b98550d3fca8bff8afb0fd74b10c7e8afd12cbd8c9c8afafdb15d02c7eb0fb108afd57399ebffc9cb0fef87ed886ba69de3a482e91c712a27fc5ea3f74006674f4b57b15e3ae9a5916516715fc481d27237b5e4009831bb42d5d925d50d3fb60c9c8afac4c9361b64b638afd47a8431bb42d5da7ca7aaa4aeaa515faf20029fe5059dedc57cac20d0a5ba727233449e5b4599abc80116f0330773024ba7333540af3fbd27237abc69ced8a511fb2899191bd4367e629ef5005289c2a79a93c2d0723f75e40016570d2593e5527a59ffa88ae7b8bd494d2a49576998088398586f5b09626830c1bda49f7f3a0,
0xa84ad4fe5c1378afd1519469fc56af2002efa6d98362af47a3e7c151df5484d20d8a36bd57b5cc793e28009f644cacd709831f547cf87d9af1e44fb226a3e566b88d97d1b5abd4f3315a1b1fc5427957900261dd96367de4bd4a506351e27c53eaba7c89d54fbd5e400a4d5e3a8f4d574f9137d9ee3ccc0e963dad1f5790024ceda4d296ebbf032ee2fc69771eb044f16299f7d27cfe0d9f05428e25eeae1672b55596e9dec8d5b1c51f58500583d8d3cba7c9cb2178c59459d3d53c55d34a99361466a447d615e4007a499db4108177df8ec3de8f522a5dd73c19d4fcc28d492e9cc57dfcd3cc5946f4f2e3b7cdc8b15aefa8f23e5a27fc5eb4742d400f14495aaedb61d94634d54f403ca889e2891e9120f114a459fced01eadf3622c512795001e553ebff272804ae69bbe7653b96ca7b95aa5cedc80e82e6af98ec88c76a8662ffbea,
0x134d80b28b3d32734b2c92e96633ed6acdf8608cee99401222bc75d28df61166e15ad85571c83dad216c83f3385e05850b28b3d33e0677826427ad32bc80071467b2092ccee607f35cd30cbd3c502c22dda8d32bb3b4363a596031d1262ae9d08cbd32850f1262964d7cd6f69615e4ae9ae31676038b76a0e8b4caecaaeaafed0ce1737b9a656f9a5dc3dc4e83c0d412cf6e2b4636164a63d057cacc9f571bea0092b7e3a9f833a2b3e19ef1c2b08147c91e20ca26a0bc6a32fbef0a21b0a00df4eb90585908a735d46bd38bef489959c7cbc697a753107148f39adb2f6b9a646636b478a4ba92aa19bbd6d5835ea797bea001bd1063768570d15f987abb2b380c7ac3de30467c4e91a934aa1dad884a92772a1c1333ccb12f1843cad6bfbd5e40089ff7b628ff8f1c1277a78b9afbd5e40078bde6a252fbd49e259382a22728ecd3e06f6bc95b20c,
0x150dbde658978d2aed82cf5863b3c7181e76bd4d2e98f1ea27d913af159ae220ec1a5e83ec2802c2734491e535ec97b6151e8ade5a3d40173227a5ed7a800595ce548c494004fb6b453aa19bbd0cf0d669f0f148e3d400bbe9b6a3fd68d94bdb5ae6b0af22b9ba4acec24c96ebbf7b4cb9120efc649a89f212248b78f197b76f2cddef0de319b3948c6ab0e6aeaf22e228476bb261ec26dd323376c66b77b78c7a99e5a5dc3daac0ccf6c2ec73413403462fc7148835df321307365853b8ab9a5e83d5d5e49325daefbf1aba98f3265ea6bd998df0e7149a6d65fd38ac2ba696478459d3c50304677888f45bbe4b51a158b5a25367b330af539134ba3b44beaaea6698e766b5399bcf64fbcad614599472d9c7a8fe0d8a86995e40067161f6b557374d3113c58a690932f8b76ed3f9bbccedbc653d88470e3f696561cd65b616591a29cb755d5e400907,
0x558c22a09947cc790529a425bfd8accbdd1490e2de1168c6a2e4ae52e56ae96595d7b796363138762fdf53d7aa28b5aba801d4490495e62d5c4507abbf2baf6fbe182e1534c76096602ca4c34327e22a3517c1cbb7dbf3279e1eba775c1fb264a77e0977d40116efab076eb6bc73054d16596d4f7161df50044d2bf02e6872cafdec5fd24eda1d633465c549e9ced1aefb49a72ac6a786d1ed22aea004bb4c1aa4afe30d0d314c84558734bb91b16818bfcf9545ef472171d7a50038f92cb60b80b3cb158bb9c30393aeb8f4274f7cff82503bb6b4bd10b878199ee83e4e495e705ff106b827b7a50bb7cc2acbed52b93aec6e407c575908ac298f331e9cd7c459982074d21815a8babc8006caf4e2be1be09836289f8ff7897ad80eb05a83e24c3235697e0c88cb9279dc9f8c149b6ecb1b27e7c0db8b94d9479579d9536e366d6af5004e2dad14ea8788ac1277,
0x1bea2137e50d6c7ebab1351cbb7e64f6535ab655a1abc90a7ef511dc59f167db2802ac6114fb51837600b9fdeaf200495c5bc1dcc084492c986a04854fd433f5c22bada71e04e2dc09977551e76f6e1692d9a1a80214e1ed1dd20cb9ffe8695478459e1a1aa575ede3d54f31660af53bc12bb08b2cefd10e275975b79b6e18297ed921c962fa03af5790022de0ee604964c35032dafe67e300b0c12a7b8b2982801536115d6c9c67c5b89e73b660af2191910566a330883182e2292aa4e24e760d8a0d3d3e385a63d4009626830cb0a1629a0ac90d5041400bd7be7d3257207b71c95d5fbb01c998b649535fbd8bcc9d2845a03a8196d9d931b9dbdf5197921ad2f8d87c1321a8d06c41d857920973e16116ba772bb165a20e147c41cc7f646a316ef8333e3957c6c3c98e57900177d7e55173e16116ba772db2bb2cfa276081e0e62ccbdb0b43d320a,
0x273aa3bfa8cbd231edd04d0445ac57eb69131d0d460f72edf993d94fb216b5fb1c93199550876956c5fbdf7a22c503b4af200495e7c2c22d67a659e5bbd8b654c7ad0a3cc14392633408c84282a84fc931cdf6766dfbbea0022df44d02f2bf2cb6c3012bed29de4ae79e72e724d17e1a1bf7b17993a4c6744a455e4b8b3e2cf9ca80368e3f54ee92bf743a686392633f7ce42ab71230bbce5e77dc9d805c95d880fb4af20027ba79e0cc02b432ab7f0efd7c8368978d39500320c8682a8a72e67f8c9bf5c27fd0d444f3da518058a6aa74d1924e5d0eed24f501687cc14012574efb73d79739e9d12fe5d5da5790017acc09824af8c4c526d323ebb20d0ccfd9e662fd143524e7c2c32565b659e02ec5b28e5e9e461f1d0d4a616116aa23d4922d6ed2f5f4f1829d8ce5e9e8f50041eef88095cc0a8aed74ef05e40743121ba2c7a8d0a69a26ea8c,
0x205ea0e0ecd46604964c350346281aa79453f2f3bdb8f2bb5aefaa2b720be9dd78c80c85484e77fb07030f73c24542be9eea8aa8e2d23cb5be9dd1d195596583d5f976b6e2ef8ef9a0cc8efa8037cbf72576c4f39df1e13d3df5603b1d916ce0c3c35e45c451121d9af20027226780c1d6e0f4ab4d46f8dccbb6916ed083b98125930ba9aeed18fc3b29ee9e7830b2aa3ed2857e76c7668037eda327a79f653bfb4af20b14c45645a4124a344d02f2be3a32cb2cb647a5946f32c4fb81b702c77ec42c4b2ca0093d5fb367779227fd2c53d2ef62f1c501cb2bc97f4aad7c890e8d2f58cb8b14cea2486943245434fc98c5b8e8fdd13533c1eca79ac392af232f5c94798ade92bafc72cb2bec626a2c5ee4a70ee52e563a35e400cf85845aed859e5bb3bbd89652bd399a27255e4004c1306d22de05ea0da0d883b2714a19845892c98457cd468c7e405e79db96d,
0x499db48b86a7792bdf25e932fdd135f0e86a32c68fda3f3b49b4af6533b3bf18a2d270a9e67dabaefc9b3dbd3e915000cbb20b46997b479fa3be58d26d2bd94ef8b58b49c2a79aa4cd9ede9f659531fe6271197af2003422de0ec9c660dc24ba34b222d7ad5245a66d59b2ca84fcf858667d51e595f73f3ed2596c9b25fa04c0edc77e7a6ceef6f3960b338b3afdd5e46848584c4de42da5005b13ce77e587a69a3d89654ef9f901905a3554dedc78700d22732d1f2cafba6c97e4fe81e6685b2604f063a76e97d3d36219cb61ffbabc800bd66084fcf8586d859e5bb02f217d832f3f202a9fdd5e4162999e48ac8b5265a668d248b7df4d88de59f772530318b306f6f0a724ac3fbea0089a7cccbeb6be157cb2b7df72f5a50db22e77d57f2e08b60aed92bf3032ca67f1a264fbaa26205eb32f971fbb7d5e4002711338b0fac0cbcb3683b3be8b7,
0x417fc9dd8630394fb04b38c98b39b4f98beb1886170ca9652ff723b5aa0af68f8b28905d184be298a4c5a7c7deb9280f30d92184c5c9789d29747bc950f2bf4984c5c9789d2ce4aa26e4a90bd08bbe1803ec99db54c2c90983d31b351e1975e2defecbb6ee06fcf36c9fbea6978a3c381f6ce6076a16e3df9a8eacfc7256a3e822ca23e2db1ac8628525b03ed32aaac8f8d3f4bf398483ed790037cd2f146e47870f2bf49849321bcc0e8f4a94c362541f4c936f36b0d44cec906f118dd9775f7629d3f54b64af7d5a26604c4cafb8d17ac796b922075b4e0c1e0d2f14787156b70c24c5247e92434172552676d530b0820acd15045a41401be6978a3723c3a5882273f4984c5cc37cee938952f9b92a5ebfb9fa4c268f6776594c0ed42dc6d47567e392b3e1411a7beea00eb0b14ceda63665f5b5f0aacabede27154efa801a379cd82e02cf2c56307c,
0x371d59f8e4ae01cf8504470ca25ba3e3773b59c4c428518a484863cb43cafd26124525e274b25944ca3d71a6c453510324f01e60b0c22730d2292f138a3c89e801ef550da655edabe609981db8c794d2ad102bd651f257435228a912c498aad3c7c645357f113938ca5945b03b71a08bfd826ac3b3924ac8a48b6234c2f5844f464a6922d22b3e340558220e47334349eb288f8916d2214054163622da5274055fa98c8aeab7f86225581c8e64e29bb229aa42f04cc0edc682609ab725257c31128e511a617ac227a7bdfc12ac51c98c499c0b288e43e2d3edb1acab673e5b0c2a198e5512f18b0aa7b244b4376b14cd594f41b8e552431446f254612f8b2431446c328007dd68508b9e48c14aacbd7f43220603c3e27b2ff6076e31d9c8c135693192b69f40618c74c94d2392c2f38dc73280e802cb142872d60dca66aca7a0dc72a89340140765872a00,
0x65cd1f2c64b69376b1c969595d5fb3c3a8ba77663cd916d41598d9a8be9fa08d6bc800117624b28113ca2aa2afdbdbc118e4e713d658b1974419a8916d104118b4bb5cb32e39935172b725729227a64bdf993d94d6ad95659464a31a8a9c3033b285274a7b8b0905006f8a0edb261629882c823b603e585eaa7274afc915048247a64a69a773977638f2fd9dd4ca370e498c5da4579822410ad0f8dbea80f641049c7f8692b962c5238d2972ca83d31b2272f13aa9c824ed50bd66435133b72540394b95ab9eddf3c82a21f86b64b187d62912fe9dc827124a7826a2f6e807cf227a8b781790920ba22720b9618de5d10fbf5b193e217b29b5965476c07cda913db0f4cde672c89ea2e61b575e72c89ea20dc95c9dca658e571026eb36b3967a70e3172417463705710f6c88554996579001a5e28dc8f0eb3b7e28113cb01f4bc4e1e5309765fc60a417fc9dd607,
0x38c97e4c843b60c3d0012be0ba446a63a47b5162d3b70b5b2c44e397f5e35344b5cf657ac7cc7a5fcde162e519561461c6146d64bd1ce16187aeca90e2e4f24266076d982c8f583c55584553c9048f684dd6e23d1555ff1734615a11851fd42b241a1a717342f42d45f19d173a4ed8115a15a31fd1ab42f23daf37656c1697893b5e3428f0ab0aaee36a46b507a7b11e9789d2764832ccb8d448d5c9422ece52e56e5ae5fb12a29ccd3b9138b582c643da88d48d69ede57608e5956bd12df3dd6721fc8b441d20d4488c8a282a33fb153b58e4bdbcaec11afdbacd45920d0046aa5bf0d1f697a3b116e5c6a2e4b1672972b23d7b77cf23da76b5f939916b1695ad84b1f33253b82c47b52c64bdf9dacd664f7b78235797cf2d88ee1bc8b68008b63ec96d2f52df861daf874351cba59bf3b59acc9f046af25b11da1ef990a4f617b7a943f3dabb257b80516bdb86dd19c8ee9a34bc4e93b22d23531b,
0x123e0a365f8e0491e900491e365f861ce05de705486a9b27e80e2aa49b4710c3be0b0160b5549d1048f4fde3b741612b62ec69e9f834ebf672e392636c480b293c72fd37688e233f2b008c9fbd8a867e9dce04e67a46494538930e6ed6069e85af6e1692d919facba56658c97bf0e4b27afdd3b8c3a62d539c42d2703d93f290efe9554c357f6d87ad0b510469c67d1d5f95e400a332092e9a66030f4011f71abc325e8ed25648e2e630fb152392bebb94b959cc8b4edc2d6bfaf1a5ae3d27763e62e758c9b1a38c97f2964c8efa4b64b59bcce5923d000c3d23eb920cddf1c3760272e722e7d8a8e5ef23991e91695fd241ae1a52dc6587d73885a66fce6461e8032e96325efcc9e30f4ef2bee34d961f0495ce24c5c17485a44dd2cfb20a521c5ccaab0c792c0edb30591ab078aab08aff8b98f5a308c2a15a1bd8c2e749da6b2d1ad0bbc35685a46b548e8ef8230f3634,
0xcfd1a6c9ea2e754904af76822d1507a3a09d40de04a7444affaa0b04b482e7400bf2bbea8aed705e40642242ab42f0f9d2485c99c6aa5e8b9aa3b7094d0536da13f997aa494084e1ed7f560e14f813763fe486b4a002577d72535fd9bb5b9ce4e6514d11c90fb18219bf7960494e893ca1560f443564a74fceec3990ad0bc62493e915d14d11c66c90e9de1ab2190b46ae8005af6e3f17f5da279a085ce8029dd7e45cc9c4bf2a633e702a8e6423f243209457832131372475a370c0986b10a701339241c34ad28012c578c86fb13923fa3b968e6091e8f64c54b37811fd4c7badb70f6a0090b9334bd8d55f91733815473243791fa59ca2c2593890989b9a262bc1fad2fd6214e02672997173a16b19fdb8fc505b4173af2001ed01f134408b9938bd27729634efc92b5fb1c9247397d889350157e87aee7799fb54b2ddf3528bf2949ce2587d724dacb992c9376240554d,
0x2a08f8b28ecd4dbea56e4a00e95d895da65a187d61be588cc5d89e2062695f80f9151a792ba6922b440dc8320096ac6cfca00d99c84c3ccaf2003b6ba5bf2a0e2de05e0ee61502496b4823acfb21789d26a4bf2a6183ccfe10274a7bafdd28bbc91fd929f5e8c50322c1a8a88a03f8673fca24d388a0183548233e5e2bf6393cc31a0bc3048148453df894a28f28fa7ba43fcca7d7a31404635140540060ff237c306b3849a50e6500499f0d2164b696e97a2e7cc86f8b3009a9d1ac84128b364f5b250fed25910536da460d3dd9280095f04b4aaa76488b16159b1b51b157db2527368f01ab6e1b22eead38b0d92b984a651e51649af0e6500523eb92bc12bc6c25afeabc8f48ce9dde0953ce887a5b223b9bf00f6494e801b0829b32093298d938ed09ff983b5da90cbca0f6f3176b425bc6ad4c53abeace8daf32a3145ae3ec5cd75d01b916253353,
0x32e22d7e34f951cde45ae795e4008eb6eb6176d36978a3c39b55f8c88caff2e612f92497f92da0a6d4288f8913056861f6f99fd21271125e7b7afe89b41122ac00dc8c385bfabc80101f13116f9f8829b13fc5db8cd3260a1f5d8926857f771449f4049f59f7c3c454a4a88bfa80095c97fa4fca58a471a57f7d46521f38c5ff36587ef7d73098c38d360960722af200116fac8d2f1478759cdaadb3bf36eb924adf8df9f973097c924bfc9d36a112e982930ba224678d0c3e822df33fa9c5e7460dd80385b25006cd01f135fc2e7c33f1d1484ae4a2fb33630b52540443f2a57dc62ff9b3f1f94005e2712fbf05cebc8004c24977f70c4830b94540a444516a92979974c04a73cd99e60173dfd4013975226ea5e780445138bd2be5fe3b184d1ecaadfcc0eb4609e212251586bfa97ece5c72762e25002029f1e61589ceb4a76b,
0xf200105a0a6cc82bbebf320e9321325ecc13948e7424b5498ef351a34538b5c3daeea73aa3c68f03b06f1eda27f7a7890c75c7fd0e560c68c726bc801bf4b1449f770fb4b761e651807655f32a3a108b58ebbaaaee9f7a1dcc3a43434ce833909e54f1b1046f6efc6393e88b18d9f2be7926cc242f62253ff9b15e400351cb88b62de42e0ee604974620a4257c13c1af3aff8ea8f5a1e8e4d79001dac7262ddb0d087783b82f98101900925ec442afea43f1626739920587b4834815492216c543d44c01f2933d00279a738b0ec5400c2696e6366a240642240a8ef0f67da9e74421fa8d14b75f9c13c1a5fce5f0102d0e4fa22ce4adae636e4edbb301736df82f399201203db85a45ad20520de22211c9a0051495a7d20e9cec26c2a2e700ec331322e75e4003515f9cb88b60f7b89f28997cb745cd98e3bd99de0cfb7003934a6e6f31722d6a8e2e74829b13fa5ffa3ccd08ef351,
0xa24fa02558392bba1f38d367d725721f8dd4e978d5fd98b6191e954f899c01ecfa3cd292c28ea90fd792197065b8e54aef04c0e43e4a6b42b3a2ee34236283643f43ae732d8a2ca2dc4cc20b0ca1a9d68d8929d053ccc1a98ac03116aa6c162aa6af1cac3313243f5307e1ab9a4da62c8dc726bc80096ed83a5f0d472e1c98237b77e32058b76841dcc092e8c43fb1105212be089bdb8ffa4a6d8a26f9577a2f5824da7496416bab1845a7b6018c11fd1d75a51ebf190f49be9ed4609c781a9d204cbba8285858537c9b704aeeaf63623e6b4a4df43fa356b4e4db4829b04d1829ca478ef4f5a482521fffa9edb90976b3c6afeabcabec53e7cff0d9a3590fd53d934d790afcaf7819f3f0b01c7b90fd6fd2c64f35870d5e50f48efcc852db0bdbf3a1f902d790017e5dae7916ed087783b82f98100925d18854727627f55473d88fe12e907cd6e878fb614c90c75c93d0ad60c861c9a,
0x485b420ee61b1125bfa93b90433d1899ce65504fc65ea6f14ec4e0c52a1e13726f2719994c532fa31f8e649de951d04cfc65ea6f14ec1fc938d3722c8264df4308373232c9ddcb909cd466362c8464a75e4005127ddc2dd5615dadc2ff2170ee43f430dfed82836d873bad8a84e3af31a8ba2fe431db8bfd360b3cb15c7da5f93fceba07a3ccd068d35168fcbb04d26d87b77e3969183695ecb21203c7362bc800ed72c5127ddc2dd379560af95eb628008a41e3563edd2d2f7861d9b102f10301f54df10f929937bebec44af632fe9c4f1bc70f4f6300346e4f97392cb070e524658b984b5c34ed16b22a59939984b16b4ed1a3a87b061375b9c7ce65c9f0597392a5fcb3b27f870e2e65261d61b61956532d0f90dec6e7868d1b6c6a1eb57f58119d7f86dd1a5fea349b13fb8c97fe8f307cbba69f14f0864df5307e748d26d4d317646eb71e5c77f1d5224a7401dc
]

private def stream4_1 : List Nat := [
0x43cbb5afca9b9f696e8efa01fa1e5660201e785e2597e6f1951d65d969e50036205e57f192ca4ee7113ff1c50a8097e687c1363212bb62aa44b14bc506b06601637932762e850b5e400ee288bc4b75589ffe827d4bf2cb8efa9127fa00e09b3e092b99f9909f6bc80026e2d2b713bb69b8fb74f04d888b6e6ee6c495c9f662cfc68664e958c4ef44fb396f43757277c17258d3ec89f6b869839e727da4bf27f8eff4799a696b3bfec99de6eefe671675277af20027ca22dd8795881e6ea5766af163829873c2eed32c68d0ce1b4d43aed3210a348c88c7a12b4d43862eeb1a2ef43be6b20ea0c8f690fd2caac7b4dcf50e19acb1f14af20025bb63826d142577b77e398582595d21f8b768485c1dcc092c8219e8c642677fde7a62cfc686aa73bad8a2532f949f81372486b9689bcf73d43866b2b1929d4b1cc4a7bc3390fd79001dad7e477fc621f2538b7,
0x59dbf1ed1376da886102c93f04129f1baaf8b288e18f89ed4412c0ed4269ce6096a3df112a20728633e35eba7882680098fcf4025fac56d6ee3152b5acdbccbd644a9fb0c74f104d531c4bc62f38de613c81ea34e23595d964816b50c430bd45407fd19e4bfd9efb6ad9b50c46c27cbe2a6a386ca23e27b50028fa08b288f88e19acac2b6eb8ad81e42da91979ee0f61e95a53b1639b149ea710f5b7169571c6dcf6a5ff5e71eb9e51dd376d0ce3db37cb39af9b62bc8004431ce70167962b3e483ba5c7df0c97ad83a44d7c3514b7cba7840b16ed083b09a609c24b32fa3201f8f6204e99b0b0d66aa491500480adc26f1f665e40e80f6f2db2bb38a2ca2c3c09e7116c0670a7b4bca599bc7b579001525dad7e551c5860bc77c8fcb757748048561ec86e1eec2429219049038ff8eba49903d6fd2c64f76b25395d3f1e1902cee8b4f6440b5e400ee27ca27e318,
0x28ca43e59886e5963b46086ea6d486c2924fc3d79c0d318dd156eef01e9667967f67d21ba8c3afa03cc3d9e46028cfa4c72fecfe3b258e64f1d1814aa3a30e49f87af2073811b97e5a11c9446de437480aa4ac0e09b12acb3f8c3950ebab0af8c68a928f5ae5ae48dbafd438b8caf8584d65226aeaca3a97e209725e5a2e6b672978c83dbbf1b59b959b9d1c6325f318b17b15be7c11c66c93f116b90a9b55475df5f976b92641acdcacdd721401903751e27ca465e716a91525f1973572508c6df2152832f5c104d195c5cd6dcb42ebc104bdbbf19e9b59c668b4afd243235a46da786c56c5ec62bf54dab20b74aa0995afcaefb76e41bbcf4dbc457cde4826b20a236fc850056d7c2afadaad284bc80c7393a532c7190a009bf87960bcd496a46d2a00c84668f0bcf70a4be32e6ae48dbbbd691d8e428ee9bff896320e3642a3adbaf0e6176978a37237e3,
0x230cbccce8b9a915255ff9e0eaae0ae1bbc36e7626750f158a6161ab90dd632be530b09aca44d5d583950011fda46d6a9f44c629199d4ed6fd72c23f277411c856422627f21b9b57257290a45cf2c673c395b599ba852bc8014713b99c6eaf5e3c2f3523a91f42929f1f04d870bba9a61f33c80a5ce9db1b4dcbc6ae699d5e423fb4898d49649f8e09b30092a9178eb9cd37273a736b966719d439395bd7c61d7df43213230a052bc84ef47461c93f0f5e7034c647ea4bc13622f25509a6e568572c721f395f1ca80075ce65f155b1e7a148c26a21b8b9e58267821ba8811895f96527fa9b509bb26b33d33794604d4004ef4704d791babd78f0bcea454947ad73572475dde1b73b109abc847f69131a92c93f1c069ec0270245e1f0eb8e4731ce84d4a236f277a00b4a334e278d52585b1e520c4d9734bce0266e59e4ed263a00c0232a44bccde53e23f,
0x6a3130c79e98ba8522e4dd5ebc5bf815f4dcbb20b67c14a761baf65c0185191a3d38b93290f9ddccfd8d58cd8bd8af7d0df0e231f40152237601185c60b30fb10d2ac92b12bb0efdd95e40a3d7de5d91bac5cf02be18516f1759b816cf94366cb03d64aab72b5e6b0c89d78bad004255f157989f9abea00dc76272cf24bbd87dd9714928c2d050f4e2e45be6e21b806ae6f34f052816361a7886a1c31d75af82f18521521720144785b80b723f9bde7c2eb53c5e75ff5611d516fa00a911b91980058b8e6e584bf0a579003b8a24f858a62dd7e335756722997da5dc8d9863adbaf0e4face5355f1df994470c7c66547b4caf6e43468b24c4161468f9c65ca8691df9e0fc72c1c397516f3a53ad8c718f1754458989fef6a9b5c856d13461bb5997cb1d6de04debba47e3836b35dbb9e159033993e583872ea2df18e75a74a75e31e4323ae4280086c72277,
0xf22a3ac4665066887250f5a8d2a4186ce2950612f8a3efc9498f6dd68357e94a13454545cd2081551400c2acbed52dd3326656ab669eb431f1520d3261f00f422f3305544288e1f4c3e2a6aca3d6a55b5f1561dc0bd8b7ab3a7151548205eb579003985fe067017bd25f249414d89d4225d30588f8918bbd13430fd2184b7c8ca7f48487270a6530d79efe26f9218d7bdaac8d1ac2ad52dd2b8457b70d32eb72058416a69c3db8c2a012dda3f2e54348b49cb1a5494c70cd68b939dec9b61698d71654159a8997c5cd6c7a62d22d7c747ec41a0187cced8850151313f8c2d325efc2eb46a2e52e4a14a009b568d0a347ce32e6916939634abb58e1f651345c98eaf8b33cdc0185a152a562b9c5791b4c28daedbadbe6eaf5fc06f16ef6ed2098985d4f4c63ebedf2c52286b3c89bcd9852a1b620c63e802a4614fb0c3fbe582efe75c43b324a2eb5e4191,
0x1f1a78d681324530ab74cc8e5d3ad9447c470e051435959dde85b5a154579091f82fd6b7c435a994aa2505284610447245f7624579001855ba481e64885434cd349179f29a73870ac5eb7e52ef67951400cb37665f6572ff6650307ccc6697013e52251c2b224cfbcba69ee9a2261455150c1f774575970bc4e95f2ff62d62b1a730934a8f685401d6a130b8c9854c264acd2082654ef39740c0133af3f9a6c983d6a003f0c89946540061738403092651950a803ac6906d3808312ebc958f13bfad400c2add3324eb3974ef6511e0f8c50c55f87d92fd6b56b708a309eb34cc98b4f989f4248cbfdc040dd6af20032c8432b97f8183e95f701a49339538db9b1868311269b69d69f32d89b74220bacb25437304456177a6eb3d37bd6afca4cd2f14787391b6cd9cdbbbf391f8ef6624e0c25f147df923134ca43b630fa175972a9ef6a,
0x54888f1586f321ad90a4a933dc07f308bc14c421312a4059872e7329f1f8dd619400f1a712fed20c0f492dab9bf790abc8010f5dd2225baa2665007c120c4a0b80ffa631639cbc6ebaac43a435624c1c00ed791cc9cb8f68b5b01b12801504d4d7e577ddacfc3b11f99592df386188ff37c585e390d56312802489dec41e43c47267b12a15c5a635e495222ac879d7d3a5894003be38517d9e0d3be4363ec790f78c470bf91d4d3248545790009cd611290dbe2b178ff14d36d3a48a4213a71d7a1561cd2f146e46db36736eefce47e3d9bb689a84e80da706949358b85e27147eb2890c2fac61592bfc2759cbb288f89ad022d9502f28c5e79e4d90eca3c3e18a3dd652f5b01bbc3da776a8a00fc17eb5bca0e21ad46249caafcc44b1267024ce373f2979af3affb3cecff8a242a24ad75d284e5d3ae16d053623f65190d,
0x1626adfe6eea80fa0be70c2c165a02bc8012027743d37f771dfc88b5a96eb5c8b0b5d9c2b12a18c4407e0e5d452569f7721ad854dd5864651327335b62d7f8a00537e226b78651df3c5e75739b2c3eb92b8c0f199257d5aff15e40023fc029a44545dc2dd535790008ffa0a292b4fbb93ca5ba6f2ac26784d16b90f9822070bbab1ab1f6f0d0ce1dbd4012223c561339bc9abc87b2ee9ccb73658657257e8193a143aa3aeb9a88a1771c358f1c54526bd08d09e637455e48e79111e15bcd7c5108d09e637a14bbe6a67ee846d99591ff3860fefc0315269e90d589ad845fc57c12080397541ee28be98c86b33d588c880a00401328c900d4e82e26c62c2f1af3e010140047e80353a0b80fc62c73978e4355880a00923e873863f14178c585e32cb56202bc8ed6656bbebf3c1f81df92b4fbb8a2a11bcc35be54f5bd32a83bf8,
0x2675c5bd5e400169049b4dc7eee4f945dc165bc6f26ee5bb09b30b7ab869114ebe80f14e612de357f4fe58f59f19d2d90545a68017e577e12eee19477aa3bf58c0e8eae98309e82bbaaee17f4f945dc547379923a7b9c309ff21be89b546ddd5e400e84888c0e8eaeac4c1d3905362bdbbabc800908838b2c14caf1a1cac4c190d34215793f1772a0de5d91cbc4c2d24417f16b210ca3bde24381869e31f3023734e73f0a5e9257ff14003d73658641049b4dc7d615f84ae2c1e31832505ca5ab68c7d505e31eafe949ce3c32232c58a44a00625dc328ef3538985ed78f19c72313cde29b1a21c46e69f30bbab002f7c70bdd0bbddc2fe7a713195bb59fd7c7f975b67161f33d94fbbaa3145acde45febe91320278c5ee918ec3798c5177a911c0510d9eeee3a2632b76b3f9fe6f8ce2c3eeb667b29f775203e06566a7266c57ce182cb,
0x241cd4ede3f0ec7f12db80f3860857c7f975b61f33d6219736273fa8f4e13e31660485401f881790b8778196a3e4bb5aefafcdbcd03a45a0bc844064024cefea72e4e273359226e3b2a492dccbb808c0efce0fe2802446b253cd52505361d92151a99959fadeaf2007e1c95ca6de397216e3e89f1f8e676e16b788600c43aee5c0b48c78ec939cd8fe4f383ffc51a739f5ce25fd1a31e918fa5c522c156940c5df385a69dad77e0bc80c84d20520c886eea0017f375e03cd9df9e9b3bce5ee3b0ce25decea2c20b6e2bc80090f8441c5a41da35b4da4587ca65b5da3d0e6dd33d6df6213976278fd62916b3bf4fa8024056e3bf79b399f81e99f87637525b9cbec738616178ca07d1f4af200771452569f430dd61ae1fcb75aa46508ace58e645acfccfc57ad21107f4411f3d2162b2c42a0072b66298857744d6f0ca3bd54d53d79d7fe6cb0fafce84f4f3767,
0x3b4a9a5dce8f92c577aaa97cb786de8fe418909ed31909d0568444660579003010f51079256ec72676d2d5148b64d9da879da74c1a94b3498492d80b23db95989a03c935654004c3303f869c68dc95ca5cace5c67e9dcefc69ebc8009c29e74a6cf16e8d3d0d1ffc33e6ce347477fd953bd10d9c68e929ff1ab8ced763003c272f3919d4015229c3d8c01bafd28024ae07cd9ce5d3ce9e3faa3eff0fc6f6e7f392fd205e42df2785032d4681d22c670c0fc8138a31eaa6ffbf8a180c7904997ce2cc1ff4f95777310fa3ae8860197b93333aa44609463ebc948b0a1aa4f230c2801ca7e830b1f6e56741829cbc69826762ca829b27c65e7e402374f1986e1f45e28a716b395fa530fd2165b10ffd1fa72b60dc5422b0fb10cb9b13a7d5e4006416d33d36d5901e39211071675da4585e3438a77fe4c12cb417d28fe90781790bb78fea00185,
0x2b6dfbff09df013dc9ba801583c3d9f3260a0a6d09f21a73380fc5790009d37277a8bb85bb3750f159374dd4b84e28f2750047dc32b6cf67cc982829b162c868aacdd401f82f2e13a06650580f6e30afc72badb5913cd78decd2eb04dc3b1a999cc58c9d2775b25790009866ee9411c8c4a3ce582bd9ba8595904126d3b20bdb6bfe1b75b7ce1d703b19c993a501728b10759ab164a0026198748c5cced70b8a009da6e353778763d325f9dfe70bdd00130cc26e9baa89ff7653b5006244ca6c7374ec4e257588c12cbe74dd400da634e336db1cbb6fb6eb6b8bda79af1bb7d3da7231806cec0a19fa773bf6da868cce778f4f0619f17b39717ba001b775b4c177a85ecf4cd4e77e54f9c2f74012567f4c0e5da9d649e6bc69ceedf60d3918c08b1d3d13da7ca634dfa0a88c337436ec0549dec64f698c84e84282a336c0a353,
0x6e9fb0b09148daf5b01be4a0a6c3dafb6742cbbca88455e4918614cbc594651df5b7c71bd4830ef20a6d09e92e46e9e330cf8e54af69ea7aaac52edf5e12d7f55c47a5dea3785964d4dea009074ef8257b31a761f85a3f4e1588646a001658fb38b8eadb17b9b9719f0b09bfa8dd18de33b3212df3a77562f31d13fd4ee886f5003249e2649b2c12bcdd4013740bbe4c0caefafc997aa4bb5f9970651df5930ee9de72efeb0c87a68d728026e91a9060bc4b6fde3373775b68ce3a2676b5f95df5ad1f39ba8009c4ca2f633723277af18d3f995257ae26414d8a0646af20067c2c25ba34f40144918a3d305857ccc091a8e64e5d7033743b0c8c9ccbe57c5eea1e3d926761d89986ccbd865814829b4eec8d44ff8e64643b193c8d5e4fc2e21859657a26f235603b07326ea328654808b5c8dae28e5cb2701f8a009ba9060bc4b71f70c,
0xed6bf2bbe457c90b8999611c9dea2ee16e9150f1584740f9abb0ab0c91d5e40098353aee925a8836a370cf07829454082937993399de711c4de47520d71370de7e23db6199016a56156a114836af2002e141917a25905ed021d2030d93bc69e9e5393cc5fe6c328ef3394f5641152a3fc432e029bd3d4b748ea9d5443db52f3d7211e023d86d4011370ea9dfe8f45790007913700eac29953760df41b38ca3bd82e60a8e9e2c0e497365884fa3557fa2bc801801b94d7f233e296417e09909e718b202d020320121d789414d920c7fc7b5122372234432111b117d1b349122a26f3ed8c55cab206d4834971eddf8c889c5eb257929e8177c9e1351a065f1de45483031f30a2ca829b139a2446e9e3182a74c2b2577580e161ed2bfbca88454faeef2a78b2d004ae91277bd98d3c2d74385327492cc8a8595904126d371f38946ca2e6e615,
0x212c8a803e14848700c5212dbf6c07be0c418ecbf2bbe672a8e3e7d2c1462c8086dff1144cc85df199e2cfd65e3775dd59b6634386c597d5256164ad5285939918d17462782906b8944e826473f76b5f978784b6195457716152f416968b64cb17a889708abc8009ce9dfb128905162736806d580a23fa9b5ad2b41837c68b305c86b03915001106d133216c9716e04ef5e31a7c62a4f050f159c12bf01f4178ce72c2c521a3b371b22c553b82aa4455586622d856404526e5320c85aa4afcaef99d9ad8264702a3c80aa42d65e326f71705001f87690735725b9873a13fe2413461ddc11bbc14002f61b277af18d3e3152436a0da2d02ef92d05477f50da85d592e58c9eed7d94809122d4ac1e06d02f0f21b511cc974172bf01eb1ce90dc01f486cd9162a9c1b50aab2d1161b52a3c039f8c27b068b5b039b3b0591d5e400438a662d8c,
0x19e58af9c903859d79860a6c46e5eaf2001788b10532902ad9811df0f440bb4151dfd48aa3ec5d592d93fb2f40cec80c4c807119bd1bd15136ac367f85790012cc92e8c90a76b54796462fa0fb701e8a003f0ec2f64b64727205e5ed4dd7e577e6cb1d8783257c111d447325ca5990d192cce29860d0f207f654a63c37923a94dddac792c23a818d417b64bdf88e64f96764ed65e848bd4ac1e11d0917a22e52e26e906c7128bbe08aaac29391d4cc8d8fa436a381187c1262a61cdba552035b6a2ea917a889a34bcd1e6438a1e901547817691ec88abc8007e1d85ec96d0ee714595694ca70bd2c96b1c3ec2f897abc8d097b273582f50f158c82d1a44d1f29702f13348978c871480f488a9914633332529ccc3e93678da6070230eeeb824c39b74a8fc3b0bd9909aba1d469819697a94dd77d7e464a8e673202c8,
0x179f2784d0ac9484c1854a66cf4618751ba218ac6c749b8fb7b03b5262a4d9a30a80192e5900e3c56798fb5305e97013265ea0022a4187c125b1d9d1cbc9de34f01352b0869e7dcb59e25f1de366c68870f6edc2fe46e7df307f385bd8f174113106907bb5a4a9150017899418d4331403f44bffcffab88e165d36765765b2f5445aa3b00be3c4c3fb0f2a9ac0ac18aadc435236ac72399fa8bcfdb02ed05477f52f500132b2597a25d28f1abfaa723d280842ed7233130e1aa7ca5802f57900290995f1d51d806196466261fd1d7ec959478ac4094872560554c7ae2eca5e40c3e155b8944cbd400449de34e5e3f031a8b888b22a003f0d3af1c0bf09a09e6a9255b36344e1409fa800994fc34f1330b04811a26f27ea009073374ef1a7615193cd30e6cc2a76b547962e2405448728d9fa800fc3b0bdc838d39bc92da1cee29e7c06ff6c1701,
0x586042f25b21db42a465fb5857ccc324cec30ecc37305eb2f322405ff5915e4414d9121dabc8c89596db56308d81b4db5d83cfad82f10c0e4e6c8a95b30b6db3d56d36d7cf99e6c93ae036e23eb8e559d0f968468670cd664530e8f0bd4bf2ed6bbea9309712f0f17becd4fb5179fb785593032d07a3fb4e5dc47dabba749830df6a0017be72778d3af1a79aa4d53cc6936281e750d3f4a8039d202ffa943f3f30b5c23a609a73abc800d1a3b47db47b51a479c80c889a57e12e97a28cf82496b1305e72311bbb0687d2bd71b0aaa8bf3abc920ea8ebf2ed6bbea932c2f0f27d4fb701a73d1a6cd19915e40032f33189a57e1264519f0461cab492d63113033df313393dfc39ca4ea231b73aaa4459fb06ae792acf857907623a3ee2640f4519f0529d6076a4c34c59b7a2bc800663464a524bf34c0c3c8eaa978fb5f976b5df32f40,
0x15e84c538b04829b43c67714fd94a5ab1eb6434555b2ee2dcd320abc9e8a33e0a53ac11579000188733394cc7ddf0d3ec6f280cc63265f3211480ffc713c6afed20c0f48e4a10c969a52a3aa9be3e014eeca39e58607cd69840aa43c6188118bb22a8c5ec0f0f4fed5e434a537cb4ecf903cd9ffe34af2004c1a9d28d20bbb483160161b8a4cd3be4a7063f955367b04d912b9a1a500111a5ce18a48d57c17ef33140fb277d4af4ad6e75793ed02f1332192e126a79aec4cec32f5b01bc7cc1043fe3dafb783482bd3ce5adc26ebbb2915db9be6070cb37ed401336556d4af346ab0c4cf7668709a9202ffb76af23fd9e4cb055678bcebff2916c3ab022cf161e152b1a87b3c280d5ff5e79e4958eaca4d4a865155b88fac3ec406ca1fc2a4fb7a777b3eb1554975ff9e0eaca4d4aec0f0bcbcf3c9630dcd98658568f43e5dd
]

private def stream4 : List Nat :=
  (List.flatten [stream4_0, stream4_1]).map (decodeChunk 11 256)

private def exportData4 : List (Nat × Nat × Nat) := [
(299,0x200000000000000000000000000000000000000000000000000000000800000a1,0x11),
(586,0xa100000000002402,0x28),
(550,0x18004280,0x18),
(732,0x1200800000880090,0x70),
(1080,0x100000000000008000000000000000000000000000000000002b8001010d0000,0xc81),
(515,0x10000000000000800000000000000000000000000000000012009201918f6133,0x790099),
(1102,0x201000008090400,0x32),
(1106,0x8100000000002402,0x18),
(1111,0x830000002402,0x38),
(1110,0x20000000000000000001200920111012402,0x1688),
(1105,0x20000000000000000000000000000020000000000000000000200120199016533,0x74119),
(1107,0x20000000000000000001200110191016103,0x4025),
(903,0x20000000000000000000000000000000000000000000000009101130111010000,0xc31),
(354,0x8600000000000183,0x49),
(418,0x814009c02002,0x100),
(1124,0x804000006000,0xc),
(438,0x5010000010c0000,0x28),
(945,0x60000000c000583,0x9),
(445,0x160110010d196683,0x28281),
(1131,0x8600000000006280,0x60),
(1143,0x8600000008086000,0x70),
(1150,0x820000000c886482,0x600),
(1138,0x40030010e000600,0x0),
(1123,0x20000000000000000001001900100036180,0x910),
(620,0x1200000000004690,0x40),
(1103,0x80000000000000001718004182056100,0xe808),
(378,0x240000000e002680,0x40),
(395,0x301202100000000,0x30),
(467,0xc0808010400,0x2),
(468,0xc0900000602,0x8),
(308,0x50c0800000400,0x30),
(197,0x100000000000000000000000000002010f210c010000,0xc61),
(228,0x100000000010000000000000000002002f2104014384,0x1c620),
(366,0x100000000000000000000000000000010f210c010284,0x2308),
(69,0x14004010,0xc),
(360,0x2000000000000000000000000000000000a01300000010285,0x291),
(464,0x2012a000e010104,0x344),
(589,0x6012a0006010104,0x1a4),
(567,0x1000000000000000000000000000000000000000000000000701800124030000,0x581),
(611,0x401901100004100,0x80),
(644,0x260130010c010000,0x81),
(663,0x60130010e014285,0x121),
(601,0x820138010c010184,0xa08),
(653,0x200000000000000000002011c410c010000,0x601),
(566,0x1600000000006100,0x38),
(670,0x601300100006100,0x180),
(682,0x601220006010104,0xe4),
(659,0x1a00000000004280,0x30),
(192,0x200202100000320,0x45),
(433,0x2200114000000100,0x30),
(494,0x220130018c01c100,0x808),
(130,0x80000008c088400,0x0),
(132,0x1000000212061000000602040,0xf),
(220,0x11000000490049000000,0x80),
(225,0x120008080000,0xc),
(246,0x800300100004286,0x100),
(15,0x10000000001000000000100000000010000000000000000000000000860005e5,0x3c45),
(22,0xb01104100004104,0x300),
(74,0x1a0400004280,0x68),
(118,0x20130010c016384,0x2040),
(252,0x1000000000000000000000000000000000000000000000002e01800124034180,0x5408),
(222,0x80010000000062a1a08000000000,0x445),
(163,0x60091044612,0x400),
(76,0x60088008682,0x0),
(112,0x60085014612,0x4a0),
(168,0x860000008214,0x20),
(221,0x60085014612,0x4a0),
(19,0x60400004210,0x28),
(37,0x12000c0000000410,0x30),
(49,0x20090040c006793,0x11),
(4,0x210000000001000000000100000000010000000000000000000000000800040a1,0x3e3),
(3,0x400000000000000000000000000000000000000000000000000000000080000000,0x0),
(9,0x401000000000000000000000000000401000000000000000000000000000010000,0x1e),
(12,0x828006001e000000,0x10c),
(18,0xa6018e008e01d556,0x5902a0),
(20,0xc100d200100,0x20),
(38,0x1000000000000000002421040124010401,0x807),
(78,0x2204220000008050,0x90),
(23,0x860000000e810104,0x244),
(71,0x8600240206800000,0x100),
(166,0xa404000000000104,0x38),
(31,0xc8008c00d004,0x184),
(134,0x8400600100000104,0x60),
(174,0xa000468000000140,0xc0),
(231,0xe20000003042,0xd0),
(235,0xa08000002002,0x14),
(239,0xa801408100009004,0x180),
(149,0x8c010c000446,0x340),
(202,0xc8048c005006,0x308),
(87,0x8000068100010107,0x203),
(242,0x442000000442,0x28),
(247,0x2000000000000000000010000008100810000,0x20),
(61,0x400000000000000000000000868408010545,0x1841),
(250,0x100000000000000000000000000000000000408508810000,0x94),
(213,0x100000000000000000000000000000000000100448020000,0x26),
(273,0x4400100600000460,0x80),
(276,0x2600342042903000,0x0),
(275,0xe400000004e6,0x110),
(241,0xc8009004,0x18),
(260,0x10a010100,0x1a),
(17,0x1400000091009100,0x40),
(89,0x260096280000,0x113),
(145,0x800000000000000000010001000100000000,0x8),
(274,0x4000000000000000000000000000004000000000000000000004010601d7019121,0x70021),
(284,0x6041481468146000000,0x4400),
(277,0x800000000000000000000401260146000761,0xc011),
(285,0x146813683f203d465,0xa040361),
(281,0x3c2000442c2008001,0x801),
(287,0x280108056801080,0x3),
(206,0x4400000000009004,0x18),
(293,0x30003000880090a0,0x2),
(290,0x20f00002608080109008124,0x1c40),
(212,0xc0000000044200000000,0x18),
(288,0x40016091000000000000,0x0),
(294,0x50000000d00600004440,0x2c4),
(95,0x300016008e2890a0,0x32),
(111,0x20201600de2880a0,0x211a),
(2,0xa200140,0xc),
(58,0x100000000000000000000000000000000000000000001008100810000,0x20),
(60,0x1000000000000000000000201028102810001,0x281),
(92,0x2401242209000100,0x80),
(141,0x260026018e800401,0x2103),
(16,0x2600000005f0,0x49),
(39,0x89008030,0x8),
(85,0x2080000088100000,0x18),
(184,0x6010202cb010540,0x2808),
(289,0xc00000089008100,0x20),
(306,0x880300200000000,0x18),
(307,0x7041c600c6005601,0x1b),
(309,0x40009000044290005000,0x203),
(201,0x804018340034002080,0x803),
(203,0x400000200000000000001e013601571104c5,0xf8206b),
(310,0x42801a0000000000,0x6),
(296,0x10000020402040205,0x87),
(96,0x10204000002040205,0x87),
(209,0x2000214000002140014,0x3),
(270,0x200000080a1000082a1,0x21f),
(317,0x4a09c002084,0x27),
(321,0x320000009a041142,0x880),
(107,0x802000200020000080,0x11),
(73,0x10000000000000000000006010685b08504c5,0x9000b),
(236,0x128100810001,0x61),
(68,0x30010a010000,0x6),
(196,0x14802400820404c0,0x502),
(88,0x240400000440,0x14),
(259,0x28482060000,0x20),
(165,0x2011600020d0400,0x1a2),
(167,0x400032003484429444c4,0x40015),
(286,0x2281000082040440,0x160),
(314,0x4010000010c0000,0x18),
(267,0x20116000a010400,0xda),
(268,0xa0100000a010000,0x2d),
(101,0x18000000000000000000042002481bb0f04c5,0x60082b),
(120,0x18000000000000000000002000481bb0f05c5,0x30104b),
(32,0x400000200000000000000000000000400000200000000000000400000000010005,0xfb),
(33,0x40100000a010100,0x3a),
(182,0x2000208420840084,0x3),
(191,0x290000082120000,0x20),
(97,0x460c10060440,0x2c0),
(114,0x6281000182050041,0x505),
(199,0x6601008182850141,0x3009),
(83,0x1400000000000000000000000000000000000000000000000000000060106810000,0x81),
(185,0x1800000000000000000000000000100000000,0x2),
(193,0x200020100004140,0x34),
(28,0x4000000000400000000000000000004000000000000000000000000400800041c1,0x395),
(65,0x440190010000,0x30),
(29,0x4000000000400000000000000000004000000000000000000000000400820041c1,0x7b5),
(36,0x80019c010001,0x15),
(44,0x40000000000000000000000000000140000000000000000000020100810e850405,0xe803),
(42,0x48040440,0x14),
(34,0x40000000000000000010000000000140000000000000000000020136818a8105c1,0x3d3005),
(55,0x100000000000000000000000000000000000508108810000,0x84),
(43,0x4000000000400000000000000000004000000000000000000000000400820141c1,0xf15),
(45,0xa10000408100a44004,0x3),
(50,0x500000000000000000000000000000000000000200020000,0x7),
(64,0x500000000000000000000000000000000000000200000000,0x3),
(70,0x2400600990040442,0x400),
(80,0x1081000008010500,0x74),
(108,0x20470010e242205,0xf),
(126,0x10304000003040005,0x103),
(143,0x46000600000006004,0x87),
(62,0x368170019e050581,0x18213),
(30,0x2281000082010540,0x2c8),
(67,0x108140018c010501,0xc09),
(102,0x3002160000004080,0x1f),
(186,0x2281000182050441,0xa09),
(190,0x4600000082040440,0xc0),
(151,0x8285828002050001,0x57),
(179,0xb380000041d0,0x4b5),
(79,0x428402c00000,0x1),
(94,0x1000000000000000000000000000000000000000000000002001600182051542,0x4020),
(128,0x1a01500110441,0x159),
(144,0x3881800141912093,0x406d),
(117,0x2200300800000090,0x23),
(198,0xa00000008010550,0x50),
(86,0x20100008e828104,0x200),
(110,0x220000008ac40040,0x100),
(200,0x2a01408106809104,0x3000),
(205,0x4a00000002060000,0x30),
(208,0xa01409106029104,0x2000),
(46,0x2000000000000000000000000000000000a8100100001d145,0x16a1),
(218,0x688002c00000,0x31),
(223,0x401401100009104,0x100),
(66,0x803408100000000,0x30),
(26,0x900400005401,0xb),
(57,0xe02000006802402,0x200),
(82,0x440090050c000400,0x180),
(100,0x6a0000000a800440,0xc0),
(156,0x200000000000000883900782010140,0x7004),
(204,0x28090054e800400,0x0),
(210,0x8c00000000000100,0xa),
(56,0x24200000bc000480,0x11),
(153,0xa01800188010541,0x411),
(105,0x2a01d205ae0155c0,0x190062),
(219,0x1000b2008a8090b0,0x80c),
(0,0x40000000000000000000000000000000000000000000000000000004008e8141c1,0x1835),
(1,0x2801a8400000440,0x60),
(103,0x1400401800000000,0x18),
(8,0x80000000000000000000020014008ec145c1,0x161e5),
(52,0x401850800000,0x3),
(98,0x110009801100,0x4),
(41,0x4a00d000f2005140,0x200c),
(48,0x900290021080,0x1),
(63,0xd00c88850100,0x20a),
(81,0xb000b0001080,0x1),
(51,0x8c00000000000100,0xa),
(25,0x800000000000000804000000000000,0x7),
(59,0x200a0000c080,0x7),
(72,0x800000000000000000008a04e285270505a1,0x754065),
(77,0x80000000000000000000828520c526000581,0x30003),
(75,0x8400c000550,0x0),
(5,0x80000000000000000000020014048ec145c1,0x241e5),
(10,0x804600100000440,0x60),
(6,0xa00d4958e8145c1,0x2920e5),
(11,0xb008a8801080,0x5),
(7,0xca00f091928555c1,0xa002c5)
]
private def exports4 : List (Nat × (Nat × Nat)) :=
  exportData4.map fun (i, bits, signs) => (i, decodeClause 265 bits signs)

private def stream5_0 : List Nat := [
0x189c648512dcec5734a8d3406d7479da28c1a992ea348c9f9cd4e9ffebfe3ceb5c50df91a7e8997792e1f12fac06e82bd666a6ab4e6c2695759b018597e4132f3c0234d01b5dbf14eae0e8f86037415eba737ff780c34aaf4a59d808c904e42f00eb25aabf234d1a9d84947fd0d4e80dae28145fd132ef27c4beba09aad39b4ad80bc0fbcd4e80dae8c9b23b3be17a21963477e3534f5b135ef4f94695c1a10466d74ddab3d86c91d864623c49769cde219479923d01b5c8d20933fda3880c9a1d37ea8d13d9234d01b5d234b0efcb7cd2469ab457046935360dbc95749863466adcb926a746a765319b6083187981dda57c53bc78e0b508d6841e161469469a036ba8c3279733733525d224e0c59e9aa9a99a6ceeb0db0c9a9d5a3adc82768704f76acfb2fb29b29a79b5f1646fa296d1ead0d04e09ed0e8cd60f68b5aeb4322df452bdfd94b05b087dc99562cc6b43,
0x2f20dbe8516db2e08f1a39ad68d58f9d6ba1e8252474f5691171420f491e91ad874daef261bfa30caf4967b011ae90646b602f4fd131471560560c7ddf6d1aea3ecd4cafd1ad3f6c9421906c257f50f20d04b871e483c2ecbade8a564199b0aa658251a45ec5851ed1ae91bd1ac67c6756051a68a01b19aa67d18d4e891d3f4b56c95b6085f92bfa879068256cd0785d14ac8333b25611acb68b67add8b0ad4a368bd923d018d0820c4b24b2caf77c45ff45295fbcb9e4bdfddd152667d6a12f9bb5af4e21f54a0c1a4ee4c922e0944b6c3e7448eb9614c9097fbdf9fef43b22d612ff501b5c6a6bde9f3662397396e8abf0c3fc4bab819485ba5bdebe1fea036b8b7cbc7883974ff147d84fd1fea036b8a0f860328b5eb7cffa25899af59fe9cb2f12dfe23fd406d70c34aa7492e935afc547cb086095a95531f341905508fb67f91a5a4472da4df366b56f4615fea,
0x18808bb460d8aedc8ca0310da337c4514af7e4ee6663f6c2a12f4b0066c7dda63d96b50b7921a144145f1e58974652beac0f243368ba3374db03c57e3f74068fb464079108fda7ddc40f2a27e9019013ba7dc5eb08c2c6214ce66995bd11d726d226232a3280daea30ca504ba304375ce1727ec81d92901d01880f0e14379d62bdba31404f54e25133db1fb1744d8ca316ee8a5511b4764199b05b09a63d8d650ad83e1c486d75d76489c8cd76c7eebfec38b172e1fb171a452b20ccec9585424fd4fba7144245a4690b901a4a901d019b62bf4603c87a8824ee2ca3afc0adec2a327da3290b50ac594afeab06b0f7ea73651eca33626c91ed147cc306bee171c57fbe228a57bf79786b53d187193591f3a9098c98cd2b35f16db10f2ebf3617c1764f72bfad7467a7ad7bbc4ddd62644ae601bc9c0d098546a07247a036bad147ccaff7c4514b50ef7ef2e4cac246b247,
0x55b7696075afa059e0f1a7b900e8a62a21bbda3280d23f64e3165632797b154a73895d40bb88c11f7aa73ac1ac3df9944c9cf61f7a66f88ab3e2f6c5e015e5e82dda581c78c80d8026e7920c28d348315af481e486c560cf6a031e1d0c0c7d97d75af2dd204c51c55834431a31b117944d0c196d43307880ea47ca4cf0cd25e47de986571b661bb178bd61f2b58cd99ae1ae08f19ed4064633fae5853042425feec1647eb0da169cd93cd4cd6651ec8f0d8bc7ccf628bfa490a44cd6f22711c56120c4f03cb06b528da3468ca8052b3159beb168f9d6b8f665d6171f37894f95a72a20c2be58ab1acb2cb67b55a2cbdb0883cc2ab1a3e744364a69fa8313c7929ce58b6f0403cb7e8db00e3427b54648f9bfcbceea150ff6c4238f62b233e13c7d9b47af579746557bc6cbc4923915dd626c0b21379381afa8564e7b5018ac8caf9f66d1c64f2e71259ab88abd7fe188fb5259c14a7,
0x3d53bf3db684674f6ef1628ac3353227805dc46cdcfbe17119a62a95a1b0f84492df6b960dfb60b3f2e864426f644f55e3a2af3335249a24983932334b23b243e1321a5d70f548ccd6c9c4674e41dace23b24964fa735c6d95cca35e3d9410c4dafc924d1afefcd154a69f6737df0889bf647c89cf5572c2c167e5d0c884dec89e8d7e0e4f6323e11eaae4fc9afd44d9df9e9b14ae208589dcd5885894cd4f569c9675ed5875827b328f65136b93f26bf5e88b1939a9d42bd52f1d04269f4e41dace359dfac1cafe9c7de24a469a6f85126d3ed42ff113c02b738babc570e6b5e666a46747b3437db7e9af910c4f8fbd08f4ccd74444f5d059199910d1b59a793c3ef50b30764f0f3b23daace720edbf560b28f64786ff339c02aa4cde6fece2ff54119ac93cff5467d8ed9cff3dbbc5a33d116761ecff2f3ba87fb6211c64eb959f17a3efbe22805af77977d976f,
0x7108ec90d3ad836f285b6446e98c4c92b393a83932334b6035eb413741e11ffed20b4a05178965306fa6f8887b5d7c5d5f54d7ce4ce4590dbedbadb2daada649a6313108f06a1a3e790a4d7e85ccb6175451175a030e5a2272ce227145d6249fa68476486d2ec869b69f6a36a7c189872e74233b83556ba11e0c33e7238356b9c83b59cc9e30b04ebe640ae9ab55b94d28bdf3f2975f11285d230b4e9699e2cfa1aaa078c0a2e80cc06f7ae828266beca664ecaa1b623f884683e516d30d0f3c30aac67424e1b75a9185ae13ea9ff912bb689f66bf5ae233c38046be493577bf59c6cb4f4b4db0bc5aa4efd7ee58dde108ceb5d5fb2925e2b9614c5fb4ea79743a6d9ebbca75d99588660cd7eaaefb2249a23368568106fb6fd3652495cb0a6484d82b8aa5c46751367a642827aa53d5249a2335cb0a6484d82cfcb9cc1cc13c90cbf919d4a49e9f6504ed12d0e20647c2,
0xf55836f285bc48d080c62611d921964aeab4bb2060362c316fa40f09a6f80d3f3b69d6d46fdf3571bb25ad4e82a72a3aa2ea6c7d0616bb6364c657c52f47694d1625d28aaa5e10b85d4b93f21b56b8bd6524ffc36d1410e515dc41cb7b9a21170ba80dae3d57bdca7d0366c14ed9aca3e0e96480da80dae2f594955f78536d85bfa06c53bf13e3807cf302727406283f7cd58b95c130c2d01b5d832e58531d0e7e5ce5c9072304ba95e09e484b7f81794c0e0d5ae2f5949185c1a09ce4f7c44fdefcbc43dbe0470fd10afa11a668ee522cc1a981dda478d755147921b15a542ba921393e83c2aaf9b6c2d86df4f88d1f802c981355393a0320d056881e743a4624d336d173dc9b6d01b5c7aa7b672729bc0577c45be500d86099e57a687274972ff938590aac1b79130f6e80c397c42a4e5fc44e1614134dd2f9c7ab4be2507efae5f885c30981,
0x560c7a7d4e3952227a03141ddca855d8353fcaa0c9d1940634b172b71c507752a1571a5413993f0abcccd4d2b5d58b5935aa8cb94d81c44e2ef4459d86a74c329827949e8391e1706ae3ab5aad2f5233df113f2ca7f11836f29753488988f8291754a4c88b0cb29d35332057131a58a9aca59b6b04919d60d577c760d54cb09a6501b5d3a6f0bd25bb6929bc06212df8e79cbc1ab5c46756b55a2e0117a978ae0c1ce45d5aec1b7eb385dbe22a63f2c2b97597aca4f10ba7a0476f0b0b704fc06c4699f38c05d5aeb0827fa4a6a512e2e9161a1044cc4af0946c9eda05d351c2ed3f7363e8baa7cf66a304f35cb75f1b1fa5552b01af5c16f0a31ec285dd023b921827942e583a1b9cd2ba5c30bca11e607802ead71c997aca4aafb61e1616cdb6515aeaa5553e14a4ceaae749ce695c61891789108ee80dae0d85c5eb29324304f28,
0x692f2f675399acc0b4499136b23bad70258733fc66c4daf6a63f1d0f3e3e06d698269308a9622b3a4a5b9e2be9d51940674734463135053e69406d7113c13a308ed7250568db70bdf3c36d2e3ec95d29e8ca8cd2b402aa4f166faf0c563e6d6ed6b35278678e6b0f169dd545a4db680dae78a85650bea104d6306da44ae90991f5f12e333559519106f728a7bf71937f3571371e7640b6fd671b6d13c831e5dbd28222c5293e74a2b5d2626ae304d61098697f144b79439fbe2cf8aca51406b041fa86becb48cfbc90add105d2b2a319f82d5ded0945416b03ac0ac18f1f3c8f65d34eef5f4db066656212233566991362566b35a32fa69913bf27a40700b4eeaa2d2477562f59f17a56462fabc560ee20d0f4189e5b48dbd07e8ca777af9d8666c42ae625a098cb4656b9184666904eb864f043c25c3329119aa65af7b34f399ae5efa63bf34a227233,
0x2bfb02cf21e349bc9836cee71309cceb6b7ea73ac11671691c56056515854c3ec97011442735c13b517d19745144992139d48a9ad3ca73349b38eb680da2c41a4d9cc9f4e6ca26b1e4abf913fe1371691c52cd3c34c366f673086713b53ad197395ad7567a60af6a63c64afad12645529e581d9d4e638ab02fc2afe2fe36e8e672747a60b71c6db285c39560539391535be14e6693674a2a8932272a44ae2d59dd5f3e775a5ecde4e56b5ce330af01301669360e10f2e4d66b23072b5ae60555735aed4e64d7670c4069c9d45ed67af6c4dc05cc8ca2a508c8277a13275c2328f4c164671c6da476f4244aef8491af99a4ad18466a8ca9433fc13e21cd744b834910b39a1e9cda27b23c9222fcaf1b6d28a3d305919c74a0db6514772a478a3e6c5e0b501b5d5b45dbe320cde53b4766db40623b5c225748fd159509fc69367327b289e4bb0cdda0d252dcf28a857,
0x1dcbcb9c4057a597ff4f1827c54aaf0f5115280b3dba941edae396b9abd0ca2b5c982bda98f54739f3c327349fe6206497ebd24fe608f960738e0410ac9fa7b75ae942e1edc029597bde267138e64e95e9f209ce2024fa5b191a4ca28f6de84c9e707b74063db68b5f553730102ba4149441247c94c64693f742b94bbe0d2aafeaa1ce077e776a355a55fea3c5845fe9f4f6e80c726693f7150902b9f0615cf9d59dc405a8d3dba19127ac1c9c3d4436b393ad72ab9f2b089e265817393ad7468a60af6a63993cc8ca257e9055d28ad74a0617d54dcc11f2ae2004809265a7191fa34229b0991d47a8bee7c15fd1df56957f17f161a7d9450197b626cdacc2c6430647f77c0a85f6482a36515ae464a209ce4d70f6cacbdf3c349b3993e9cd944d6ec9815524656b8eb57d4209ac60f54c55e85a0693d959cca2c9e7b75a280decace65164f3d5a3953ad7a1,
0x69e42aa36656213356259138cb35a645814f6ab3b7ea7364f3d9947b289ba21acc0a7b5018f4cef49ce2a2c25f5ce844d8fbc02ee23662b35b3c562d62f1f7a3bd54a0163655762b3c51d98bd8b66ccdec89bf6486afcef680c77bc77c55b45dbe320542cde78aae6777a56753396713bda031a49a79fcae2a1f8a8afc765f3557574049ded408999ca3063d32738af1cf46b9b88d98ae26cf14d6d8bd8b651504e64f043c2b79884cd589632d89d8a4ef4efd06333ac18507a7c73d1aa51b373b37b159e2c8eb178ecc5a6f7366d8e44d8b24f22298e141c99ad959224897b28a68b49360e5cd8b502457406d74679a232245fe6064627849ac9765176087cb4c34bf5f53dbfe3d0cf170692323338cd549816654d64189e80f3df20920148d48b22b34af892fd710f6290f199de5ce207919df80922333a6057df995359e2506604fbbc6d038dbbe3ac0a1ed0193057b491e1e,
0x6091d7251263d6223359091eda031ab8f0a84f3ddff179cfbad4901a3dac98f28427fca280c3117a9ef1b26ae40ae2b153b950e98af7027fc5e648f406d712e935845d87b491d725077a526443db406e71027fa0c4f4a0af67dd10b52b324064c1a958947f6a3ecca29314a4c12c6cef686a46d48644335ba2c5293e74a2b5d41362e40ae4c59ff4cb6a3eca76b02c5581e0b57c478d5d491eace190fbaf8efd4e7582c0e44ca23c63da3e2b524068f626e8ee78632233a0ca1960c6c513628f868660f0f6d0d08d1ac1901d6b93dc91c8131532c7b411a88874d22c29dac047720319f1edaa47ea105218fbd1a9d61c13d23f508290cf6a34b94da503ef04eff38a8b172a8cc9ea97f8646bd3673029ce14db67fa80dae3d8adb88d9fe80d3493279e10a086de52333562157312971c65a0cff53fd676fd4e7582ca3d944dd10d66057fa8f680d349327,
0x1d08993a42595ab159bc64f2882758a3da09cc56868f8c9e08624fde6656212233591f9133c735a645814f6a3da2ed8acd3e51c746c78ac5f243433169118bcd99ed480941e2b318d58663362d94547c6f18bca38e8d8f158be4858b48a6ccd3eb5c744052295aae390928f3a51462b4347d24678a64e451b09bb30d3cf24d25a2441a1cf6af4459d86a665304f176e4e399bd8ae362b4939e2bc491317bd6ca6d1eb169bd83d519e7b2c41383c3dac0b39f28bc9e84802874a418df58a0339aff3111f1d17056662a4431013286bd2fb2797777fc5b328a35a9cece349d14f1e847b6b5d54698298f3c6a1a4d9d4e638aafe2c285a8860f16d0258307ab5c3ee74401b6a63af79e2d19c91bd0ae159dc44dd60de7a57d77739f557f58ad7459d9e81f73da09c7b6362b402af7d8bb15b525139f4829f2407b50f99becd49acb4f710b48afa16ca29e29911ed,
0x5c205809ee1038512b578d2bd445b3ff292a8c825f0a252afee7bf3494e51930956ef95ae2a3a557bf4edbb939564fbac0eafeb0a36640f406d7345902825873db9f3b029a051f752bde5cc8fee271e73d5932822ca47cdf4ded3e205ad7158951df2955fe64102d44993faf6a60c04becf38f63da95c44a663ab5ae2653da45c12544f6a036b89ad3b6ee2d9ff949411ead56d81e0b6ecc21e33bb3b939b17f3dab5c744015a99dae181fe9cf0795c4449f23f3bab21928f9a4c24bf7db0eacf2a2583d5ae7a53492a3393192769279b5b0280e6d58440ecae394dc8ff900904a5290283d47ca80aac60276bfd406f43fdc59d86a6f3a476a172b3e2f5fe9e03db892f8cd2e35745a81e7d989b7897b53d92a03d49fe4098b794c8923af4b02c560b581d7c478dcdd10c7441ea8ed5f3991247572f4caf950f9dfea036b9fe58b94d81e3d89ce2a2c5c25f893,
0x1a49beb0298aa6fae0c8d61880f20122320d491217499fb22564fcefe267fda80dae9c345c48dcdf6044df2717a066535ea52bcdf50079c606312634f9639eb20cc769fe8ba8b63cbf6a07a73cf67a120507a8e93c55d34919102d01b5d88735d17f2e40961ccfe286f35e926b0a1d0d24acd81771f86444e7e2e599f64b65f2ffe70f3e12352377093da97b6d6605079e84e93c7dd3491903d5a27353a1a4bee8c81eabe03d7ca07a73f2979306bd0bd8ce2ec64e0f55acaaef43769c19383d5ae37af810f97765f360955720574e7d46932ca183c7b547aad9f3becbcba769a48e2eea4d70fbe56b8e856254656b3cb4aab86b2ca9c47c66dd1958026ec70d1a3e9ed5ae9c468958951cf2d2aae1acb2a717dd1f19b74656009bb1c3468fa0f56baf8568057895ef9c70a27c83c414837cad74e3af7a7aa7c9d1739c95e890203d406078754f9cf6,
0x3a2ba4bbc8464475805f508917049452515c1caa6bcf4d907725fba6903d01b5dc70ea9ec56355180789741eabc983481ec54de4c712837784869ed5ae2b3689f3b67b66d003ce327b4f8a7acc4981f752fd6418296e0f5019e07b0c2e2f1a6d8a49ba56fc2ec022213652e303092dcf6a03277c12c6ab64bebc43015bd6d9ed406d72f9aadbde900c9fe49952ee39643c444f89bfbc3b056ef72e41283d4662a0e595a980d7af28e82f7b3237cbe501b50c429f8b55f105163559cb330e5df2b5c304d776327353e146399ab092e5ba10d3d4df48904b224f4154079e9ce8c66a0c4f100b959aa904c5a80d05bc70eabcbb8ca5c64e6a75c2881e70970d54f9ccd461b4564d9ed9a57656f3e2f0be501b5cf16f6e456eaeb1122ff20e348cf8b40c8c12ecf0935df01e8db70568055ef9c4f0e9f6943a41571a501b5c3e69c71b8d9,
0x4cb9e581b08651fe0f560d7c23575707af9510292cbab4c8d680dae9b1ed720789ce2a2c25f6975c07d9498993d3537e134dd56902b9475a7cbd6f274b2b0e5f10d34d47b05b6d463b1039119d09c89ce8b983d43c23c67363676923a911d353b6c40f539f56b891e9d10f6ad71aa83c7b1038c0ac662f1bcb12202229b83d53167a72424f115e4c1b086f62970ec40f5ae747e38605633178de589101114dcf6aca3dece483d406d75f12597183d65915b25981cdcc9e5f6d66f04cef264d2b9507ce208f19214b888f644158af6f94eaf19f7c07a73ef260d7b120537a22a5890eac98df281e2073552233d35372b105e40f56023349e90d223a036b8609ac97481c88c8d636571d166248dc8bb690941741577881eb5d08697308644cae93e311bd6b96ec029ba5c40ae6113291ad6b99fd7cea655c404cb29a9751842cbda14728d97e9,
0x294d81ec4a5a6d8c431ce0f532cbf03c396e2a2ca7ab74d8e9cece07aa33c1e78a32d1214a50e466218e714a88dc91c52a843a8962562144abb24b9a1be491ea3370121a46f4069cf85996827049bcd2e6f9683c9f315094fab8304a5c1ead7651d069ce73d965fa16b392e2f18f0b29e363be533fdf209d0496b788ad92d2460660ec9f3754197dbc9b59bc20a9ddebe9a3621b7ab5ceaec07945eb7419cf414d8c9cccede8215c15aab55ca471350ea0a80dae8cf237078ac6aa304ba4d68937c8c9a20b491d0464e10beb1fa97e77602335d2430571f27c6923a59468220ab5cb82475efe060104c91e80dae4b91048f5df3c4cbe71015ea25406d7410ae15c99657bce247ad7539999d9c970f1bf4d55bec61a09acd2c208de80daeaf9ddccd59958855c45226563551825d26b0790518e6fe9ee608fded905d055de07ab5c66a597ce,
0x7598f4d9c662f7ac44b866b2137ca8b33fa081e827be3aba5ade23549183d3fbc997dbc359a0ab5ccff949cf859965f8bc6f896492a4df2af955b19e5b6973bbd9c45bf179a09e02f958303cffaeaf53f4fe5fa60ad66f26f00f503ccff1029622b23564b49183981d60cdd5065f75a3242dd2905c226e73018f19697b308c499607ab5c0f168cdaab6ad4045ea5e2b83073907a80d19e5b728ca5e4c1bce2026150f98b44f2ae390d2d1a031a487478d53126d35c7b9b5ec2db56514284b9b0ef22d14c11bae4c17f3cef20fae3a418b4808ed420b4680dae55d19519e5c974ddc88634eb654b96891fae45e968d01b5d39f0b32cbf159bcd2e3551cb6f918783413592eaf48c8304522dbc0276843c1ae47cb6528bce74b2dba033fca75babc4cc0e6ce4519e3c61052e6aabebe66d13e16cf6cd8255c7dd98748382d2dba6035eb41382dc00a557c,
0x302f122278824e19a7d50a9689a5d0189c2c25f333a3554b8785a34068cf419836f27b1e71016d97e96891bf00b8d06a788fd682de0e8b02a5fb45a297168d01a37d529617196dd6bace6103c6efbf110eaa5243e484a1cfada8f05ef2d1a79771932907a80dae9cf418ac6aa30d2a4d64ba0f220726a3cf9e36610d715c4457a527ce41a80dae6a349a65b489015e8e4d6b99fd2e1019342994845daa657cd82556ecbd5c40996d40793c5d6568d6846ddde58b07aa33700e8eb8e8b312e92eb63e2ef0c7b1c346846af683f0c0c19bdf320ccd68e483d5c720db45ba10e3666248971d17b69095b141a99fd2e10b39a141e4195c44be724317bd63c35c909293337e74c2a0d5ae9317975f3b2f204cb6a18c8c13584168c8e9e1b73a41f5cf25f95064f17ebb37b3941a9287727882475bf5968d01acb4ca7ccf2efae792ae2e34181ea6035eb327,
0x110c26406c2257aae94f3e76a50c55f34ec5642353f6f0a9746fc3c37b547bd26e12f96e363ab0e6f3881acb64b41ab05836f2ca130817fd584b6cbf66556ead174541a80daea152b25c696886132036114cb2bd6a2b8f9e10d06abe413ba0b01af5993e523d36a15418b452e6951e22080c724f5d8e1bd2933bd22be501b9c4057a4074c32b91b361ef01bdad72dd29bb48cf4f5223dd5c90963a80daeb3b7ea732b1aa8c34a93592edd82064f9705b1fa83222b6769086392b87ba452128356b89c7def04f55ef5c7496a78cef0c7b1c52644083e24ca4d251afcaaf60ce22109729018cba516bd0621321d17742f2d884577d27527c8c46f78649722d41a88948a528528c844846885484d77d2548c48b786213a49b5dd22921d5df21da2011ff9ef41a80daebe20d36b9194b93a06666977929f9016d9aaa5c9f1a7f03690865bec42308e7be56b9d1de2533,
0xd4dc9d033334b1bdc499eab996959114c6c90f5aa33fac7932cab3944e0b3a0c2c3d6abe0a32979413f388059c5852e6c3eb263ad51be5fa2cf42c28353d89759e5e8c446ef242943ebeb548d289438e7621161a2371614188a9eb2f921eb1f59bba53ad406d7498a668b0b51d44ac4a77cc2c3406d704c953e61826b087f34f17f1161ad7486a7aa0d406d72fd42a3970b024284ba9e6c34c1f69f787c1830c3ebbe179913cb83c65283350a54a8fcd7cad73ec98c8c135a768420d477252f9ce20419e5e8c4466e50ed4be520c6524565e50fd66a19ba0d4a325ce0f44aa668220d5ae4cb6a5f1e5e8c44bf6526730ebae0df2933c881e2e731904189174edbe55f0c1f2e22b4931cc9758350704e837406f484594d836f2a612673881ec4b6ebd892b2bc2e26d858568471459d3c48e4888fe2fa32e76e756a6af501b5c5634b,
0x8e762139aa8559fd816d635a09e187332d0b204a5cd0a207356b998092e4caaabc15a5caf799da65b239cf2a84e83a3e236e33b2f6b467353abb45983ba1e4cbfde1acc65ebacd1797115983df18e995b592e827658847ad55eeb652655fe6f91bf234a1c73b10f5aa857ad6b3fcf5aa3c66719e653d0af501b5ccfec0abdb6b2e1ad04f5e65a165f92e1cb10b3a9e685a7350b409aad7ff8679a3a7ac3168267a4ba443e208f7e324f1607c075a955e0afad4b25a29734aa20783935ea07ace6176c454e652651ff93cac3109cea5074677ad4e8e82767a3acd17122ff3a879d623fdbabba0b01af5993e5213da8b91ea158518d9acf8bd7d1af1e4bf586d3c7dabd33c1830f3191920aa4fe8265055d5eaeb3abd63e5c92793743c17db59f5aabdd6ac7cb88ad8ebe25ccf32c6eec46c430872d27ebd6a034e79a5548df7b952be575ae536329,
0x35994e984e6a39a64728ff2422f148d2871cec4273555aca08469a25e2ec9521d7a036b97b6d69956055c8277f9358e6a57a592d14baa159746078883b996c80e10d9649978e7dd2b7a0593c27c4e6a036bacea732b1aab9c8c13592e8c9f74e68597e2f1c03c1afa841cd5ae5573b9852164ca3e2f2ab167351088ebd7840e69cfca3fcc6fdf2469438e7621af525cbdb6b4cab2cb904e731cd4d1660e9222bcb98ebe325aa5af6b02d60b299ad4c242355e1d77f9ca5ad42a3af4d0ad0e3af32b7c8df549a27b21d7a036ba8558157b6d63597209ce665a165f90252e2f1f359d4f5a2950d399aac4cae20187974cf26b7dd1c875e9fe4ee04955d8164c663cd64b107881e552e42794f1f153339a87555c44a6f242772029dd5aeeb33fc4985198b856273345983915a598efca3c52e827995658847ad4e86733fce52d6a1539a8e69958f178a46943,
0x3ec49c2595a993b0ccdec57e6aa764338b169c44daceac6644cee43af4a883c322da399a2d25971a4d4e9cd47350a914e53c8f3efde43b196c56c66c5a67e67b361da64cce5895e95884e6ad7478d5aae263914d31a9e390ed19fb0d36213a036b85132ac0abdb6b1acb8f3f04efdf5b109b15b61d9c98a732b1cce72cc5ef4cb78738add11c440939ab5d4b34ae9735132d961e22080c84e80dae2b7e4532bda6aae7304edcaf0dcecde30bdef4e99667e4d7496f0e718178e61eec08aaf2f6bf2769cd432fd6af1cc426d1660ec757ab5d1e2738a999c678b1a5d701f41dc894969baa369f225aabaad2f501297905e443a4264274d427a6493576d06cadf244b406d715aab57b6261cb2f516351afd43bc42073b880d45f94b6533c76ec1119ceac59c88b990ed6b949d80e0b6a85045a1be4d96cf54b472da0bf4e3909d1ccd169269922bcb992da5eb063c57b58152e,
0x539d9d57e692dfadffa222d70151510ddd9246164499918d49a12a108d0918d6ba954a8e3bd8858948c6abaf1222da8f14397312a8bacfc1557b0445ad17103972488ad92cc0ea76b06a0c8c4484dbc8a6568d84d3e34112b329de4c1b4c3ce263ddab2b6d5ea85d85f2f96a96ab26da231e43f2995a361354e6654ac4635ae7b7197a7fa9d2fb6b35a3c4d1933b10ae478ccaa08cfe918d3ab916bfc838e68cf22da03116939d0e33ccce3cd2eb80fb29246304f5b5539509e9d5df64ae85722dad7193b01af5e52a8da6e855a7c894ad55b1317ab5180a87481c7bd7557446ddde3a1231a036b8e6827ad9f0542ae207a5bc932e856e53966aa39768a45b56b652854e6a3a200e675768b2ff49115cd3e5cc9664c13a18aea76b04c049b5fb612d9844b91e28233faca6c1a7e74c3e33c173573c5a705473116b45a488af2e64ba9dac1a8339a80dae8f13858e8719e666b80e,
0x2043e23c6aee5e754437992a8fa8de710140af991419972d59d4e7bf14e94c8c18998bb0aed326533406d712e9358c8a64a668291266b2c28af8b4a1ba1aad28d194ed78cc80859a64e18c233d299af193c471568d6969efc6a54a89893ecaf8b03dd9d8ea3478f9ce264fe347e3227f8d406d71149a5540a16fbdca93ec949d01b5cc0abda6b2e146c86d47a5d67539bc1fff121825d26b19045d9f75d3f003e29e2fe699afee3de51f54b367539958f7cf961628da036b8c55d06d66035eb18b94c892ee089ac9b603c8c4d247ffeed1147850a35707f605cea8d93ba8f7d175922d64a2f544c88f9a7d1dfa7b3973b1183c1501b5d8733f8a1bcd2e57bdd045d51e45aa2a253cc953eb224ce9ee955194a8e58ae2e328fa03138f3aa36a3df448b592a7a45db9c77c1254e50e58ae2e328da19416ca1c8cae223772b361397a66936d114c78ce21457271582,
0x241ca3c703029980f6fd0a3b2900907b7d986f3925da3a09e65de42e08482b39d774d678806b5c5628070c299a32174d86008c7526485c85e80dae2f12dfcc11380fbbd04f1ab67168d695de28fa28f991293299f186287cc5c9176993f1ab5c4d7e3050a757bcac6a3e185fa676dfec86fb649a0f0cf273ef1abc66809bee6fb4f36fd6ff2fd1c55a55971891ab2d90c7c6a7018275972e56491859126684284a3425fb406fb9b1ce2009826a54a523cb19dcf916cb968bf4bccb97c630f4f11c55a55a3a7bf1ab5ca9510f65f65589d2703772c8de4c3e8b9603cb968bccc5eed1326438943288a231d3755917ed6b8824bccb957bcac6a3e18792c91e1e7c5cb4c80831d32186179d018b9712321a2276b2557b51f106e9af5b51b2c1c2bb9c57a5cb57620b2e52f34ed4f164aee1ffa8f375489a8d1c738e0646604b274f7f11e31f13b92e5a54a04e52611919,
0x264e88486493c5bf411bec93da164672fca036b9ce581641d2ec493e40340d515560e331c04ed7f31775b780f1b5e4a6745de9f9d06419cc2b84c444a6fca9b3f9a76a788ef9201106cce9993393979a1177177a99f62ded98ce15d8dd8ed06d064ce33a80dae33b4b95ef64425267f9a49ad99bd8ad9c58b59d58cc8568563c59ddd366a4f2a78a74f0df285709a58445ab0953029ac51a42acef35242b4f0333ffe247be7caf9679542d9dbf200b1bb3ce7cc76c7acfa9e3336fea42b5f918aba0dacc06bd63101f42a4623fe4026930ae13424454f33bac91eea7d09578c43e4033278930a9e7bd201abb3deb83d3cfea91fdc22f4edbb8ddd24c8548069f453b6ee377613de9e54f1f7916f8d5828cf3338f0b1c56e40fab913312782a03609fe609fc6b94da87cc5e72476c488054556b4420f62157114e6971a99cb3055067287c7107d6ba3e5395ed4b98153e5c,
0x2d2b8caabb2d0b204e0ab0532f0925d50a9f1f2e0a80daeb3a9cde0fff890c12e9358caec10bea9a38057104f996a969824255ae14146d2ca428adb0ece57102629cde5c994acc23553e533d6597e302008e5afae027cd9bd9c59d59e59ed06506c79705406d73a0dacc06bd742a4880f1ffc1541b053e6937f59c5634e64712280dae3151820925d26bc10bb9a4c2432bfa8ae70ae6440fbe099ee0a80daefb8262a14f95742bca1d47c16916bd5cb4d1083db9c1077e54c5de89b4653808644c9e24c2a2288cf4ffd690952faaa54436b20bbb244a68f7082a36715ae735d17f311606b826d1933fa5fa58c01095ab914b63e4fe09ce4f9a715bb05406d75523c4d243a70452b8f716fe2519b193dc0869d8bd93d7bdd17f2c0d2fc60d44d646448ad71bd1f608e8802b57352b15c74384ae5360718b98998a8ed392fc7efadb1266f62b1778f1,
0x5a51c5177aafb4f31e322046077ab177ad727c8b7f38802628557735a85406d759d583bf328f64a95105df121869d3c3cf8f27cd45653eae207197974f326533d3174fd75f1c504a1181c5dfbe075c45f2f8e69b1b11a31ab697479471bb85e63d462b5d0cc84889138c98b8c135a5f840c56b952a22f7a7ce24f8e7105159439e59167ce32f2e7029a342e2ef40680fa73b3b002ded962eef8ad9fbe8d4a85715c403cb0ae9e6b6e094bb80aa8f6c96c54c5a2f64a95138e94b121e37f55054f3e70bbd6b97bd3e5f1ce2026143ad58f18d48b7a1c8b7d01b00090a05dfee0993054253e9e6d8aae86363ca1c2bacbca43de33a83780a4235ff5771b77796e465177ad72f7a7cdccf8e71004c50a50eaeeb663e24529f2960280dae229438d2aa478bfcbe3127b8b7da5da75527d969b84a80cc0abda6b2e60aa0d829fbfab62b31f12242142517b35f1a139f
]

private def stream5_1 : List Nat := [
0x91122357b3913a1173a853a0b01af58ef8f79cbae8a14bbd9f5413ae0c8c62862e40e9b0250acc9d5ae2508a2a21dff2cd532d27b4139ea8255acc0abda6ab04e6b2e1231204cfa9ce5a6ce98b3d34b92190224219e58254d99958848b0e67f14379d39c89c908bace99337798b4b99ecfaa10e7ae5ff8ec860a80dae780c26c5e25be02222aba9bafa8ecae20e825c9e64a7c0049f304a278ac3c24724501890ff304f82a1518a8360a7eb6bf8acc8a50e8441e79789498e7c686109a268e4150e9e608315673cbd60d39b03b288f1f659f60057f9c40992b86b3a9a27ac3baf8d1e7d49e60838a59e8e2db0afd6b93e4e0481efd3470146921d1e27e38930cb0eb0dd0a80d0960062842bff704c982a14f36c51c56c75975a51e51892d90c462ac1c5ddf15b51a9acb0aaee3522be86e2bf551fd92ffaa5447d93e7c4998d98597c5df9c4c753,
0x18fe987ac38b1f2d1ad2d3df5a8ad326c56b9f8d830312624f04f920a1b3016417d9c0c324848a5a54dc88e1aa42fcad71bd1f180b62a002c48f7de0302f16c50184976305a3d312b8986a15aea9d3e5330b7a7caf7ab0f3880284ff232be66b1138ca27ae8ab28bdb628ad323037e0917e65872cd95e0fcad71dcf7e5f6906e96e7269203e2221025f946f47c7be7cb0b4ca97b581552cd6653a6118ad73abbf0123c2c273a1999c67b4bae723a00e9496c556d5597aa96d400430a6e409e73294b5d15d5bf85fc1297457546ddde3a1bfaace990ece404b98bdbbf5608b09ce8755f32ad14138c2e21047672585530b04b0e5c23b2eb3ab06ac462afe3d322524969f6c7dcd36612d8a735d14138c3a0d9d4e77f501b5c56aad52d25f34d2f51cbe2660d44e22e31dbeebfb8060b65f9671fb1504053413216434db4fb51903e7d90,
0x1d93e20bbf78f5a67f5ab5c092a3990b008f384a87d51d91c35314171ebeb5019e808d86090a2e4e423b3925253047ec13533c1ec1d11e97772e71e3009ceaada40c3067d28b8bc8aa492fb8989279c4d90278a9b83ec5182501b5d04e9c049e9cc5ef96bb93908ec47fc12b7042f4a171a20abc08d171029222bcb992eb07acffab91e2c32da7566b9406185ce454ed4f982c2feb01f55c4c2b9406d761c823c8653d9aa7e985f8606f334ca2468d7e33e318158b7cbc7806d7982255bb04af9d4ca94d318f79ac8a7c8a379006025f6647e542fc2eabaa257cf91406d739ac13ae311fc301322017db74b73bc992d92cab883906061049b536b8b94068f828743e3182f49b095f914cfc8aa83827a9deb478b0cb69d59f5ab5c30fcad38f8de6c180d4312fb9e1d6221ef9788c3ad5c8a678f768ffbaab4f0e14379a78980b25cc641653,
0x5ec6631b4f58f20a81219cc6d3bc9c0951e4ef86704a030221d54349045ebd8d763d17b59e4c341a417920a97afad5e411aee255d29ba4e4f1add88fd8a3e4c0d2a7c9478b17973651e32d1ae7ce3931f2c78e8aeaa12c99a0a87a574d7564ce3ea58f59b72542a3d368bdacf04b0e14379a093c61eb0bbcbd0389a282aaa2703e601eb1aea9dd7493a0853c7623e47cf5ab5d1e9b567a77a65a788f5c3cc1bd6a036ba83cb1ccc5ea085ebd937d3d57bf891ee45e4c1b5e1c1eb60159b0c1d9bad1470c744c682539163c8998537d9a860c86b890a5c95aea4f3e3c9975c55aaec63f5a938b8a4f3f33e44dc30c25a94f2280dae4ef5eb2747805c8eb57812e52929e20fb132248a3e129bab880a5caa7ccd027b04ac19d95ea8a353720bc933c79c45ff9631e51e31c34251256b9381f5917bfacc0311f292421c34f178f07d22,
0x7111070ed86983c9f3030cb73154a3fcd14a1973c6fa8aeedba714d7423f9406d712a963a7af713efe04443b0d466eb37b6ef6f1fe5018984bdc81c652b0c1723387601b3870e9cff94bd7d637988a8d47f23c4e31b37ab624efd1278c7c9f250cb9eee511f8ff2a1e54a26cfd7455888f1bd904f107d3298a3e11dfa8aee918d9cdead161c58f04a3c3793c7a0e42653146d2fd934defcd3f673509b29bd579624f10e41ba7883e994c51f08efd296c2ed3d33e410e8aa0968a4789e38703e994c51f0bb23bfdface365b61e9a72bcccdcdea88f4efd8b209e31f359e7c9432e778945776dc9ba6ce6bb5baf2f01e6ca3fa41241a3c487c4543ca93c590a9ab7ef3e75a904cfed1692b792c60ec96c7560f59e4dd0f05f6d6682a4ef43b21d6acd4ddeb511af413c7d10f2a47eb90aacf4f1303b0bf475ab5d2d682622a3510ce0858e5e,
0x2619f23e457eac2d7d5901064ec329dc33014146a1bdfc4e2b888a1ceea034979f8bbe860f989dff95aee4111f201499cfc57c56418266a6f549793e9f8860f22a3360c7440961ccfe286f3bc9ed570b8389a3c1406d72088ae5acde2f5edc8622a35096a636473d4dcd1eacf8bd50326f26133132700e1d099ef28317231e1c3b00bcb8f488c74675e31e31ab1682a036bbf9988f1dc507675abc96aa53c8831e4501b5cac3298a3e12949df9dcae223e12cc4a9912eceea036ba084a5cf4fcccf15193df64d03ba9ebde4cf998ac8418c4de7ce3b1e5641a9b09e3b73b76b75ab2b5c4dff832133b739f1ddf3efe173e6020ee943bb944f11aeeddfcad738ef333e4f54ef4fa1fceef470abced16cf4f4da34e6f93633ba8ca5867976eb37b6ef6f13baa0c6335e2cfa80dae8a5261786e766f62b1c9774cbbc8509c8317234e35f5,
0x1b1bcbff2b8e8838217d354d213cb9908bdd498d67afafa3f92d3c74aaff2a3749f69443079064f2d359f6f2a7dbd4c0a385def688f9b0bcd21f225e7b60145dea22608624cf14f4f8e67386383189b66f361671179ad716c0c78a72a271c57262d27937fe0c86fe2ef500b2be7c2dab5dc73c49ca274cb1c0657a012c399fc50de664e98ab959f17a389ff6f5521b98c125bd804965c60eecf00b1ca87181fa0fc4304be668d64c425f6f860c125373b15cd8e0280d3096b12141d8eebd6388f89864e8f9d88495486e630bd7b4c0be98501b5d809b5ca23c9d5569a6711aebb397ac1b9f00426e6e749f47b1130425c7e68a3e10e15193dde499ed01e09103c768654c9b7b04ae2ae4b207a4786c63b312501b5d44b432872f7938eed889bf00b8e10b7afa9823e6b3cf928f1635051d797363678b8e3ec05418de4c1a3d750acf8bde016faa51,
0x289fcaa437219f19303f9a19b9a13dd142422b96bfe57cec775eb57a90f912f00a4f3a2f69b19a993d79892b5d14a2ee4debce70b1e744dfba2990644c3177a6051d4427825db7713d406177fe447b90ded36b9139a5c5fe90f84447f00b12f3da58a3b3c4be2cb13d1ca70ffca889a3d69b69f6a135d367dc0bfd16cf1418ff09d1e17fa43e1144bc52c56c30af8cdd126bebfcaa4f7af17b96717fa036b89bff9487c228978a59d92c55f13232078bea70e6a6328bd261fe501b5dfc2f193f02fe4b2f0674b4b2d2ce6c6f2ffcae3a085866b56b96bb36f37fdb8cea036bab3c62683538d3d7fe440aa9e59c3f51e5d4e54d27d0c117fafe0c48bf8bdcb3cb4b2cf2e6c7fcad745ed678258733f8a1bcc9bd7d572866a5939867e98ebde64155787955189ad70258733f8a1bce94531570c9c724c6b3d7d53fda82aabde2ff56f7f05ee5a659d96,
0xe93d79bac509f3b05dbfca036b99fc50de62e26f48225a7242a309e08b28b4f083055e4e94bcbd71ce9de9c62196385cb4960d86e24381903d59f2e70fbbe6d8b3521406b793be469647395eb108e253cf1cb777d2f2ef27a690a0317bf09c29ef2cb7aa83cd21256b9042468b891622a3512d6e8a244793796c2fffc54d3f160189b1c3b786e969b61f0887651662bd15d7d6c617de7a5e50fd05406d75bc4df73265a5a8e0f58c8b8d837fe442059c3a9c906404150cc6dbd433b17b59f6f27fd25bd463664e5e19dad70c4c5ed67937dbc9fe641e9467463933b7a981477f3f94ec775eb0bb9f22945fe89d1e31ba256b89be89fcb9932c84387c22897895525fe5018bce3664fc18d9c46ff59fa2db93fef21ca2501b5c65ebde99652a394427eaabac1b60190f59315e55cc84be6e327323077110c8ce42a4c53271c8bdacfa214f74ff3f5,
0xa43e452c4ac7c9ba9c3acace616fd65e80e1f30ab5c4e8f516b8e9997bcbd4bee2306de43d66313166c291371729020fbc055de052c7a9f90c307712e02885214ad71a44de875534eb19836f28df1eb1c203f41997bd703aabe750719d3a80dae83119f2f2f5d8c57a661e2f7a707557cdc64d962c4656356b8729132c98ec6b1aa8b4dceb3c67eb624c56954e0be928c58d19646ca3c3e71c98fab7d63ec6a8bdacf55b55fa3449b50e1cf64782fb519b23761836f21c8b9b782312d3a80daedbbf9487c2bdb7a29478665eb642f7a70dd5925f361762b5c9eae3a6634a80ce17b748c57666fe501b5ce46248cbbc9834707ac9863242be283b3ac782bd7a75ddd82f38e9769e3a5ab37b39fc19c6d14e05214f12b1211e277f1124854611651693a54857f3311466527a7c25c57999bff2b12fe4519949e9f09715e666ffca89b07d,
0x6f919529b4451924aba80dae171c46e7e66447c9f37c502ae2a333fe150d2b67a62ea4e3524955d5ae172f78d4adcc88f933fdf4bc9e9bbc8ba9380961ccfe286f3171e9f3224da914711eae19588b223966377d2f22ea1e4a6a83ab95d559f17b38a3523469c65a163871959d2e74e7bf6f870cf27b259f664dec5bb32b5cbde996b745c9c3c348c86a680c9cd3812925e398257cf98d41e9a488fa316019648cefa182a1fe61a3a036bb81a7141d8bd65e4b538be15471d3317af11836f22618c3d68aa846b362d3c0aeb69d5aee01a44dfa721d541a360dbc898630f58d4c66e895758746aeaaf122f702ab3d86cedd864653ce357517233e902105eaa91a9a8599683119f2f2f5ec4c21a3e78223e62c4d94f8f2e347470e328b55f1df73d5ae1ca44cb1a18b13657971a3a036bab3c9bce1c6568ea9ad40c196d277f30d0d7f24622,
0xd079236b5146653d9709a0efdbe6d86ca3674bd7988878a3e12099ffb45b1be4d8c6a686846a730653147c23d34e57999b8d0d01b5c3529c1a74cb1e22070af46a6b8e3d38a307d7afe95069f290dd4bb5283535ae4e07c996c023863d74e684eb13670d98d3acb8d3d2f5e60ca628f847a75e6b83371a1a036b9bcc9bc5c5efc192295e0f9be2551a185996969639be68c352d12e6792a70ba8d8ce1c218ea6f9a3529b44b99f7c108d4d01b5dcf5bc4aa34329a3899699e9ca3304d4c8f4aca8d0d01b5c4aabe26751ab3cdcce1d11cf501b5c5eb7a5349547132d33dc6a3060b00aa38e18f4cf16dc68680cbd7b1277edc2e6642ccb1e5f98e21a1571b19c3cb4c7c9f05d5aeacfe78729132c684686b5cf1441f1cc029c1c34cb9487ac80d62478376eba8c2cca036b999230bab9c68d5c6ba9bf4f0ba80dae9648d61a70e5af1f27c1a3a,
0x72e83ac8862c56ca391ba6a5692dd473ab23690c38c6a41db2ba0f0a6e68860dbca2e47140612391f308e5357125eb4f360d6971c3508e18c4c1eb3c769f23f8634d8ecb31dbf40fd5ae172a189a8a2137a40fcc03c01c35ebb67585d45e327e0c6e294237c23198cbcab6ab88c78d89d7f02b5cbd69df736897bd32c7ad8356276e3e95153c4069f53e8c18dda22db28d2867485091c8d836f22618c3d6387ed39d833b1b6107ea036b8fc5e3225a98dc52dcc47046f940d5f4712f2a8a7ea036b89bd3bd7af45733fccecbdeaf296a903f2dc9f1e4422cb223f5230a428b4a4280dae487005cc1b79130c61eb6010c13c1b669c50762f59792d7e08aa8462ca2d274a2ea563c4903b4b6501b5d0622ed38a0bd65e4b538aa4d102ea1713a3c3430b32c35236b988a3329ecb85bf1dfd9d6c3631750d983ebd7b247ca46f9895,
0x504a178e24b5ffbe1b4bc983470c61eb26228ea09e3c73e4909f4854549c9b2da501b5cc04c53351ca2160d4a13a3dd24b53278a9542e001295ae3187ad284dea8d42be8ce84252b5c4f1e09f37d7742b965a7ada2a5280dae2117a78a8626a2887118d9378445e990cc6294dff7db74bcaa290ab5dc73c454a219ca91b2821ff8184df988f194cf2bf06436f06501b5c7e5431351442118d9c496b17af537311d0da98b66b62b3cd16dd773069307ad5cd105e5e30c855ae065cc996421c3e1144ac4ba9290ab5d0de3226f19d4c5081ca2160d260f598c76e0ca063c498b442387ea174dae511ee437b139a5e5257ad3562ffac7e1c194c51b4df09a7ed844a77ed42fa66ce6ba7ca44a6d2585da3662ea036ba8b4cdcc2f5b6279b06e24384c1eb6a323f2071d8e66d9406e20f0dcce235df3351903db16e1c316b173,
0x329e397c608489294f5f983e5244bcf6852a28ed1f855ae26f08bc9835574c61eb26300ea282de261da196e21c356b36bde1408ad7418f0928a8d4311804fc553780387b1040c9e5d504c6e936e1734f515508a0865a5a4e1cf91f2115ae3b89bee64cb1eb17d58938775d0846156b18308a1e22080c5f68c9d316b3ce1d103c2033ba929c22f7e0c914af1be3e73cbe32d2cb3cbb1dc2a036bb623bb842aa9ea9bfb770ab8ee13303e53bfe40be1501b5c4ba98a382e664fc2af3335e15567c5ed06a7b8b9d6b8ee1556593d45ac223e77c7c5f1833191b19dd470f670ca9cd81c70e2cc5aeb8e3b9981f29dff2059dd498a3877193f0abcccd4eeaacf8bd4f7db880c7870f670ca9cdda470d67ceea036ba618ca19a256e21cbde775a38c98e1e32d1aa56e4074898a4ca9c5956f8bec7cb1e94a036b98148a3885a757cec,
0x346db88054d3389b9f7c7c28120c44c21f4a085a6e5cda7c76965a23363182a280dae2d88411d62857cec5447b504ea253892d589ff7c0effb262967910c4ee4f0b630e0fa9f1c2845418c4d9b583e98ba4657a8ad7137ae350a860119de0567a62c6daa7b06c18aa280daeee2e13e3bf335629627625621857295ec99e7271875c501b5c5e321c496b14bff7c37c7cec8b15c64427cc1a630f59305cd3ea4c5335625af3621327857acfec9db45f461e80dae98632866895b8872629fb9fdaf7907c170cf31c328b1acf8b99591c3875417920ec93bae280ca2eb8b033277c86559f17b0e71732b2b5ab07c92e280d063ccbc983480c61eb263008b9f70554b2c8b7d0ae4fb14a8aa8472464190594a6e4d511e0856746450eca25b6ee56b966d7bfe08aa8462d22e74104e8f512b1128f11dc114c4d42a0c6d89406d70dc2aa9be5ebb71dd414,
0xa5354654250a7a7e6448ad7b26804501ab3e3d17b882612f29a9042e68b881cb924456c97800812560f414c82a03569983fa2867938e55c1f8bc226d0e7675eb4ef7852c7e918994c785f238a6160dbc9b8c70c9838dc288312a47adb180a9892c96eeca6a8058e354324b8a0c19a32f96215917dd0d0c27da1ab5c9debd7a243992541fa9f88f19617d861ec957b53dea8439d36656675456b820c1eb2de4c99f6259298be5b8c305b8580499622fa14062854ed7cec91ba539a32f9303c399fc50c42b84564efcc12346b8c608f988b2fb36300c902280d2d62e089b5ed11f727212745fb4bb69aa3a1d62857c64e7119ab6ae33a4db313edb62ead72e084f1418fbc370aac4e97af42837a15c77bc1f29ca9a797d0ff8dcfdea327f7abcccd7dead7516e31b86baece5ea44df1b9af883e90a98148a3b0e67f14379bc42f2b944f48b8a,
0x27898a8ca4d9d7c6a8c8b8e969e8501b5cbda4df88db8bc64fc26fa71933d67bc1f0d74cea7ba5462e94789cf5f9807da2d3e50898a80dae4c75ed26f43aa97619f2f0cb624c14f1638c09cacfaa94ddc48b8c787ced46847d52ac030ce95418c4de8812c399fc50de779551ae0e264fe2ed895dab5cabb062625ed2c727198be2f5e218aaa916233f59e5e4f1315091c8de208a2d94dd208567401f7309e2a6a0831661ebc1f63c7caaba1308ae9379f41591e3298a3aa33d35f5529f450c7ca4228a58954bb3274aa5a610fb2363dfacef45124d73b437cd7c9b2b225a6294f943501b5cbda4df889432f190f84b3d0ad70413a3c65314755754658e662f52fb889f2c1a383d7b32cdf4ab5d19abda4df5419f9432f1f13c6295901142472356465de438a608e903ee613c54d5885ed7939433e74a80dae8a3329,
0x15ae26f4c75ed7c1d3e02ee9824cff8981f0a956867a6730ef14b398069cc70d4d444a68f13a92549d7af31152a530967c2e7bb9446ce455ae04b0e67f14379937a63ae3e0e8bd6a53f883189bbc8fcc72a8d3254d4444ea49527943548f8a53096455ae8cd4c77c1d14a48a94c623f703c5062451e27250eee0a036b89bd31d7b76e22b274a8bcd7691445b245432d65917b530762660aab2cc70b5c19c7c9f2c9559e31341a50632661c3b2dd2a036b89bd5357c7a04559e312efa5b341a506a72890199d215522ad74c2866896a8873709cbde9824de9ce97a064c770141836f27b51eba870501b5ccb0f05f4b8c754f9c995a8b2a847c50a83116f7b5f4545ed67f02fa8c49c3c49bda8f0f6782953557581d7c4d9e190f11567b8ccabbcdcae8f0c49d35b2d0f3d2a605228e3f17a787ea08312b1e2e947ba19807d,
0x297da8bda67a4feb2f3183cb7cb0b03938cb8cb4c3d91501bf923385b79f3210f62648aedbe6cea334539a67da2ef9a94eec33523ccad7260941990bdf86a34099e29d04de37c7cacf94daab0878b9e65b8280daee08915351baf7a65a63cec411ea01885327cc2cc7f114c0b6155d61719a3068f59311055e486b8860d19cd2a885106881e6957311c506a6a036bb8088b6e829a3c4ea25a49d6141988d3b25f56516603ed60de4c1a6d7670f59315ce4878e26e70a2ee63a4b267f5467c727969e0ae91dd5467a6cca3fbe146bd0a03764ca23c44560a69d9c6032131d9274a80dae893764259d1000961ccfe286f3343273e265a6399fbd7cb390190b8ce17fe34aa3981ce005f5aa3315e478e40b4278a94f862a03152887683949ff38c9a6b43030c62ad71d10078e9970ee54e710164f3aa0c626e2a54ff300fb126987ac,
0x3995ae7a726f5ede616c7ee02022e1270c564bc9835e21eb439b950b256bb6ed60cac8873718ea80f1961d517d8d52658f96564a2834c1226a340bd30663c4455ae8bdacf2226f4e2649052132de541a8176b4755f1932d066c710501b6e6a52fc49a6493f99e8e799644e2a0299f2c2a9ac0e3cdf4b4c3cdda8a0d305a85e8a722a83189bb0bc82aede4c1af6b5470cadc1eb2618d501abe0abb7027398457930690130c64c9285fc351a1892e4a1d57724bccadba72d6379a011708c432a332c6cac921d4311502524abd68731c9bb630f2236355911f56fac7d1ab5cd4a5f8932856188291644ca62a229188a80dae35d4df38acf7ccd427fd65206c445ac859961a3612b88abb07a7aca893a5f618ca66e192ca74c8ab5d17b59e4de99241484cb79506b91edc81cc2279b54f59430cf799406893,
0x37c7c7af1c32513921982834dcd49f885b1c29156ba4dde9c9bd7b5f09825066440fc11732b3e605ebc9834707ac9863264a28d51c9186e65418b30bd541b793068f5930c63a742345516522ae6567d55f05e4c1a383d64c319325146a8e48c373280dae8319cb6ee91aea6fd51d9ef050258733f8a1bce83629d72f289b1c3f34c9aa3e655923c4ee616c7e213c4943bac9406d770730897bd32d2d4ad7cca4ebd755798329aa3b3d3d33cbb2686f9363085fa58c1a9ae3d663130e656e5b6e651127080bd0b6aba0fa455aee22236e6c8bd6cf6d14d8da1be6ed441793068e0f598c4c28568228ae4c3210cab4f85ead7391eb1bcf8888db9b22f5b3db45363686f920a036b8a0d49d7ada155798413329aa33d3658f255d4df961156ba97e28debf307ca45eb2ab2ad4e705418c4dab09d79306a9f8928b47ae24ea8dc76a066,
0x156a70f9511e4e4d51e3c2994c55d53b379e1b38b3bb3adcab5c38506d1710292c0346bccd2fb50aac7280daeb9447ded361639093a2fcc9d7ad315a5ea8e24c71a6c8fda7c768f59eb50a1c5eaa5e370e56f9834983d673240ed4a24c61aec7aa89f986c7bead759eb50a96a1c4556422b68b881cb9258012111419a346983c25981c8bc7c98222cbfd69242f9601361a56baa74c1eb2e39531cc0d394bf4d655b52a454f27596692695ae96b34b2448a9a8de765ef4cb4c7a011c8f13a214c9f30b31fc44c1aa7e630f5d3cf0b02b3abc90d71233d92b9906344e81e444542facb732ac9d0e64789d492507bebc9834bc4c3187ad15508c5945a4e96c95ae3a449c25a014fc84d7bd8ade0c5a43ac665ea8312267fe0a253b8bdd91e98beb05a2078d13546962d3343ab58849cab2efaa0c5c8d49e7168b78382b5d4be7489384b9373274cb33f,
0x280c7c7c56d09671315b16b19d210ea9fd1cd25418a236eb9200e318d692b5d1127ca42ab
]

private def stream5 : List Nat :=
  (List.flatten [stream5_0, stream5_1]).map (decodeChunk 11 256)

private def exportData5 : List (Nat × Nat × Nat) := [
(1441,0x802408100000000,0x18),
(1442,0x5000500018414400,0xe),
(1144,0xa00409106029104,0x1000),
(228,0x8900000000000140,0x10),
(563,0x8610a6420042000000,0x0),
(268,0x2121a810100,0x26),
(252,0x10000020e00000007,0x87),
(204,0x40012021430043000000,0x0),
(248,0x200000000000000000162000000c010001,0xa3),
(271,0x42101a200000,0xd),
(327,0xa00000000000570,0x20),
(350,0x400000000000000000003801400108830000,0x48d),
(424,0x460082040000,0x30),
(291,0x6201408182050041,0x805),
(324,0x8a80000802030140,0x244),
(185,0x80020000418000000000,0x18),
(430,0x80410000600100000000,0x30),
(532,0xf200718092005080,0x7),
(193,0x360200004080,0x3b),
(90,0x90044401,0x7),
(20,0x220568092060000,0x4a0),
(110,0xf2017480920054a0,0x231a),
(19,0x900400004401,0x7),
(181,0x740000004080,0xd),
(274,0x220164010c014080,0x445),
(280,0x220164010c014080,0x445),
(371,0x40014c0d200d2001280,0x7),
(284,0x40000000000000000000500116018e054511,0x64029),
(437,0x20116010c010141,0xa89),
(448,0x720120010c010001,0x583),
(457,0x400000000000000000004201e6010e054405,0x75035),
(312,0x80000000000000000680000166010e044007,0x28811),
(469,0x40000000000000000000720166018e054485,0x32406d),
(489,0x400000000000000000004001e60106030000,0x1281),
(173,0x40000000000000000000220144018e0141c1,0x14025),
(456,0x700124028d8c0505,0x20069),
(492,0x6000660066004000,0x400),
(276,0x400000000040000000000000000000400000000000000000000001000000010000,0x1c),
(250,0x220130018c014180,0x809),
(428,0x28000000028400000000,0x18),
(477,0x1000b2048a808094,0x804),
(245,0x40000000000000000400220126018e010401,0xd407),
(14,0x4000000000000000000040000000004000000000000000000022010001820141c1,0x7425),
(201,0x2600242241004100,0x100),
(233,0x3000300000000090,0x3),
(257,0x9000ee0086080000,0x1c1),
(10,0x3e293c878c4141a1,0x1228467),
(115,0x440100004100,0xc),
(168,0x8003000000000140,0x1c),
(267,0x1a0140008642d101,0x6865),
(258,0x100000000000000000000000000000000040000000000000005,0xf),
(281,0x400000000000000000000000000000400000000000000000000000500108010000,0x62),
(282,0xd60030018e000001,0xc01),
(290,0x400000000000000000000000000000000000000000000000004681400106010000,0x401),
(347,0xa80528012000000,0x100),
(364,0xa400900500006000,0x40),
(359,0x8600000006820000,0x40),
(408,0x44014100,0xc),
(420,0x8200000006824100,0x80),
(256,0x200a000000008080,0x3),
(221,0x28090051e800000,0x18),
(161,0x8e0030018e000001,0x1),
(175,0x960090018e014101,0x3009),
(178,0x9200b0058e000001,0x1),
(91,0x401900500004100,0xc0),
(202,0x900082000101,0x5),
(234,0x10000000000000000000000000000008401d08100000000,0x140),
(263,0x8601900186014101,0x1409),
(273,0x400000000000000080000000000000000000000000000000004201600182050041,0x3005),
(269,0x4000000000000000008001802100000000,0x20),
(275,0x4010c0006010101,0x185),
(230,0x200860086004100,0x0),
(277,0x8285828082010001,0x53),
(328,0x401540206014101,0xe09),
(376,0x28441c00000,0x49),
(369,0x2814481104100000000,0x260),
(315,0xa08000008080,0x17),
(262,0x405300100004050,0x180),
(249,0x8e01a206c3814101,0x32019),
(255,0x20100008e01e203c3c14301,0x598875),
(65,0x203000086006000d9414180,0xa019),
(93,0x8601060286014101,0x1509),
(45,0x9601110182010101,0x505),
(50,0x400000000000000000000000000000000000000000000000008602400106010140,0xc84),
(54,0x8883620180048014,0xc40),
(85,0x20046400640090040000,0x0),
(21,0x1000000000000000000000401048104810001,0x281),
(32,0x8402e40000000000,0x4c),
(73,0x8401e40000000140,0x170),
(87,0x100000000000000000000000000000000000100048040000,0x16),
(39,0xd08102810000,0xe4),
(1,0x4000000000400000000040000000004000000000000000000000000000800001c1,0x1e5),
(3,0x8002200008d00c2,0x1cc),
(38,0x340000004080,0xd),
(58,0x8040000600100000000,0x18),
(60,0x9000140600101046000,0x480),
(74,0x1000904600109040000,0x0),
(76,0x100700070000c202100,0x803),
(15,0x201010c03010600,0x104),
(34,0x160000000100,0xf),
(101,0x4401900100000000,0x30),
(108,0x4400900400000440,0x60),
(155,0x400190010c000442,0x200),
(135,0x1e000100,0x17),
(33,0x30416060c000612,0x2200),
(105,0x30496068e000782,0x21006),
(174,0x460406024700,0x291),
(27,0x201000002010000,0xf),
(172,0x800180010021,0x3),
(183,0x1200000008010500,0x35),
(188,0x3101120109040050,0x40),
(132,0x301801100002422,0x300),
(186,0x420000604200,0xc),
(55,0x100000000000000000000000000000000201010d00010400,0x1c6),
(137,0x10c05010000,0x5),
(190,0x140008414700,0x1b1),
(37,0x101000000000103,0x1d),
(79,0x3000000006412400,0x5c),
(111,0x9401000000000012,0x3c),
(124,0x60100000c000503,0x45),
(206,0x4509000009080440,0x120),
(152,0x160000000100,0xf),
(12,0x62011001828d0443,0x40d1),
(214,0x4184000001c00000,0x1),
(210,0x400000000000000000000381b2018b010101,0x10507),
(98,0x201010c0c000503,0x205),
(162,0x600000000120e0000,0x0),
(134,0x8000000000000000000000000000000000430392019b0e05c7,0x1191035),
(99,0x2028000002480000,0x6),
(149,0x8140000000000442,0x30),
(189,0xa080000000008080,0x17),
(83,0x320110019c040100,0x215),
(158,0xa200000008080440,0x70),
(67,0x401010c0000,0x18),
(184,0x41800900520109000000,0x10),
(68,0x5000401884040442,0x410),
(94,0x13011000050c4440,0x544),
(4,0x4000000000000000000000000000004000000000000000000000008400800147c3,0x3599),
(64,0x5280000042810001,0xa1),
(78,0x301d004468106e1,0xa009),
(82,0x1000000042810421,0x81),
(7,0x4000000000400000000000000000004000000000000000000000008400800007c3,0x1d19),
(71,0x4000000000000000000000000000000000000000000000000062014001ca050541,0x14115),
(36,0x1300900100000103,0x45),
(5,0x2321d00188000480,0xc61),
(62,0x148008010400,0x2a),
(30,0xc0100000602,0x28),
(43,0x1082e01090c0442,0x500),
(17,0x82006e01090d05c3,0x45059),
(35,0x400000000000000000000000000000000000000000000000008108600101050442,0x1a08),
(8,0x4000000000000000000082004683090d0743,0xc1049),
(2,0x8080000000008080,0xf),
(0,0x4000000000000000000000000000004000000000000000000000008400880107c3,0x3099),
(6,0x4000000000400000000000000000004000000000000000000000008400880007c3,0x3819),
(11,0x800000000000000000000000000000000000046c0100000440,0x180),
(16,0x800400000184a482,0x212),
(18,0x4000000000000000000000000000000000000000000000000000008600880007c3,0x1099),
(9,0x16248c050502,0x46a),
(13,0xc6a58e2f0743,0x283449)
]
private def exports5 : List (Nat × (Nat × Nat)) :=
  exportData5.map fun (i, bits, signs) => (i, decodeClause 263 bits signs)

private def stream6_0 : List Nat := [
0x54a74f5f075b4bb8217fe2a10a55562b3a478efa93a928cd8d38d0fc4777459729eb7a3667569e6772fc74fc04bbe12e2ab304aa6a304036254a74f4964991c35335351831854173a7aa4370e9cb2e935db9745bd5450853ad45d48e0af25b3675973a459f12d19475413e965f0a2c6c259185711ee0a92c20d337b75a6105e442c06607d37a93bb4c56773f8de8633ca20aa6d409f7800c436f3f8260760ba8d7bbdbb7065b82a10255281a8262d2593165dd81d82ceed5755ce3ddb0ef90ef40d9c6c66fcf64f5470cfe2773bba4b3b0cbad2a9ddd4186ca9a7774727749ca5d692d4ab2fb2335068033b46b3bb9da99ceee84159482c559981443bb3bba4d73c59da5d535646692d526a706cec002e354d597a955994c559d919a114c5a10761444b12952a58b745654ad176d4983ea00b96a4ea0bd1bfb8de3747b597fa95a7a99472e3a93a9577d779e07a9,
0x9e7476a66a7a6ff74393d394ce9ea5d87996b6e1f5c57dfcfac0b1a6b2db2fb30a9ed0852a9a4acf506d2f36291e3bea4b45a6d6f90d08d3bdba9ea99d2584091dd1b33de977a26b0fb10c798964b66c66bda5e5f528c4e6529e7496b5a91ce9fe24f36a7d25155cefa49fa95bd05abf1d79d3d25843e24d3b793cd12cbcd537cdc0533a7137fba1c9e9c9e74f7ef534961024722193bb5a6ea41ab30facb9070425c1594cbad917ad8d39cd8ad1ace4b4b163c9491b3089a69bd21e1959c9e9ca67460221a414f337fba69cb7a72730eeb72970187d593ce9efdeddd856461efea10406531b0f0a653ce911cb965294f1b11b34e74d3a10a55565223ee37d34d59db5cc18c787f33b0bf0a478efbe4a4b45bf1525a62412163e8a2d9799d3b53e84a2ae77d24f913b78eef527635fa8f4e9e9e1ceee8c4d65294c3aa1eddd84e9ceed9056f653d8fc6cd59cee5fbe25598251820,
0x9133131e30f945fa135d528910a42d1ab6d31356991e0a778337676da92c5e6386b224d6db187fd1a84a3a950eab9d8d224ebda6db6acf9f6cd0535d63da6d634a55a1e11dc6676515ba49ae92d34adb187fd1a84a249eae1c3aa34a4b25373253dbed5b46cdd85f3d2263cdb525840a64e9f514a2f4ea6247b5888691e93f5cfce3873755b8205d88f36df25cb146a128d0eba599cbf416a60c52a8cd59d39cee1b16d9025035004ce33a92c204d649ec462522dc13ac8c4fe8d4a1d53d0c174b5714d71c33b97e77b1c3a9897d171b45bd72c8c4fe8d4a1d53d0c174b4e54d75fb5d420ec291ee4ae97420f12e960c7d7626b894c8bedc0922f670f3e3a45eba841bb72845f6879245f5e8bce9b6624e9e92c74ea654d2f12f39897badef329ea99d23d23805334e26ff74393d38a6692c2048ee8d99ef5137823c4db25a41362532533528ad42225353da,
0x1e9a65857d21d35d5c5a6d2247a548c5a550cc61fb4351e9ac185a53c45a692c20db523a06cc4fc4dd2a9a5e3c08b6a50f2fd4d717aace9aa91f373e08ef9eca4a6cb45adb5298c044356e049dd4a44e1e5fa0a5d8dacd65a7195b74d7d1d6cb94ba56493b5f17c545e681a93add36f6a4bf1d7a6bbdba06d7d22c61f292ca53d5b46ce4bdba6927470f5230f5f9649aa93b46f38fb2445c0f6693b496108df5652ad21e1d275356de8b2c870cc3d03692cdb298bcd534bc66262cf75bc3869e74765328026fe72774d39b6a7617b77a978585b70bb60b194aefaeea00d258429565f5356a0da5f7136278a99e91eecb1ee044d78fe914cd25a515a84449e3874966dade1c3300b0bcd534bc6711626b69ba55489331a1d7b79bb3936daaa0d355224cc77143af6e78a4d7444290b34a4d638731356991e0a7771f7671c3a2f31c31c3a4b52a9a49aaa9adaeb2761991,
0x19dd9e5b6a4b086a2955b654d97da8369748f786a294c607a3a5b99122bc62adbd0b6d42080fa260248eaa6e836244bb0d2ca43cd9ea292c20b47c6a2f27935b36755b79df2cf987a55a1a627f0aca4650ed5eddd84b2d23d7efcd1e98b25123a92c20db11df82312c965b65dfc525841b6793fc11d422c92472cd327c218472444a2ab33172cebf679277697eed2475084af99c59f143b59733c534a592f6d2e90a913363388f65155e2d38296edb54c8bb4bb099899d476a78bb88a52b3a678d9adfca4d0d42105f14a5d6d8e9f51431814d942212471e99899baac5d3c0b249da19945a1d6a18c45748eac878ce74bd45244a42bb0a51a6ced4c6a4b080f4ac8c3da9f424996b251a1d223188fe91d590f1b1d2cce4e57d11e9a35d48976131a8ba5c6c7a691d589aaadaaaedf725ff6517106cf9674f9187f48047fca5d09f803d3546a90a3d2aaf063f6,
0x3df9999e4bb1cb3ac6ac7fc545e6605322caa9bb08e5186515f44c3d6531bf1523afc9aa4734674dda6bd2afc542030ae3bba471e948f761239239a48969b7614d73bba9778b528a2ca99ee2f39892f5a107918fa3fee64e1120095460fe23f2f57935b36752c99732cf08364c4c99ffd7eee6a1082f917766a291c7a5acd23dd848e6624bd752915224e54d7052656b22f5aa55a447dc6f9dbe31f167232b5917ad37db7cb85aa9959d9cd6672239a5643da90f4d25843504b3312db11c8f49c9d40a20c16a47c20451c26e5de657d2d4554094bd258408e69565f5535a5ea0de091e473420a630244a42923bb3e326e9c8cb4c07a4473420ec23f667247a9857cbbdea5c8db5086a0965b61e9a812f548f841fbe94b59c99ac89bea2841d84ce48f73fd9857c91dea68ec7ee94c607a333922644e03e97e7276332d1e9a10403f180923ba203d2267276197535d,
0x1947617b748f2cb8f2fdf9896662ff14961082f9172f5a7d239989d4523b6d1f6a9bc02937617b77bf31a70f823b123b2d994ecccca602cc6cbfa8a4b084c4ad79c9d35c5eafd0f4dcace91e4623663bfc0a5a817052e170225274ec2f6ef7ef823b4e380ca5166055be47877524995949e9c635081814c8b248eaa6442ec9baac3d2dd3c14aa69631f15acced564ec265669a91fa70f23cfc6db5258c6f88a5e4c5535b62c52efa3bd447a8749dd134a6766ba185ee1eb555c83514217318d3248f9179319af333ec34bbc2675316a128b0c576a08ff514209e648e98ae8d9a185de5df420b62bdac5ece69126634531ea1d9af40d4b32c58a72c5a97d767983ba206d34dd418fdd3b0bdb99cdb50ea79ce1004a65b6a4b0836c91e3f70c15f44d4c533357279b85b6d4605318caa732343aecf3774ab2f678a63525a45d2b495ed67e96a2996c5536a17b0a669e6b233898d,
0x47358c3317c5a5931aa5de2c5ca50adb4a4bdb30ebdea85f38fb5f594fba0d9bdba73aa58d8aa292b65f56f4eb4f25edd51496105ed30f5ef9497ce61d51a83186291e3ed7d653d2e1b3e020cace8f2a229157147b7cc8cf7eaa62c18a4d7a55ba2deea2841d856c59cf505e751231f751d8b0a05eff002bf0b2569a6bb1d061631496107db553247746cc6024628c3c030df291e9270624102a42098628ce5b16733bbbd85951343ba8d451814cdb2cb50aa6eca471e94d55575f9c27ec6352a99879ddc79185f47a4671a0a6bc8da8a4b084bbc59b6d42a23ededd6f653d2e3abe020c8f2a2a01291289570d891ff2cac281232a9aa28c0a64596da8416c57b58bd9cf5095b6b544af7fe1d85edf00a65f3fb8eb57d69565f56fd59c5836648eb827b2e83d581117bb1905f5147929aeb7b4aba8a10d45e4f26b66ceab6f3be59f30f4ab313437e290ac3b5,
0xa32508bce0bff151e675325181e8e855792d9967c7a92c20475cdf8fb8a05024ab4fa30f26b66b6f3be59e59b316bf2b774ab313372fdd0c592cbacb648246301664a147a64e66400ce7b37473c118a338f1659ea1d2cccc4d0f30675258420bc626255047348e52f1f6526f7f387c11d987f80a648bc629a7ca4d06293a7bf7b77612419497eb13b10b1294cd36ca6303b088554c7a5ba422ad8ca555673c13d980a1aa0f45a52f49610239297299975393ba2ded3bcb3e9d474c3b299bfa47a3cca4ca31edc182b27cddb314ac16994a30a7c65f38239aa5597d3c5a5b4ad9c3b29fd35770533496107617b7338a5ca6670802f7e8f22be52f42048efb6d1b376ccd16cb6602ccacbecc653352fb4b6d2e95b38510f1d861669b3714bd298c0db19c442aa6ec08ab7011c94bc07d3b91cd25b18690e3f232d567331ee4bdd1994894bd33caca4ed9dcc69bb393,
0x2b48e88f09eb98aa8a798f4b2609c4c608e07d314ed5e6e5e4f26ceab673e2bf32e64ae315d6a134cc17be9dccc06d48f8ce21d1fbfb9b9745bd987948b9581e5dd82ce4e5d58357e33359b6e6e53dfbdbbb0c2d80747329597e059981f59b3b921da6e3d7d239842f2fab32b3b2db01a52bdbd106ccf6601e290e972b03cbbb05a59b0788d3df44adca94ba130e66eb7ecc2b82cbef110ed259ee54d607a46dcc16c1af763f74213081db58cefb8362817b5f3303b05d07d2ac87c8c99d4967b95365dc7ecb14cea4b1920be617b75a84fa7733523e30f94ba00fab7643ba8573dfbdbbb0c2d807857713293b961f62362107da4b22092afdd7353e169f8314ed5e23af27936755b39f194b79d062e891702e9be191d496eb34cd0a0bdf4d10553580d8fdee6a303b20b05e1c476dd487bbcb88eab791be076d69b1a5d239c87edc0aaf149a56b723a89ae83e9548e,
0x842c91a99c8c8d99a92b250bd362a3899ff927d56436280c8fc4b660e5ae6822ea340597a84289e4f55ac9e5b39486dd1fe53de06753ac91c5b29b2d6aabf2b24e80b8999513413620508314aaea3199afee1504a24ce3934c22fd88fd00fdbe267f6458ce70f9df9e18c15ba1e611abc28b16b24c57bea9211fba33a5969149d3fe5badf2675258408d4ce86201b8a9e90e577b415587b34b0833aa16d67e9147ed69568c87521caedf83b2ca2b4d6e5accea2dd087e456c9dcb59adb3cb3b99db4678d55b7d10fca87f3c8d5dc948769b890e5763f63b2ca2b4d6e5ac7eea36d96481722b4b74c05d465adf86b72765dacf3ac67733b68cf1aab6fd03a207ee8d2cea488675085b0f2a49b1cf9d0c0f8af9adc1eb5de51be478db04f5cf6c65db95be1c26170796507dc811d409b2ad6e8ee57bea316088ea859402acaa78aa83ed3a3bd9b87b2582a6b5,
0x9b2a7951c4ca73fe34196b55935de9205258409adae5a56ece1f828eb7b3c41989bca1284ba525bd987bb508140a00024794c91cdda59584e8b117f688389980535b94f94aed4961085929723596b2557fb74f94f1ed9488e4d74cc6c047343b46d94cd14091c8ffdfd0ee61a103235d559b0289e08e686d58e1b75233e33e7197297a25535b80533194aa929e4ab4eb25b29b2d6a1129f294a26159ecd76856c052748000503769656116bfda6e8878999fb56b4bb6799486dfb8cef29e77ef044388940d25840bd0b26711a95a1166a51938b2d63b2c8d64a0692c2080d6aeb388334a7937ca4509420533aad9ad0966935d2584178d008e55dd8f5ff4bc46b0b25048f96b2557fb7294b97ad7a4e23072d794a02e53d8e95515f725239a80535b56b4895b394964e5729e2bf547452a580b679cdcd04fce6a8ca4ab480815769652d7fb0c8994b6d38473496,
0xb3e8425a51fd23e89c9e2cba4b082a4b62c5ece65b32d73be74a022711f91a9f9c6d37d5655bd3865c47214c90e0ea7ed0aaca8ba0841b2bae02a8641b57933aad9ad0966935d115a44dadec26b6b92f4a45924e87b2d79fb9ff997d64d4a30126c6ba013932d11a5ea59f5c85993d93b26b9694615a3641003385332d66b259345e9875b92743d96bad18c969cb6d391691f5bd5a93bd2f517a164ce7fb94f6386dcf9cf8da62f525841607090eed793d3fb1ae5a55d5e26c9c1046a81182e8e3ff28fa1409c7103db32ae0f76a10590f6e20cc8a661a9c4a35593b86538b3b69063ff4e56ebe9ea3db496102d96b54d956974f969402011ed1fdc41989bcc3514eb64e4a16458b43f38b36190ffa49aacf6256d0292d0fa564a70d38a54632ff9564b16900a0651f496b35da15b02052c9d7f3e239343455e9271194a06bed36819239a4b43e9591894,
0x3523e57be197114d53d5e5d90f691291eb0e8b33a486c348c6326c45530b9b4dc8ae4234961066b3f8de860fbf4c41e46a422426b0384e241f420bda913b14a1c9eab5af7ca4b21b75f194f9619c96e1553b93573558599e7456c780b048e32bb22213a4b1bd0c8f95ed53d1257987b0485d271211a4b0810793811128e38f888b6c8fd9041f496378fe864b293891107d0a1f00936007ad227079654551f7a6696755b35a12cdbb5258437c30f7a784d7766b96cf22b2f38796b96c9679388d6305c6d6442266ca229986aa49c1926fcb8ab7ca6c4fc29cd878d50636483c7dd49d0fe574bd4205969cfa22aaa7985a29cd8eed65fc4232d2ad73cae56e8fb74f5908d2a507f1b2e4b23344909908a1b908d165906965d25843d85ba4e2d71916da722d2464e61b16bd0842cc60965aa43d3146a73b176d14e46cb769d36504efa4609659069980c61a4432559,
0x46cc1bcda01cb3689cc2965fb40396a97c9e5b50714f5484e9d6536653d4a6525a9985942d3b3db3ead1b3f986d43445334366ba423579334b3aad9ad0966907d087b2ecd7241e4224e8a16ba44ac121cb2b0bec42714a87b2cf7fb84594346024d9393ae013364cacc2d7a4b084fdb0d297716e4efe6c51056a59f49610142d1f1c3333824d89ce3d40090e2cc5ec221394387b9fb6192a58ced9146318a5082479a1ba2c4cc41cfab0ca2213a4b0810891ac2c9098a1f0b49c3049b397aa7921cd39b1c1c88b24d0c4de25e26484692c5615549f35b96164d08109b17a44964ca1b19b1894b9d1c3acd8a3f909d2dd391df94bd08317ac0e0012194c967cd8a5e50e4f55ad8cd64d8ec6316e8ca42632213a1029748f96b2557fb95994f35d948a5e92c4ee8d2ab65021319165ca19e56c39f2cfa1033148fe2165d08183f496447ff695955787f9f3213a10,
0x1be48fcc8cfc5af496102135a0a1f02e4112f939ba3f9ade94399b48ffb43c3d32cae92a9e42749655d45d4a230ad08ab03882c1151df3c80ccc1d9909d082feb5aab4dac3a238b04865b76931fa0884dd4518d37636522cb758049d565ff2d74dbd13b29e4fe67436954fdb0d293c26756e4b7692c214269b308a91e377f42813b909d1eaca1706525bb94faa2df9989d6824c8237742042242769231a6e8ddbf296badce8aa01f4a52d66b769541b95abe54f1bba4b083e1684be4e6a9f6f7986ecf2df96d2b4aa467fb52937f8da2846eead25af5b15b9d15425296b35bb4a96bd7f4f566c46eed26198057fce754c44ded2a4b082e10890996dad1f0ea24e6a9e4bf36f316ea47c1c89bed0a96a9c43932dba2cd5af5b12c92d79496e4b7684118d374b34b5f4550238a6601d19cbdcd85b74207aa3765af0f6c323fcd896bd2bcc05abda6ddb0f252f2d7a,
0x1a3f2ba8c3c8c68bb39691ab1e6c1175830fc5f36952a9ab58dbca7ca5282b374d6a7d15e49cafb182afe7465674208c68bba2581cc1159d2584084f865ed46355d45d581c7472437b3c168af80c4b9c8cbe4df57d6722b349f3630b68be7e63555ef9932a1a4b082d050f82730425f747f3109a47c3cd3fc42ab2a5fb1dd2caa9e4274426543c072364b44427496107772b13b8a8692d0f34f8f4f1344e4654654277109d2584084cbbc83557517518d288c2b4a1ac0e798a8f044c398211bf906d106a30ad2869c9d754f27106d08247c3ca9106906d082e1a22fa2cac609ecf44974a16f6529872efa4b0816bafeb009397fc8d48356071ecf045b7284ba525bd98720dad106081a66fec5b745ae456db1388366c651292ca61e53e5356f614d8e9b5d14c6754836be841a727a2034acfd8836841d34b66526a4c3cd8adedd2566c1f6475,
0xd494329317fa4b08387b388d18befddf07c3a8980939823a38bfa47c3cd3fc42a52ab3bbeca9f2ca2fb496103195fd24325f9431e987aded134fcd8f10c6d804209cbfe5ee626a9e73329748ee964a7aacab7cb8b1cd3211cdadc42ff4208baaba8c6b0386325eae8e4870f0be8f4ce5aac830be4fcc8364e2c378bed25bd01f2f6cd88be9591894ba151afae617ccdfd7bc1900f3c7f617da105fd24331b601085ff31394a53c6d58e4f73df17f17d17b37b17da9a9357319a5c41387c22bf2c3c91b39a5ea5eb50f07cd9433a3ecd89dc7ee18a74c6cbe6c84e482a797ad17ab39fddf03011a394355356b1b794f94a614d459ec68e84123e1e5487a4e4c68f88347496344113b980d0823a955fd88fddf4fcab2adf2e238d322cc4e9bd9fd8d18d1d08231aaea2e906ac07da27471e99a93572f5a944a530f29eb7a36b744f5460dbaa9906d085a4e1e41a566542b882,
0x8766aed270f747879ece375a7ce5e3a43e278a85f2756901bba72d3956b52a4a79adca56952584061ef4f15dd70cb657149cb8e46a2fee1e5deb925665e96945f6d952332c0e1d0bd98bfd0826cb5aab4dad2d23a2b0487016422c7eb88277945fa17845bfa53c6edc76520f8d765ac5fe842d25a566b5a366f17d6b5569b58745607090c5fd37518ca4c3e2f54d9d885f6918949a98459b13c94db4132d0163b3fb98eb3897ad149ec508b28682293a102c92dd27405abcec49b6af7c31e4e3a2bed6aa1f6f17b9b144f9e18decb62a4b0818c9e4884db2b580b87b2c9a4d9a1394341149d25843eef81808bfbacbfdbe097ede29348f745aa3c18049c54abfea9fb439d17fa2ab3192932dd27405aa797b8aaf49564a4e92cb722127caae92c20ce329f290bfbe097c9cca4ede48f2ab35176d2a4b5a5ce8a02cc4c5fea66e695014784aae8c6650cb24b7553c9c5275284d9,
0xa104a15a11518dae828a4a1a2fc5899684217523d2256090deb403622655c412a98a362a4b0845154e33d6901a4be4e636a3a36f798f2cf5c624f556e5a9294b59ad932d6c4ff7142938cf61132c2ca309f8b2ccc4e4ffed8a8408fcd0fed1325274b47fdb7a69666e32fecb4ee0f2cab466164cb496105c413a8a2fc67c5912461284d8ec5446690e1f6cadf62ad88c1e52e94a79a18d8b1c36b9840fd8a8405ffde9e0c154d17ccd7f45ad248f48985d584612438cf21129941510ec51da4e54f8c9918d868769525864b46596662b4fff4658a5d8d8a840997ec47ee0f2ca7e2e9211a4b084d4a32364ac9496b0441121bfb95194cffd9835d34194ba529eab2adec734c7ca7c62d62cfcf20dda545e5c17fa1017d17f45d55d463581c335fdc27832431bb23b044d2b06b88258584558948b9abb485f684169720b3eb464c2b06b88258584558948b,
0x5fd226d9a38b036b71121bd69f094cf3ca436956a5ff0aaadcc91fd690bfae244db34eac716059e135e56d2a2dd3017189df654f6f9907b4a954d5ac6df694961070fda0fda0c2ab0f1ab95aad1edcb4ac945284228e1e2e17f182a9a2fed22cec48f1e95485d49610b4b6891ea943c3eebb62e146c41b29cec44a46c5d43d3f08b491ec551d7146452ca3ef43ef6920b62145a5421696c4ea2426086f0fb803a38f4a458fbd6c4aa6ad6011d6e8ee5644e0fb1525996d76c5ccbfb12a50f13295186cec44a46f62a9231fb8b151d25a1e378fed49127648d932d2584329167648ac9595aa0db71abb24b46b4bb1508330b31921b328b8d25d461e4c78629d24725716b4aa68e115528781228e3ae5948b695696c44cb145c412a98a229496105fd8a24596ea42aa9b00938716168f85ff8592ab7ad25f54fb785549e6c8e6f6914,
0x4b1d29cbb95adcad67436f1fc4dadca1048b6bb83d5c2f0f7b71caf929c98e35b44922b8652437cdbcb0f5a3929d3d91e5d8c5ea5af5b15ed62f6735fd01514b83b7c824ff9adb00f717fce9792a10e49b808b0456c70fb8c8fd0fe47e96e44dcae196c65c55655bda6223d581f5b935b9487de8405556e47f357276b1866c7b631d496105ed62f6735775fd24363860d5d67d99e6e17de49b1ed90b30c562c024e962ffb708d4d6d19d64dca4b0fbf0ce563de08b04563fab74b19abb7cac865ac222371efa104df011f88fc7f69c1c7bc89eb47beb921efe1811608ac7de58ca5e525b91f7a104df191fa1fc8fd2dc887de8418e2434cb9b9b1ed8c31cfabcabd8f7d25840f24436395ac05c3db1d4cd67f74d0fe6ae885b8edf92a1076db4922c5fdaee215d3c5549e87b1fd1ef39342d42b3cb92429b4a8417b65acd6d7be525f194f63ad215f9f517f,
0x2a65cc8fd29ba5b2a1d6ac5ffcb131ce91ab0bb33c19769a7f037c8bed03e8beda45374b6d376c2a4ce9c9b3baddff33c9a7d3083ed2b21e3939cbb6208a764cc8ad2a4b3e1685e25e6a9a6025e96452b72e8fb6d963d22fb4d453d24bb79b949607dfa7c169362a9a536e46ac07da10463f307c4cf3626853653b0f03ed259575e46315685e65e2a9afcf87d26c51c5a5ead1f7c05481381926e57e5178c061cc492430f3f29b2caa4e4ffe1254e4e8a6c4111c6ac5ea105775fdb234abef8be8b918d5762cec8a178ad1b2088294385b941407d953e5945d49610b48bd547830caf24e57b23596b35b59233fd88ffa42417fbf9214e5c716057d5641f6ac4c22aa824832f50912147161566acf5ab72349d08afab88de8eaa9789292d365cf61ad968b70482bf3daab701610b05770e6cf1a58aaadc956804c77e2b1dbcef0e5936a979fc24a,
0x724ef31c0976a102f145f5a0ded25aedf4f879a6c7926381381de09ac0513c06492e6e5212decc3ca45fa60ae8bb55d156d6f661e523052e5d63bd420486e83059496ed6f6e897450c6cc7525b865ed344114f948fdb80133249703084beabe6bde5fa60f49bc95258407a78659f6675b167369fbb68945c45358c51afc475fb11f9fa5c55bd565a611959cfd4ee915fba28484084db76a10344114faacc86fdb6623f305e958d4208c6abb18e8c4a15ad24af8fb911878d0e4c99fcd69525840110501648714a4ce8d73779a6c4a8726ceeb733c9a7da5496108c546355dbf8ac94464639339a208529115ba72ff8eb566677d633c9a783ed08317aa9bf01f6314e814463267e12c19a20a3f6d229ba5b17d71d2a33b87cc62cf24b6c6bf6639253af959c6cd8ed01d45c67f9e3dd7e525a1ea478fd72529d48d148a9b3220d54d3da1be782d2,
0x4099fa9fcad293168cde4bd4b5eb62bdac5ece7cc18b19b8ddb363693f2841b8fc48f8795936364b487bc8fc7a5d9e724c06c00845654a7e3b95655bd59c46b2525bcdf01fd1efe024c947e607be9924b9b956f4116ee02e523131fda4b1a208a45b9f80c90f7d7d1b8dca10b1968b5edda5e3ccb27db80c0442926487016b2363d2d9287a7e1196612b4eb47635117d8a7ed2a46250acdb2fca53496bf01f6d27911bdbb2b9b93623936351dff75aed4d970772ea241c9a344158c96efb7635462b50a04ae602dc6e54d89459e49d6ae59a20919805cf90d5cd97d68b4ba36eb57d3e1e69b16395d477fc75aaea4b2bad63441758a45de4a762c076253e75bf65bd2955bb91a524c190b30fd62ba96bd6c58bd9ce0ed26db2ed69dfcc1e4f59a54a5596577d8a7d5d50e7543ad34a39f8d8eaa475643d76461c9fd3e1e69b1,
0x347e5748909c20f52dd396c517accece77f2d1d309d7ad2b3cacaec8067756d5577c51d9d629ca9abe483c3670470b6735da92c203dedae6334395691fe608f5f9dc28b291341efa5ba72673d88d4e79ef5309e092cb3cac900690caceeadaaafac1d97c94871b3263c4a4232247b445c05e8ff80bf7935cc6a4b080f798c3fa55a47b98d89f9dc28b291341efa5ba723535a3a615a559324df6f8bacd8a88bedc096a8cf017392c8d647f68433e687fb70233921c059b0d04c6a4b085fdc2e18bcd0e55a47b983973afee202ecfc5b8d4e9849063233ab6eb1f2521c6ce08c98322a423df4fc24749385f946567e97156f559515119f9520ef32b25ba984d3eed445f625b2f525842ec8bb6b110a2cbc8c62ad1b948f648df48b87a675f96914e91f9a4329f8bdf01fd60700d2ca242388627a89496eec94b3f2e2ade3d339a7265e69846835,
0x4b4e5ff0bcaa9ad060602392d41c3249b7a72aec67c2f2a62214892b2dc6352cc0c82558d66525b99754ba782f349654d3f8a02f28f718e822a9179a4b082f1ce5d8cf85ed4c44291256319b5c8fe966064e4d04097f70a784575670725924d2493f1415bd2e119a65eb51d5e9261c46f339525a2dc32a69fc5017947b8c733b33d335410215ea44d2a9f8485e6886917ba1017922e08ff8d1243179a4b0840c947824d8b83921f0a36c5e6954e96c6072739508523c3cac8a3e08151e97998b231d8cfca1048f48b92dca1591894533b22c4423df48f761fd31aed4961023f2adcc3f16e9cb62bb45efbd7f36bcf2984964ebd922474a5234402b6aabbe2adc9248ecb8deb14e54d5f245e45ec6cd3ecf4c67c61c5bce62051f120343b43d57542f1a91ab20b547bb51cc3e7e32189cd47321ea1c9009cd441240e8663d6a8ea8af96735259f9dc291289,
0x6882462aea44c71ba0c7fa30c82eccd1217c0df33953178cf8d59cc553076b71599217b9e3198e4b188cfd1a20a5163fdd04967de3c5ba52a9cd49659f55da795b9282f6356c92d29fcb46a9a6aab21aba83b1a94119da43a986ae86a5fd5be7806a6b186aa65fac1a9a4b08245aa9c8994dd2da9867c60b49b13016a0e1924dbc33f496a7955d5b99217b3f99ad537a67976f968e019fa1e9d49e1076fc6682f34fb6cb4e4abad362f235233e726f08737e3349ca843857f70dcc2f11fc0ca081067c8ac984fc8055956f56711867ea96e44ce4c67f845e2bb679b14e1559e1836729f291ac9a394c8d4d082081218da216c90d00e830b19fa4b7fcb70bdca4b722f2aa74b7744bafee11fc7565e24faf85e692dd8cf85e467d4ca9a8d67f3c12e179a17922119faa6134f17ba179bfb847565e4040ca08109845e6a6c6e852b0e7c08280b55b179a,
0xc331995af72d8c6288319e999acef4efdf1be3c97641eb63cddac24322b58bb525841f846a8fe2ab0f64f5d871564a45112c31935b197496445247ff6bb5333915dacec83dbb1e463232e995655be5c59ada61f73a13d5a85dab85be1819cfca6c70880b8ad042954b722bb525842ece1efc9923fc60c8a9dd242bbe69266d12ee9c9aed9e4562632e46b46b4b32a9913b866675b167321744345db2543de9753cad863232e98c859aca5ca86654b132965a8688bd32a4b0807de66677e0e2c4c9ecd1fcc64eee98ac59adc8df944cff0213946d25294f7e5084c89dc33338e7316122dd1e595ece3d63ac90d7290c656c66e6174d112cd700ec916c906c49cca9d9168a5da841e9cc82fb25d9f93945bf88c68be37a305a2992252152856461dad9292c2139231a2f8c168602392d41c3249b7a72a764e42f3ff51c33ea26cb697,
0x169148cda2d5695c1e58dceb4739e63a1114a4b7c1384be672d380b52c0944f2ad3ca49eab4729e9da2ca31eff20ce42842ec3d39046345f6a77c5da841d9a23334fcd8f12d223fc822eaae8e230a772159034412acce5f4a5190a4b41af0cb3e51390e00e432c17bc8a2c9f953dd4484d680c56f3b881695a68a17075a351350f18718de78fbf214ab253a7e4a23ae4292c217646345f5a3e09ceed516f307d761c587bd7b3c820867cbad576114a76677b9c2f20dda5d76af8177ba88cfd19c4c3392a994ec526772190a4b273e04be4c6972d16bd7b57d650be6bde6752589855752852333bdcc825d39570cb3eccec5ece6fda8b28bb328c18c5fa7c084d529b1e4aed4961048fca4d1a45ae4c9aeeede68b26cdacfc1c582c9e999ae28f85a12fcca92cc2261be12492fb4229447134b0a861be7e525842ec4e9fb87b,
0x22832f0e6f07457597fb586c927405bb258d5ac8d5b1d642bee5714a1033a4fcaa61751d5574a4d62514fc4866c1979435aca529e32f4ec7ad46573523952356d72b1d94fb3f7197197ada1adca7ca46752a9c9f949998c2e9f918629496f34583eb59ad471621294a53ea8f03ada39967e3b48a44a7d726ce0f2c7598ab84a92c21282e74d1a38a8cb5a452247ee0f2cb2c3f191b52b6ec05987c254961070f87952bb2e4507a61276689a7ccca2e241ada45133623fe0515ce89fa5c55be775565a6d644e9fb8d1dda84272463187338c36125a3ad969e50b532925cb76b7b095258409ce3e2512286571724f192cbc2509f0952d2cf19ad67d68d9bc68d9c4cea4b083e1684e630f496106ef0d94e5db04273a2b91b9ca92c21144634e7c114c9cc84c9d2461b16ccf2fbcad73ae5ae8c8a525bcc1f45b208baabbbe1c5820d9b129fce3d9ce514,
0xc4d5a457d64ebfcf50cbf3da27619a8aef80c1c95696b539399b049a51d11e18a14058d865e8435215f393e15fc302f224aae91fc0c958fc08e2b2cb0b6a9e80e7a84277c65d2156071564a7544549f535be13bcf48bc47e32f4fc393510afda4dc232f420b86882559a2b74155d8d991329d58ee3c1dbcd6f85d22f11f8b3d45065c59f9e873aa3c1d15d65fed61b25d8ad7016d8e2bf69395b83c52b9e1abd13b068f9ead488e457ce4f857f1268d5d26c99cec65b52e7a954dfec59ea0b73a24452f4b5ca5a940cbed821aec058b3d2584068d78dd9a93edb2d9f762e9c2bf8934bc4b249255e51e47f0bb0ca7f0213c7e4b9c1e5b55bd7ad4ada65e93f738859c5ad3bd06c982cf5286b594a53c68e84170d104ab2aa64b31b3c2a84d8a5b9658af9fad223f197affa8e8a301ae1a20954c965186366a0662abac127e8f981cd0ceac4de2949610
]

private def stream6_1 : List Nat := [
0x108a91309551dff19d27f0ba91328ab0346f5a61a972d1ad4ad3bf292d094526d477fcfc5c3441515ba0aae8aaadd1b26b690ac66b0c622cf362f0e15fc971289d69fd36a4b08354a3891ac05ac920c59c57f857f3928b3d2584065d8bd9cc674d6d8ce5263194f6b5760d5f0afe7e0c0bc492892aba47e7f4d69f9f95363741c961a0d471609d017f61677071aba93f85d48955d331589455a0c0a966c6e91b42ce72fd6e9ed6a33b496107841dba2bfdf0c38bdad926b6b04e80b5ef2355f1590b3bb2f92dead24a24e22bf06a3a23c2d054f1555272a59bd8d904465e8427ddeb5b0fec47fd246916715f5717dd1d5260aaadc9fe78aa72f819d501167a6db56d75f1d94254133d9b8859e84059c65de1077547451c586c927405bf1a4b921d406add94569b7368359b5258406aca4457e0d6d29b11fb8383d1572af2c1aba4b0811aa5bb97cd9646c4b58811aba4db,
0x227c576cf0bc997ffc4151684a28d3641ff371995aa5b17b19dfcc633624149622dd48e4f857f4f0924ba4a0d8ae46cf19d957c0590105365890af4aa6fe22174b4fb62b3d14a55d2ed69bbfa6c4e4d9dffe67932b84a92b64cc60dc9b17e52d8915a44dacc7e68828fd9311c994d9a5ed8544877e4e22c73176b20dfd874d8e5cb72657290e52584112d18cfe5a140a5cefc52443f292c94462cc297fd32a784beb4bcda840ce7292c442522c6a658e5376c39921e7137233976921fdafe2bb4b722197d18b3c7b283a86d168e525842c8d9f32bb4d918c61d17d71f9076e8aff6eb238b04e9299457ad004532354047d2c32d652e4ab64a4b083f3e9f04e0d1986939ad186cb4eb531969732cfca7e0b3c5162124896cb338e4ca944efca6ef8a452868ed69451c167ad4857d96393f7a785e30d7195a3282d3a5cb5314a0458,
0x32891fc2a879a5d5dea4b080e0d5c3dc9225a31fdd5b462bc8cd89c9bbd69330261cad11996bd7b5a7ee9363e65f5b497cc265ef48172f2549610479ca4b0cda2ba0d5d082d7af6b17b398c247aaea49c3d18af22dcfb1c984df0663bc39496101c5e3a3b2047948fca4b1109469b35329b389d1b35b179def78010aec6ae4c62c33a8007d22197b3cac697a7b5fd462414b5ec5e9aaace77ac62cf1ecc66a1664f2e24419da07d225188d99ed047095264a70b3c0fb4213620344103eb4ba88a833a8c63572631684882a5bde6d2befe1aba19d4af8c519da90d9318ff398c2fe8b46972d3ad48ced45264aba32e0fa95e0fb526321b1fe61720ae88197bde0197a69b994caac08cc0199c5292cd9642a45bf62028463a5202d1cc133057641455257b982852584178da5df8549312044b4633f968503bf5eb5e9388c2ff88027d3b9,
0x82a8e1c1454b35c3dd31ab8ba85d641618390fbef4e610523c7d821159a20ac645d1c8c59c22dd92a4c6c6a6970b87a1b782c6a1090177918c7a62d6350851d82498bbc3d3fc8b231d8c094219448f8b6a42ab20e9aaef53bdc44c3fba92c38820422d227215fb3a021a61bb11875545c477977d32f3332893ba58e460b10894c9eda1f7179825082479e48c3532c13b846a108a3cdbbc91e582791dc6aa3ab4376ae2ef237743aa4c3795131b37b34190244669a841e6dbee316fe4631bba4b080e0dd9cd9448f47933688f2b64b1c8d69568cd4e2f4eeb481609884394968a28a1ee2182d229d32f33377d343b952d1ce58e460b2e084131cd496105af7a955779b59ffb3bd26f9448f479257a8798f2723d496962f568c6eeb883d2667e83c99277a8716bd7b58bd9cd55de6c63ed26e4aeef43c2f2cc0989efde1ca10,
0x2ed4bdac5eb882a49e783558db488967dde2a5d81169643568dbf46ece933a45496100c1ad99dc9bd9e7106a26ff1323774a22a688cd7477a84167d7b72866d10e2e20a92c65ef9497ce53d7d46dc6d52e3635a58e31615a34f95111d71ca94189c038a3586326ae70313363508474af6911a458c8cfd87586c72c631d8b15ef5f35f5ba25c3c8e3058be4843959891a495857ecc2ee317cc868a0bbec6a7c17792f78136176151ca59f62fc1470ad2c71ad19c89abd438f49a8fa18ce5263194f1b54f91d7ed943cfaee220a10170e474bbc9065122f451b2b166195cccd955f04bde04d94593c5d496208b177d21b6e5594ceaa998ba36e60828816348292c20b882a42151c96356441946d5d1173ca3cd3923950f5a454511019b457420a048e38676ffa2b20a4b0825c1835b1be937939acab4164cb5563c129b9e2c65294f1b51b74f5,
0x7391e495f29c22009871a7d2ce2841490662698e52fd17ab5ebdab46b4ae4697324beabe6bdf332403bfdb03946d46469c82949549e8b46871220a4b0870cb3ecceef31868b6f6646a463276b6338a4d0820f3558bd86f31d3b89e867226c933646d1799aad34e9292c20b1cc7b37477df69570f8eb171046091a8e2e20a91746d2bb3bca22a51914c306b626fc41c99bfa71764bed75d7545d533a971d278dff46a10ca23fe88cd766a3229a2b594a2ed4bf58cb249119748d5ccfe266ed420bdaef2f7a099447f7e59a9d11dd232c46c6191c8b15efe92f9aacafac2a82c421ca615fb30bc5fc2bf4a8ae503949610225ed23529db49df62c5b9e8cbdf294ecaf9ca7acfafa8daa5c9eab4b712d1ca9dd82012a67544182ab67263b4ddf4355a4b22a270b880721e227792238e9195d9636d277a6c4a80818321a5f62ea77d6e799d77331d,
0x2d85f2291fb805d6c97a0e6a106e7061d0be574563575563d75df65766114dfd22ca754437750b3889c9d834f524e3f788a300b390fbf72a478fba49312087a28e9a640f829292c21944798b7035264a2f569568c8292c2041494776343c7372429225f02b6221a7c4462981ba0d54eea7ba4a098e4ee890662de972addca434f49610e0b488c5de4888a92c208f327794e019b453c2870997b58bf80608c599dd06ab17b0de7742bb652358d40c76109e9cc285bb2f6c8a9aaad1ad2ad3a5cb56bebf72f98d9af7a8ca8dd168cd9b3cf296b54a7eea66240b965298794f5bd1b305959ceebb525840816bd6c57b58bd9cd1e46380b3ec92d2c71ad19c8c5e9a9c7b90525a1ea6979b1e9fbbd029325c020a4b0852702cbbbeb85b73dd8811e78149496878e614b92bb04c96e3976ac4462981975accae1675c8e846ed49610,
0x28af92946883054f5bff92a594a51494fe486de2cd3d792a108d9a8711999e6f42299bea5c9c5d977d2fb5d75d15d52652f6b17b39d15a6ced15ac6253d99e52174a344182a7b01223513885d10c4654a1ef813381465594b73f41a90ffda8d49629114945f0aa313167d16f582c2ae6d4c87c051e630da350f2f6c3ae6c26ee6f62c3294a78b0d08198e9ef231b7e932a366a1c983d76b22deb0d44c6e52a32dcd1a8cc74f79365bfc7ae9de3318da2deb09942194e154116f583aa8318c88cae71c62874d4ba525bd98711a8797b61d736137751194858653c46a175559a2b3f4a087e52fb448ca7ac5b48991d5af3640e6698c655cc79475fb63615111751613d9175a4b70052a7a755266f8d352586edba494522919b7b62cdaced089cd4961082f2358c11a76d8503773c2736511fd22fcd1ef3f2377496548e463f636553d234a7554ebe,
0x32546a4b083b0369c89cff990a10ca3b22de8c44928428d24ca7a311e60f892d11f21c2398e4516e366a1f59743573ca8d49610492fc83387f0cb3e56bb73251c2b4a6aeb47e8a54a1ef82cfaf6cf0f01928e15a590df42d19c8925d439a8af7ca4be329e36ea1e3ae9f231f831b9a7ef0916e67420c6e4949610a346091ac93288ffa2331dc8b69c21769d0839334d3494651ab583aa9c0839334d34946272939e6175399a60831934d4e52a5f0e072524559a2b118fc322617ca27c86fd8df6266494182429448aac8d549949c92133446677aa1ee9694eab73c928416c58bd9cd73288a6e4edff3bf24482e8fd8e85f2bab06abae6febb324a104e7d114f21e64e5085acfb2ae63cbdb0eb93114dc9d20b1a5f6b1e4ca33689de45bb4b58dce6ee7f7294e993284392b5911fcccc26229a71f64bedc9d63d63792a11ad6,
0x3ba455e341648486c85afaaf7af9915391be4bf672a5ed62f67341b526486169643567d68ce463f6586aa69e486f994b8253da06ccbe559d2048a10ca245a70cda29c916488516db96adc09ca4b082991e6ed223c03537c48ce458ac68bb9ca92d4a749bb33de91ba30f06b026215daed4834e5a929bcc4429c4e5258411e644780722c9486ce548345eb25d3335a0d496459d49bac3e4d34e22d8c28e4e44524a27282358f83533af604739a6a72a3f4ee34d7c50852290e955591f71beb62bdac5ece64423194c649178e2cec7c20d17a712f39e0a023fc789ca31d60c91a6494366f17046f2a7b0f2b84e1a6a64b350e8ca61af964352f16a36f929ca4b083f1808521e5b0ac4d3640c20d8476f8a459923e0e8dce8b7c156925258ebdf1343d47ef14b85b13e2afea4192534ab878ddae51b212454a1ef80f4f00de,
0x532c6b6b29496e52e5a95a75a330b4057c0b33c702b7391fc12151b32424502c0c9b23ffec8aa6ca8cb3915a7a1d8ff5a330530b5949289d1d27ea335aca7ca53fe9baea2e9a7eaaa3c1d151c5f8cc5580e365dd582581e8d47e7ada33ed921965539f535b0a33cca4cef29e97366ad48b5dc4b4eb470c35f1f69f48c6f6c3366de7eacfa364d0c914f7b11f197465a78d98cd5a33913438ff751cc1d7a54c76986dfdf66a4d8b49983ac9b4dd7e6f540e8d49655361850eca7230f6882b7a353c11c5525d0e36683688e3e3f5417a42dad1b30b22e22a4a0581915f65a514bd74f7a9285e4e47fe8ff74133154f4611373f1a1d250e283553e3fc8a8428add88be2ea1752519e948f05f2422bb43df08a3e07040aea4c91bcf4a10ca459d8836a576a4e43df0e012089164885b9ce9c08b75622a10532f691373bbea2faa999826bb10a72355,
0x15adb1107926ae14e1316926b159892149610aa3a29d69382846a792b283515f75ffb457c9292c2045947e59a33f52459d94690d751a1d8ff461259487bc46b24c04c7dd08a89cfdac8e18965609119b08e68746f7b524a9196634efb183b7cbafb69f6c3af37a8267ee6be2ee90aa05391a3526ed23a8d2525840d21c15a9fa868c59fe94949610a4587bd22007796b5485528cf027043f191aaad9f9f6d54cd915e28597d93752063f48aa365feddd4cc560d61d614fd496103f11a9135aab4a42a8f0a33f18407d1b2ff6eea662b06b0eb0a454aa66c142c9375d7e3f457d20c3ea1094f948d91b29baea22ce3468be1f242a67cd6ca86ca8597ad3611551e0aa6fc733e8e228a3965295596e5209c6ae62bfdb0ebb9b9ea8da9150aaa41aa78afd7caaeadaebe3b284a82631b7146ba42a364888a8d8aa62848324723a92dc6c,
0x82fd946bb8b4a7ba9ca550e6b6bf509bafcc52da26b6674a4ea329eae7830dbf6c3ae6f6846c5ab46b52c56b4ebf551ccb150a7ce45d55d457ea4b24167ea1cd6d9e65267794f4b86dd694de861fcf5aa3eb464ee4a22cb83287f0872cfc44de96e447c1214961c339bfdc94a422e680db449cf0aa4398e88da944ac3d69eb8f094692dee0d6d9e669d9de3e3d5573ed89d42000ec58ca4398e2842a1d67d7b4d6d7bd7c521946bb7641e8f287c9c5a53f968caacd5d214962973bf441e4292729d44f7478c63601f8e0fa92c20f0aa439ba2c94944ac1391000f5a46a77eb27419228f8e88daa9c9ebf6c3123c3c7403a4287946dd3124a6b5569b5874562494929f1b350f291add25258419cdfedd64509bb50e6b6cf2cef24ca240e97ca2b44bcc4ba492d09252584120c524e47f278554a45106aec5ac56a727ae62ed862601f8e485258418a61ed86,
0x903b1c8ab9f6c3ae3bed86796773f54057c0b1c0b3c4ea3755157427c68ed8afa0c2e83b5484b4da418bd2e6498c58ccd445ee95ffe24525840fe37912c9449df8546a4b1399cea1e3f5288c33954d149207f7fc970bdb3bb3c93a92c21488bf16461259d9aa1c224727759f3f8c1d7bfa4be645f417c032ed04ea4b08112d1d0512e2d4949610a39391ec40ce7c8f6a9bc07027f120d7d1a245496107df695225ca42709bc229228ca706c00ec582736cb487fe128d15c7c5feae611370b0ae5519d46437e83b32d47465ea4b4f165a330da352fcbc6974a4bd729ebd236e712769868ebc5948dfe18f1d1c18fccbe6cb4871da36ee8d81dabe928bf4a3074b968d6a569d7ea10ca3b22d4690d751a1d5f968d69d6a632da1f3e242c6be6ac79228c1e5294f1b74ed1d7523525c197ea4b082fc1b3b3284e626ffca2b25189a3e137a,
0xfe8e3861bc4a2942607c2275082989cae55348b29b2a28bac3b257ab9850e8d3690242d2ad19a7b3cca4cef29e75a2fa367ff2c1ab3a46925d7dd2e117dababb61df1d76c09bca4b73d6a4b082d17b55c30eb2faaf9af7b9112d17ef8aea33257d81c8f2321b21661fb3529eb1184b97cce4a3b1573f376c3be3af4566ea8c3b339292c2026eae7d68c590dca23ca929e4a5dd8b046c75a69be672516a93a0a8d0f5abb61df53b52bc18594db44de92c21a2ad912c615f48c5eb1e4d83ad496a874634da519cd2bcce452487fc2f6cf2cee75a972e169496105a2b96f51e661fb1291c8fd1e4638cc1632d68d69d5d4cb51c7222f2f2318aae1bd57525841688f3d8391fa3c8c62c86c829e4b24e48d8d35694b4e27d0603b75ac0b4a391a39ec257fc029ff1d8f1284117c95ea1c23c9a39e27596942146931e613954d22ca6d4454,
0x38a94d79cfdcf56e20a534ba56b739d3812bdd97854f361114242d12bce44297f40c92bf0379922a315e452be4170048a4ad6970a49ba57f03b284525842d6931a3138a6c2090663f48ffe1324976e1964792752d4d3cb4e90eb473830be152f1ad8b17ab99c88eff6c3ae48387402759fa9c4b72c62bd3292f5b1a9b3a94b1bdc484648a67a167f92bb58d24525ad84f7709090f4c7382ed1d96e65232bcbb0e64163f21708225e02bb2225ba59850229392ea141dabe83b2709144e99251a6cce49d4d83318ffcc580aed21f81ef63449d4ae221b59215c84e6c1223ffe91c7505a35a78cbc040ca43f05595d461660ab2a851c8e7d032ff2b1ad8a00815e0725258424c68d488bf16461259a870890b7b30f29183ad1ad3c65b2dd84792452fd7494ba547329e6871fe367232b392292c8c4a2438a556085bb8205606592,
0x14d938ce729263468b0ed477d22447ffd2414c2cba770e8bf8ef4d34f163627525843b96c441a9ecce8233e022f2bbe90cec7ff4a92c20cc1dbb888b61a9a43cdc463c045e577d28fffa1de8ed45db7f25b9105efa433b09203a553891d8d5e06651223ffe8e8320a967b88a73bf1da8bb55cd38efe1dfed875f70a3284345e48ab582385476f364ea57180584ea3b2451a4c5987f34b976852d84f7707630b5675a31b35a75a95abfb95d480fe2d88f0765b9949457b650119b18336d1da935641d694968fffa482985ad1ba3665a72335a9e04ba084fea4e35731dfed875c29fc401c3b3d0b15d9c0f03ca8528c2d59cfd5d0b469f33b9a6ad3b3c9516a4d9d08d00ee20a54c865d98cca4b45138cbb60673eec701c0a3dbdeb32345e559945699250ce6654481870828b48a2b9a57c62922877fb61d7137e1978d6f661e52375367,
0x10a29c88a6e57e38a7ca4b0847eaa7a3bcb1347455b220937b42e551fb61428fa14ba71f8fb94ca4b1f23f63663954a4f24415baba9374cc7e8c1a5cec16c0e7ca4b5ac9128de4f46cdb3b88ee656a9e88407f23fcd3e6e2e345160760b60de72339f0aec8896696f0866952ff457ceae4417911ac43cc77aaeba8bd28d21979949610b2532c39cf45cb97320bd5d4aa4ea5b34b182c7229a5f51e6295825e1f060346ba3981c65ac7db81933be0ab2e51d7bf7c7feb2918908c717bab0d4f07e432a4b298887a432a87462438a4b70d48bda9a84296ccc582490fde9c6ae6c0eb21dfed875d80d59cdd61cff832d66511a5c34654fb703290fc156e9508471c7ffd2a0c134b7acc6243bed9d7a6ab03ac980cc3e1cefeca12292c216b29a5f51e6295825e1f0603495a3981d8e6a0c19de684ec59e56ea6134f16508180592fb36,
0xa658ff573ed85ccd9cd2960d15a5ad537474638c51f43d53d78efed8624f98ccc1ff9a5258f1d364c13fad1f3863f7b575f641dc61c8d68ef9721c7ca107ad34e4477c74911ba8c239a1f40d8d52e224435b6a1765dc44aa71ced0d6d4b164a734a347d53035ccfef4180e70f6ac0ec16c1ac1f8c9819efa653e2b996c2e66ce694211c628fa47f998a2aa58c5afe4b39bd283a2369fd8efddc4f957b111998f40d0f98c6c1a5258418635b363b2b50c7995aee0f9428fa47f983aa7ad1c78ad39a53d0d1e8c88d63a10f2aba6631c628fa183aa9ba6a22ad1d8233c03de5a74ab8f17a5083eacfeb47983a13860334583e3da93981d574cc582c50c1b8c9814b1f325992c9123e2bf455fb1a525a3f61f602da458a5ed553d1dd8fd9065888c38cb4d3f2e9b98b58ae988a28ce803113a840015a6e4d6a3a2aba6627c8e3147d3193027aa5ce963e627f4b3,
0xcd6a6aa65367173bda888df56e55c87ed22358647423ad5c5f228841a6503030650aea3458747c11c8c719a52d8af6b17b39d1490bbd1d0a0bd67d80d8fdf567f67069d07b5641607c3982f2e3336111bb6e9ef329505a657ca6e2186145ccdd4d292cf466734a878fd87d3e721f54c13fad1f3847754fe8301b1fa22a3cd3fa69b99ad5cf6ac82c0f87305e5cc1f4c9efb9532939e945b0b9a8a93a9404d9712191b9525a3f55dfc4047f971a3bbb0362775c22210cf0d2cffe5755cad658575111bae9f292c20662687c7629c1b377939acbac352c7f90bf398fe8472e59dc39665904b8cd2ad65696b54dd581d1147d1de4f84470827ca10e43ea9827f5a3ebced7d060363f4d12e7b92b99053771930387471a58d9c7abe6dfbb627f4b336b215134e1895373e51a5ac42ef474282f46f60363f7d59fde84e1ed590581f0e60bcb983d0e9ef54f,
0xb14bbc0c0f27323ac16f76c1b30ab58cc5227ecc1ac16c0eb0f6b3b33121ec1f6a000d94e5972d32df7b96663e59da1158ac6550d1993063f8d3fb3dab20fd23ff0e4cf4d5567b3a086ee1b31df35b7e41d41f36b1a1fb5330c1302ed573607ed982ef660f1b1613fb54bfd1b9a53d2e4e1fd0348458fde4110a38aa9ac772d8ea2f66e8f1d66a25d7373d35bcab77466b2f99d99264240bbefd9e9496e41827f5a3d6c57b58bd9ce3651de7663f18dbb812c4813557b9667fb74cdceefacd677fc8a3455dfa0a1d1c859298d2a60443082b11d6e8a304feb47ce180e98c0ec16b2a2e52e78ff535306b08cf7be54cb7b16d4ca34a6298885622c63ad6355d5e144209a53ec97cac7d7a8c13fad1f38af301a9982fe8c0e5ca5cf1fea6a60d6119ef7caf6edabd4c7eae7db0ebdec363bf298bad9070e64bcb94d4a71c39dc37300d554a7a6,
0x14c1ac16c0e60983a1e7f83828cad66964dd496000db81535df51148963919a7ad2ad1cc2ad646fee5b1bc4cacd7660c0ec16c1ac1f3df4ca4e36bc48644d966e34f8a78e727516d7b5ed4967b50d94e2df54d9b91069f30a4b087da612fb4ab48562cc8d6a9ac81db6665be091d79f2ade8303ddcc171f31fff44cffb5271a6ac7ff429d1dec5eae76d9a92c2042e442604435816036051db824d4ab52c489e64b31daa04e8ef56ecafe33b47c9aa3b52584036adaf896288660f35fcc0e966ed68b6c164460f2ad9efe0a6574787127f9b9a0acf37a2de6cac8a644c1d1c123af3f4c60760b9853a3bd9bd6b24e8a30221b03b05d327691d45be081322a5e4b9cc1400ec
]

private def stream6 : List Nat :=
  (List.flatten [stream6_0, stream6_1]).map (decodeChunk 11 256)

private def exportData6 : List (Nat × Nat × Nat) := [
(1209,0xc001608100000000,0x40),
(609,0x4c000000442,0x10),
(466,0x450909080440,0x120),
(1002,0x12001c0038000080,0xd1),
(67,0x1900000012,0x4),
(224,0xa09800000082,0x52),
(179,0x2010000090009000000,0x30),
(71,0x1000000000000000000000101018101810101,0x503),
(243,0x1a00300100000000,0x18),
(223,0x60000090600,0xc),
(68,0x1000000000000000000004000418141000103,0x405),
(64,0x4000000000000000000000006d8109050741,0x16025),
(23,0x400000000000000000000000408040010000,0x10),
(45,0x8090602,0x38),
(52,0x400000000000000000000000000000400000000000000000000000400040010000,0x18),
(57,0x400000000000000000000000000000400000000000000000000000410848000602,0x308),
(69,0x8402000a0442,0x80),
(21,0x4000000000400000000040000000004000000000000000000000000000800000c1,0xf5),
(44,0x200124102001241,0xf),
(54,0x200104100002120,0x40),
(63,0x124102003361,0x35),
(269,0xc40010060c400000,0x180),
(252,0x260130010c010000,0x81),
(16,0x400000000040000000000000000000400000000000000000000000c000880085c5,0x3a2d),
(331,0x104240200000,0x3),
(283,0x1400000000001480,0x1f),
(319,0x2008600900083882780,0xa86d),
(353,0x8c00200090402544,0xe2a),
(40,0x201c643cf09a7e5,0x1840cd9),
(245,0x1000160016000600,0x3),
(254,0x3201c642cf882725,0x5801b1),
(308,0x400000000000000000000000000000420000000000000000000000004000010000,0x1c),
(356,0xc20000008a048000,0x40),
(330,0xa40004c000000000,0x30),
(358,0x400000000000000000008700444106030100,0x3002),
(262,0x420000000000000000000000000000420000000000000000000000000000010000,0x1e),
(357,0x8600460000000504,0x194),
(364,0x401508100008184,0x262),
(374,0x40000000000000000000020106410e010145,0x6017),
(261,0x400000000000000000008001468106010201,0x1807),
(383,0x600800000044,0x3),
(395,0x884000000c400100,0x40),
(340,0x8040200800002000,0x18),
(190,0x4000000000400000000000000000004200000000000000000000004000880085c3,0x3e2f),
(263,0x1104a80081a4,0x44),
(149,0x10400040004000001,0x11),
(250,0x136002041260100c0,0x807),
(37,0x8a01600100008206,0x200),
(221,0x89000d080400,0x80),
(227,0xa00608100008206,0x200),
(196,0x3002000000000092,0x6),
(125,0x8280000006c2,0xa6),
(25,0x300200000092,0x6),
(222,0x3000300000900000,0x3),
(188,0x41c4000001800000,0x0),
(187,0x3800300100000642,0x82),
(48,0x92450200a365,0x29),
(206,0x400000000000000000000201a2010e014145,0xd827),
(194,0x8c0000000100,0xa),
(200,0x400000000000000000000681040106010001,0x403),
(208,0x400000000000000000000201068106010001,0x403),
(209,0xa00528042080200,0x203),
(24,0xa010000010c0103,0x145),
(39,0xe020201000086d6,0x2418),
(89,0x8600000000008214,0x20),
(96,0x4400000090040000,0x18),
(61,0x2010302030200000,0x40),
(93,0x910f02139240121,0x8007),
(212,0xc801100108080000,0x88),
(0,0x4200000000400000000002000000004200000000000000000000000001880180c1,0x3f17),
(7,0x400000000000000000000001120106014631,0x2859),
(219,0x803180100000000,0x36),
(15,0x400000000000000000003a4152010f2167a3,0x2620629),
(18,0x400000000000000000000001229103050301,0x290b),
(87,0x100000000000000000010041004100000000,0x20),
(107,0x420000000000000000001a41589119050101,0xc8d07),
(17,0x20000000000000000001a01120109090000,0x921),
(104,0x220130010c016100,0x408),
(210,0x220102010d0161c1,0x2847),
(175,0x40000000000000008000000100010c4384c0,0x181f),
(106,0x2808000000006002,0x10),
(81,0x2a0010010c016100,0x508),
(101,0x20112010c0101c1,0xb17),
(129,0x1000000a1210000a501,0x493),
(112,0xb00000088202402,0xc0),
(161,0x20000000000000000000000000000000000000000000000003201100109010000,0x341),
(166,0x4a01e000010,0x12),
(35,0x20000000000000000000000000000000000000000000000001a01020109010000,0x251),
(4,0x32000c004480,0x61),
(49,0xe00000006802402,0x100),
(41,0xc01000000000100,0x6),
(70,0x4000000940111008501,0x48d),
(109,0x84010000140100004504,0x124),
(126,0x1120008000046,0x74),
(98,0x8840000000006002,0x38),
(167,0x2000000000000000000008104c104810000,0x201),
(110,0x808000002002,0xc),
(11,0x840196010d084500,0x2301),
(13,0x840116010d086500,0x2601),
(47,0x24008086002,0x60),
(141,0x8e01960100006202,0x1840),
(117,0x108008080000,0xc),
(34,0x40000000000000008000068302010f0981c0,0x6209f),
(58,0x12000c000500,0x31),
(74,0x11c001480000,0x1),
(36,0x600020400004703,0x45),
(77,0x600120000004703,0x85),
(32,0x86000000090c6103,0xc05),
(92,0x20000000000000000000000000000000000000000000000009101120111010000,0x611),
(28,0x40000000000000000000000000000000000000000000000000070d02010d016643,0xc2085),
(50,0x30192010f0d6703,0x68385),
(51,0x160000000e024700,0x611),
(42,0x8d8500000d0a6502,0x1c422),
(43,0x9504120500002402,0x220),
(1,0x4200000000400000000042000000004200000000000000000000000001880100c1,0x3f8f),
(2,0x82042040,0x3),
(5,0x20132000a014480,0x2e9),
(20,0x8100000000002402,0x18),
(9,0x860000000e032402,0x488),
(12,0x121006800000,0x28),
(22,0x20032502,0x10),
(38,0x80000000000000008001821182010000,0x201),
(19,0x800000000000000000000000000000000080010000938e0005,0x1003),
(30,0x808403842402,0x200),
(46,0x8001000587874101,0x1209),
(33,0x830100018c074181,0x6193),
(3,0x2000000000000000000000000000002000000000000000000000000018a0765c3,0x1910d),
(6,0x20112000a010500,0xf5),
(14,0x80011205010f0001,0x303),
(31,0x20482860000,0x0),
(55,0x201120100002020,0x48),
(53,0x20000000000000000000000000000000000f0d10098b8f6707,0x93c810d),
(10,0x2000000000000000000000000000000000800000018f8f6787,0x23021d),
(29,0x800600000000138e0000,0x280),
(26,0x2000000000000000000000000000000000830000018b8f6207,0xc2045),
(56,0x81040000018c0000,0x40),
(8,0x2000000000000002000000000000000000830500018f8f2102,0x1e8c0a)
]
private def exports6 : List (Nat × (Nat × Nat)) :=
  exportData6.map fun (i, bits, signs) => (i, decodeClause 263 bits signs)

private def stream7_0 : List Nat := [
0x9cf8f3837afd2228eae8c2dca17576e05a15487482498956a75b1b00a8ed416a8ec32c255dac03a6b306a3b5603d0b73e8555b398b33b680b1c7307a6f6176e7a66cb17d0cf6e7539f7276083722699c7ab42c8d5da87208e9ae7fc81f64d42e48dbd37a6936a985520d22584f4ab4eb1d5d35aab672c0716676d01638e60fa16176e7a66cb17d0cfd0aab67109f06418bed33ad1b65b016e7452dab6e7556ce41ba13cb306418db746e91aeccf3fe40c0c7aedf7617556ce58273e0dd09c89d02f906e85696b00cedd5c9cc1c7ac8d5da82292bf8e821ca83d0ab0bad39db8ef6a12214af4ab8f51c56558f5ab478b18f7d2d985d2bd1ba7bd2fd17b013c97356d5f6009b65cff33dd071b66852160359535eafce5b3f4a0fe97d235e8bd80e8db6ae8dd423c7ee96d55b39a4bcc9799c327fca577928568697e89e99e9ae9bffd7e36056567dbbb4b4dd50264666624ae588f768dd25,
0x405693cdbb607c3c921d33685cffa052f7b452098a64104646ab58e3acf8fb92521d8579c61aa1a913d266c20b4f904913b49e7fc7ede56c1e4929f1940ce1608750d64b70d536c89eaad57ba2b4712305eaac5fcd6e3634b4a214c3ddedde579738227cff58435945197637227aab471cc1a66e8ad1d6bf82f5562fe6b71b1a5a510a61ef2c6acd1b61bd3369015a4f3fecd53374e411fc68fd9b9efc30305465336aad9c689569cf5427cdbb641597c8313cba78d2b099b543341d34a470ed24eb495eade8b902f02b04e39d0643d8b87b40a05ebdc4c8124ed1e2c63df39f2e636e45da8f0ce40d0dc83d3358cc65fa15564efa7babd3f5afdbb9286e70b28e8cfa4dafee19a49d672e4e60d57e1e524524da3d0e903762a09ddc3158d6f6712334caf9904afcc7eca2b8233e33a3d244303233f57a68c7083306a3b55651d493a7bf2d89f409f5c56f4d903d24c43765565133865f38d3bd3beaad9c,
0x9363635568585a55f5336ad0640d2a5265c65c5d266a38e60cf6ce9e124fa5aeacf075a4da3d605dc5a50857e9655bd1f3ace0e343acda66cc38d8aece410198ebb6a76608d8d55b3913423c5218b0636a7661390a0b539a3c5dda150e1f349d4a94ab1b11b1a1ff1f34a3c871ed1f3aab688cf14bd3e4cdace533ed08653654787654a44eb17a739f1637eab3e7ead126ff0575db5e7242944938e3983491b357629dfe15be46aefaf7491ac3349b493a260f0a1ba158c1913d55b39d0a617bec5473b24fbcc08493227bdb0eef2dc899b59b5af77e84f06e56ac715505a595a71c7a2f597d0ab478b18f7985acbd2bafa29a2f1fb9428d782fa5e99b5a3244f68f16330b1efa5699ad279ff1fb9b76c8a6430c4f8ca0670b07e755b84e8db5e644f499b953a5f5520cbc34cda935d1770970b7ab7ef28fc31c45e6140ac4a2e629f1c38ce3207e793378724299b5562279cfbf5bbf68956982b,
0x85a7ead1284e445c2b5c9c7a95fd4ecae5a5a9ed9adacd0a1b5a6da4819bed14eb4e9294273a52b37dd998190b68afd72d2ecd5a14f6ed35bec0c57f5322a51f3b4bb356853dbb4d6fb0315fd2c0d8c96d14a138f9d46dc8bb51a299078d8d50cd07b170f7ab7af7134911b12bf2a32a52271c58bd39cf8b1bf5afd837222168f9dc9b47d798b4a52ee19f19fa90769f84791760192dbb924d0b6a4847ce41d67d24ebcd283e74b857e85b1637a644eaaeaa720657f4d0ed3f082384137a77ee932d127eac038672429449b42daab0f9de9b8a8f08f1913a15a1695fda431e30e0f261acfb47e71d50dd518c6e2bfa16717b1734634e71829d541c34c34c3a59b597ac32bface458dfbacb9fab44dfa8e490c239bf95fc719ddab0c3228b0d22a7738fc0f98f9d421d782315d706c6f4c78478e8246c6aad9c8b1bf1bf51b137f2ad9c0f9b43c20b4f904a4cb009dca66b4cd54832d0da3e45cb6965,
0x42dab41903689b8f189b33b91032b1becf5c626aad9c9e771e061f0927c74b6eedf606d7383e758f08f1b08a158c68c48c7a5aa608e183c9d23134fcae1657fd0fb73a764a8d0b5a7f4ac8250d7156aad14ca96c1d2472aeaa6abef0cafeb45e4d69a5246b38ed6e12e16ebef56fdf3b6c033a24cca78fd96797d493f2d52e19e6d8f229d0c312a55821d435be37184d78f0f47bc7b416807435abc8f8e8ce70cb286b86a86b5569838e342dabdc55aabc1f17fa3afdd14cd6f0eca963658491b359316855b7b45f85fce7ea16d2489dda36c8ca021f50a6cf5246a1a49e491a62392b2514eb38fcae16d26aebd042d22766392b374e918fd509fb05605b6e96473d6990490ea55a16d152d83ac59aa16dfbdc9dfa9fab44a13d79c90db28c70ff0e50b690b4fd5a2509e4a6486d946367b12a85b4c0d39047f07b766edf68520692db3342dac594059db59b6931cb418478e32bf66229b92b369f646,
0x30f4f7a462efb41613811c29bee4f212cc3cb6a557b41d2b847812edbc1ab1e1635cf94a6eb4874a74ac61ea61df0f485f1e16d237c9991da1e47ca5b515fc588b5f3bed30a53768f1ee547a5644e5b654d7a831202f62e630f7863122d755e6d26b11faba63c187ad172d861c6273adc1c0cdf683e7e2942da9f9dfa507cfc52831355617517fa38d6f4e459457060c3d349c7edb336f0c720dc5a53e3589c1f9d56e74c14d7996d56022d639a5aaae2d75602fb2dca38546b8312d270b561b44a168c38b5a3296c2d75561829d543e53b9898b5d5585ae1616937585aaac795c482b466ff6564a16cdaaff26eafe62d67e28af342df7146d903383e758f08f1b1db0b8fb96d48d28ca2ceef53eeb75bedb78b79a1ad428f08f1a15da430e31eef22fdbb8b48bda32a709e430f49f13d72e98e386ef333a6f8bc8dc8caef55514e7e745fcc97e92d907d0d6aad9cee4f31b4c3d3e,
0x1d0185b00bb8cfd2f4af3ce52c16134f187a3ba36f785deaac6f689d34f9be9b385bd5bf7a95b3d9dad5be22e22cb6363ba24728cf64a955052b72317fe7405ac617de2da98b58848045ae868f9e4ddf7a9865854807a1556ce686ccbacfcd0fe83b69a59067c5aebd08610ef2f7eb9f6c57f78b6177987813c18c3b49acda02e8ec23da0dfbdfabc3aece28e410190e6263c3a623dbf043f4a9209af542c536e16ebef56fdf94ef0af0f8a390e3c3a623da88287e87a0f1cc87657ef373879979518768720921d699561b41187a4a54a74a35615fd4c1d9bd9aa1c9f51a8c3d6705dda4c61d66d01611ed06fdefd6fcd7674ae105a7db9022094a97831ed787c87c51177a29ba7b2bfd2b69f687811048e3c1c9ada1bc2bc38bbe288bbd55b39dc9e216987aeca7d1b2ed95fd4c8f9d0052853755670970b75f7ab7efb214be43e53fdb4c4f90b158a20b4c83d3843b177aab6722c4b6,
0x16c5572f1173cf15a78d93b5a5f569dc9721b6a92f1aab33e9da98d4a23a64faba65e74cf1f28b2727db27629446aab428892ecfc7a732c85b7226f467feebf8efd9f6297d15b7d8f8a2a5ce3811b310d6a6aae9d32daaad9c3b5493a7bf2b85bafbd5bf7978ac2bb436fe88f2ab51568db1b405447bb2c834a79e09ede40ad6ace9a4796ac2702bf4b1a7479486cc6bdb63744511846aab671c659159b09056d8ced567d674f2ced6a8e3b56936a989121321b20d44f3b5a3d53db891415a16f17b8d91f4f2e996a3981ced6b38ab392a33f556ce646e4aaaca98b45e3af98bc65c6c55da65cc67f414b62f1da9e5a0ae3be6f96d556ce155b0c80a8fe1599ececd682796797556ce2b9c6973d98acd01004afc6145dc61f19fc317415a62d20121b44d401a1851e562d3e3a61920121b43b2bface689d3524fcb75aabb76ee1788b2dcc33d9544cbaba9862ffc16b187,
0xec66998d59c89955911ab39ccb15687a4bc79df4b8e87a939dce7fe8ffdacb6d0728231ecb45ce37132eae891317b19fe0c3f405acf8c5df7d59cc95f44be9cd9dc87d91b26e818fac82bdbab5708d556ce72154ca3e6f6fe118c63bf68b17bdf21ae7fa1daab9790f72862733a9c5764fefa90f4f4ccc1b1ecc6cd1969d0f6aad9c3d330b722b8adcf4e901847a67b26643da5f9607d1343baab21ad33ed3a65eaf706d2aa7bec8435ace21ab459e5b217e655ed06cb4f6728c2435a2f1b41b2d3d9c09435ace2ae978e89b5490990db14978d6726dbe5572bbb666aac8ed6907b3812c2891ca4aaefab35efb5a958a4723b5aab452fa3ec7c42b2e71c1dab3e98c372ba65e74dc9942b3b2731a99076aaa6ae9d3ca5b155cbc744daa484c86d8a4ed697e744e18581f29682c23db42ba8913b561683db1aab978e89b5490990d906a279dad45495b9f0e5164e4,
0x2f0688ccc43a9bac6f7b3beace342e89aa4ff6617fed68cf2f2d0bfd556917c196596237cd24f2e586deff54c2c7bd958c695290d0ba26a90b08c1e62d6fb17aba5695a9efa4636b38e9a9270b7efe665ea3ac8bb51b46cdcc0fb189078db8eca5e8c1a67c03a68ad09068c1d55871fe3e18b1e4eccb4637b5cb89b98b5fa385ff07da8e45e17cd2c83d32d93e01c634636a6b7ec5ebe7be388d1bda68543bd13cc349dac5e7faaad7f7dd1d7f63e4a211cb9f0cd443833a92da1d55da154becaf44c585aa484ed2c19642c215d2099d4c52c5637a735a49a769555b383857a637e0c0a2a52315b4633a3de615feb21644e39f1ae9a3fac58fa0fd8e99d5a272c6936a9381213549a6d04fb07c75836d46c0f22e41e94b5fbb983d8cc65dfe4ed7fa9805a7e107166164a104b2135d46c83d84d8dcce33aaad9c6852afd136016a96931611738f721338143b483d3990e49c741369bb1f,
0xff533ec5e9eb9cb2df2a33d95a4669efb217e5a8f0a4586e6d9e3baba6a9ce0479472588d7d9cd6e23b2415035ba9fe63b3fd67ed04f646f68cc83b77faaad9cd0f9b1f012334b7c523075a2c8ed6a87b2c23df6916433c772fcb51ac42c37363720c8f28e5732caece6c703c3a24e64f64d6a16c75559fed0f9b1f012334b7c525a2c8ed6a87b2c23df691640bfb0299d7e5a8d6c4586e6c6e35f1e51c8816e672e7faa3bed8f3ff3b4f668e1b86f525590a90b09dbb51b0a336e6e2560447963649ec9a5128ff25750180b25b25d1df50f7fa965cceb63fd4cfb56a99d5a16ff5a09ece7f8deb20edda3584b149aff568f9efb086f6aad54a2ff472dcbfd59c55d2f6858c6accce9ab8de552d391fccea17f602418c6d55b39be9b99bd11a4e7d06764ac82b44c7870c13a65e732e55f7a23818d3e169f8417fa3fca905a4b24be48f8bf6bf470bfe0fa7dfd8bcbfe79646e5f798,
0x122ecb6c9ec66d30c1d66ea44a38c20b4f9992843b7b6c6f7b2307556ce1fcd1275280602afbe3185349a16d6b41b3b54a4d58e8f733a614717a230669534fa08b9245d53e8a5618ea2a4b5aad8c299d19ed3eff0c2d6723decaef5f12caee29f35e45da8d8c483c765154ceaab7d8ce8cf69f5ff209935349fe301ccd2f721df825ba649e58f79cccb6695152f950a65ad56f66642f7c8be01feace47bd95cc2df1adc5496b68f185be58d9bddc4b2bb8a7d99a8e17c83ece33ab24f3078e7c3b30c2d558bdda1711f0161175548f86ba59030779f98be96a75baaad6c0f879288ebfb1fd556ce6fab689bf31fd6f3cc68bc855315c4e18414799c2f38f62f6b72ae8b0bc8779dac81b8bc58ea3863520daa5fe21b43d62d619185177df555b386aab3fd867907dfea331c84a7a62c21b1c0973ab93860ec75204e9a0095f8c2fbcc75558c4da45393a6612ae7faaad6c,
0x11b478737c5ec5f8f7b2b98563a27c287725c719adccc0c29f08c1b42b2100586ca59fd65fc3c9df5582b1890e93222d8ea6e66060cf850184c842116158567f597d0f24616b38d2311ab262c2306d534fe41b1baa91320459bc8f460eaae698c60eb393d73b2d2795eaba1452b2fbdf7f3e98836b6faa2966e63ada1e276cae36ace1a349e65aabaaec7870293d65f73b2a57befe7d3106d634a8f25c8b2df2fed34efaa3de616caeca6c16f66a1a7bdf56fac8693731d2234defa24e7ecaaeaa67f7daaad9c1c8f15e9a4772d271b7dd64b7f475acefdb0b6511ff26a45a4ba46230a3069e660da342fdab391ee2f6702b3e2c2b25d32bb58185aab4cbc2d8b2bc757ad0ad3fd8b45be12094d7581f71edc1b431643128c566307556937905689403051c2ff83f6635862ead0bf635b2fb8db4efa1b79e4b9164d1e38183cc534a323deb66b6e36a5611838f785f,
0x3a91833e1f856e989b916587630b59cd98ce3c72bbae158183aab6733fcf85903061454d68b2a173e20f76362f0c2c7bd95e5cad78deb3dc346d59c1c5fd84169fb3b8ffcb3231243185c6632a9fa00c2d671c2719d5650184b97779c755690e30b53d71b65baffafec20deae5ac7fdec4624878cf1b555b385bf881832f31d30b1ef65797237a30a800f153865af88ddb960c60e9495a15842c2be2cfeb0aa97f3665ed07a8616d6691d98a878eb5ffcdb970c616b318ccbbe39006f6b38c83484169f5fd209ac3cb31bd6381e2a70d0a711b9c6b25934135498ea525685b595261313b128da912a6883d59cb666319372a9ad17c71510318c6f6b38796b26d16a966104f661854041b96237a3889bff1a6548584c755acac654185a9eb493a7bf2b85bd5bf7c6d9cabfb96f7c6bff19e30759c8f7b2bcbb34882f62bbb5b662a2b1c6d46aeb4ab2bb434a8d2,
0x46cb2fa665908bc514ae4ae7bcf6051e92216714db0988ffb67c8bd480c29eba654a97aeec2830654fa3c43075566852f7161c47c1064f5741ef8e28552647f1696045e227b505501239183a2eb317ccb2f5558bd1b665a030a7ae996c630a5468f313597c0523d758640c1dc4b72c555ad04bcd0b9962c3285bbe07c3a0ec818320148c5f66fe20cb4bdf1c508ff902b12b13b2c8e88c2d2d2de7c2cbe2307571e2f282eb75670bd99794a65ec5831ef30b7ba69152b85a3cf1d651b555b395bed0aa9a2c214bdf2f75a5bcfc46d11ccd2ace67fc529f0aa6b45b20a82f269347906cc2917ab38685e9b452e7fda0aa69f09ee95190d1f46d98a84814dcadeeed00d2a3c391b1a665ceccf5adcbfb082bfe2ff7c71fe7765fb3c462487b1278c7aacae6163dc61428b7150ce68f6e0c19f0add4d0b6b0b0add99ed4385e446b7555b38e9aa9a54848ce68f,
0x601996a98bb5e20ee636a270b0a8cd2aaa92f364555b3937a5e94d2cb71afef31dcce28ce419f68955927598fa0acd56d805aa5a4c716bb8f330a43645727666ad4ea9446d1cd7aaad9c2df531f417aaaced2a2b2fe7537f47aa14561629d35f96d4de55f65d0db969976bbea589f97957d97436e5a6158aab3ebbe8b8dbdebcfb73bb0b65b4421ac4cbad79a4fa516f4ad9adf6f47f62dd6eb76529976358aab3a8b96cd8ccbbaab7db75fe4d9ae5ff6ae38eb11a6f5a27d05da5beeb3e475d003413358dfec69cb56b15566ff6ed6cf2d32dd2f58a64dfda9c25c2dd7deaf29d24e9efcb9875e97d2d8d26537779af4b27325ff294d2aad9cfb3d17210e3ae3a6b8e414c15be55fbe8f343d959a151ac4668215dac860cbcd0aa9a2c2148a52f7ccbf8650f7e997b323064b063def3cd26a1aa784d34a2a352b01df18bc97a997b453de797aaf8e28555ca8cbd94,
0x3ecba1b72d30d7aaacfaefa2e36f7adced96d15e3f4cbac6913e84366948945cd3b7db75fdbed59c7ad75174599774974b2d77af9457b13f165967baa939d5cb64b4d387eaab6722a42390e6ee31a5ec2d9cffa08d53bb3f555b392fb095e083f7dd7f2e0bd727cb7e63fd0ed21b18264f13a6c868b9976b56eb6ef4a55bccab79b5bc4b99d9a9e0d49b5ea21527250b6a0f91dd134854a5502b2aca990db7999f96d58f62f6de667a94a62fb9b4bf62de7991556f00ade667b46a6893f4c9da5464fd556ce4cbaac965cde8cfb75fa2b6bc79c1dc938bccea68c38bd13017cc9db77c6c5b4069f96868ec4b4e5ab5b34a1fa9907ea393f55afc11b0096d4797102de667b1b50b0f005cccf781442a436c66c8aa2969154b29191d88d3f300b54c1190dc6eefcc963aa7eaaf4cbad3575eaab67265dc6fc57b9191a6946c5dac8af555b39e890d769,
0xaab1fabcf5af125aef5ef625b7e4f1af1717638be60d5eaab670aaca65b35f15b3df0cbd4b6aab673f29f98c52d77cf7cb78f7516871f6e3e697296fbc8c51c9500f26e4657656a53aa67556fb30348bab8199e4eaf6ebb9c23964fd23706aab67265d68277cb7ad27d9437cf7cd8bb85b3f16b97adf1ebcb959e5ec62956253275727b27f4ea44915bf59cfd33405387a79cfa174fd4ddb18edd6a69d93f555b3976edda68dd7be9f99d92ab7cb533e7be6c63c5da00845bf5ea7d77957d97436e55c7a428dd0c21ac555b38b15e7d77d171b7bd6e76d784fb092ecfc88f95f9976d96eb54165f2266c9f501e0fd2fb91b831385914b62eabb187f6aab673064a196b45a98b77e20b667b483b5979e02e0d548f317609996f33812dabd0142ed2f367ba40e291e62e1fe51e8ef06ace19098eb0c384a5559bb5b75accb5cba4b965154ec4175ca4939205b27ea9f7795,
0xbe643db162ff0845ec5bd7f4d757145a4d9d965f962339a230aaad9cf456d14a14274dd96f95ddf0c53dfc7e08e413e9dcd83cf5e7f959c3f9faaad9c3f1d4cf596fe60de87f2f96ef8d968584d4f09abfed42c6307f1ef30bc0215d3a03e67cfd5770bfc1ead5a3bb50c8d1efc02175a3df88858559725c71ef7b2fed149fa9dedbb4b5cb6f3feaecd28149abd556ce421d7a5f6f363a63aeb8e414c055f5be58ed9adf67e8bb68b54d1836d16d3867c198430bc74a1e2fa00b08b9e2499daa5d8349305673e9192ece607d714386a9ce21c04b1d851a78bfae94317333560354b06aab309b04b370670f185c5f16133b359715c217116c52f9615443fc23045bd6fcd04d0c57c616b38a68a32bb887c436cc60974c84b6f99cb718c1d55a32710668a3691678ee58b06aab0522de294ee4b7d84da2da71bf11a7ebd94c5c7792d266f426affde2ddcb509faac8f17da463df319727e,
0xb13f2fa2e36f7adcedaed96286870d7c130428892ecfc88f95f98155b6caa1baebc4e2f298853ed59cf313957550f104eace7a229428dce805825764e3f375a95b49b77acac6d336bed624de8d89d588f8464a0a974ff0fd45f7576815567e36dd6ed2d32d52d7c42d0b96bd460984ecb75d7a5f4fc8132eb3b4ce8a89bb5982aad9c8a72bbbe168b55d6d961183c5c985a98b77ff0227069060bb4ad1022561357ee8c67244581a856ce28814de66773951dc4333cbf30766be2bf391a69a55562df2e5afaf94b9c9d56e676de738aab67311f0bfbcca8662b386df6104720d2b072b3d9a1fd52c4243c307b02deb5ec2a3e1d99841823077b0c2d33ff17fcbe45ee43d825854d1a4347bd18a4d8c2d651a449c432b1e5cc87ff0be460e9857b0c1b43afeb4fd1490e90aefc2ea88548ce5855b88bd3376e3183a17b179605c1aaac54a5ded83fc,
0x2f8946aac6de49f556ce1b6925d558daf62aab67312243aab1ad920d558d2c8feaac69247b5565888eeb3865a47359c329237ace191916d6718622bace18d90ed670c5485eaac62642b55694109d55b3861e42355630d20faab670c2c836aac612413556ce18398d5562f71f7aab17a8f7d558b9c7b6aac5ca3bf5562df1d9ace1659cd59c2c707ab3857a37b59c2b563aaac567cf5558ac4ceaab670abc616aac55a307556ce155e22aac55214aab671c6f45558a5e76aab14ace2aac50a6caab141b0aaac4fa7ea342553051a129cc28d09449d46849fbea3424bfb55db9a6fbececf2cefe2feafeeff220a22ff6b04e97b7a2e3e9b9ab6a904e7c58beab9cd40cf6b6dc43cf7b70cf8cfac76ca5e359cc9b0a74a667634a9fb2753caba1ba3bcb9c9ac555b39f6,
0x5911c86e92d69dc9191aa077514b38ea61a42be082a5c96dc9a34c368c36605ee3b753a1d4c36aad9c30b57b5891ba5d724625500f3e30dac25be556d30baab1a0cb661d9fdc9f4eb5fcf9042aebc73895467a312fba342f7e41479678c8be68d09fca7c645ef4696f18a485165eb55621200b7cb7e8d0c811822c508ace345979d5599f4bc6b38bba5db59c5d92e7ace2e896ed67171cb6eb38b825b359c5bb2d7aab2d896ad671674b4eb38b2658359c5892bface2c195ed671604aeeaacafe2955595f4ad6aad9c57b2b1aab2bc956d5595dcaaeaacaca54b59c5592a3ace2a6950d67150ca76b38a72533556535295aab29993dd55b38a621355594b512aab28f939d5594549aeb38c9134d670e1c97eb380b12ed670dfc96eb386fa4b359c377257aab1ba92ad558dcc94eaad9c,
0x173205d1da359e52de643573e8d3722185e51b65b65be58cd3e995026588c2c354c0c87a36a3490c63b4a52cf6a477298b7f35917f97fb30daab670d275e07e10cabff22a3c232f9d66894e18d199dd30d8d53012e3284a05e45eecbe8ecb8e9a7e10480c87d10d29d12f9294550ac79c5ac65c85a2d986d55b386923469cd8cdcc2897c957fe431ac1cbb998d1344c83d6b986ce4bc48b7fc91aa21e20d16d166474c368c2c729131c6078ecd1b36b422bfe39550a8e536b25a5f75f2fef1e6fe68ce395109005c6617536b25a8525f7556ce1a4d88e4b3a6457bc17e22358e5584b1e668e6c68d7b41caaad9ce617cd25d22c1297d986c8c3911d427ba96ef82c30b57ba0f37d94520cb7c8d4c0b19748728a54b10b9519b46bdd556ce575e39a36c02abdaced07b2c8d639555b385bf302427d77d96e5a9d2e37ba92ee4a7159dcfc3a8b15ee83cdf65291b4e98b6a5269,
0xba931d1798a19c5335a8858f9b8532da8b1bf75971caaad9c3471a46b273a34cabe10e6c6147f2d6490ca4acc72531295cc108e8621e09460cb646a94d335a451c872ace0c196cf0dea1b86d323559a41c0b889ce93f9335a32da41c0b88946bba9b3b32da323ac59139e346b4617897e9dd45b32dace186e7bace994d420b4fd6290190fb31a21a25f246475b88f330da349b1a99923fbbf98e504b42b6dab3339f8de395151e11a9d7625fe39555b38685eb23178a9896fd07a9adc872ee37351cc8d32af81f9b9fc8f0f5921f10f107063a32a2a50940dd483ff4c9d43c8d59c34a4b2f98259899c11853c13c33a5d7c0eea1b05d62c2cb102867791d466ae748f31784b05f8ffbf4cfea2aad9c342e3e6469957c0fcdccd89e1eb221c721cab3904b4965f278630ba82cb239a365bcf22e3ace1a4a6c8cd165c7cca45ab780531d32123a8461a7e1948d59c342cbc73,
0x771774d1e96233fa4346ba3b347ab8a3de4b68a4f25a979545d9b779916779b40758aaad29b166a6a68746851b731499a08b294da1cdee5b5a369174a660643cf0cd06aac67ed1b7147b8bc9e4fb307ecfb232b2c3d29bb44074617dd7db341aab4a2d22978a8a9e541e3719e99fc59c2478267f467e8072b6a97f116ccfeb4e3f3e4a2dbdfbe39d1f0ccc74a4cfea64ccf6afc71fe64e461ba5bda1d00f49e62da35666e466f5f1204cc5c8d5563491a65d67e13ebb6d939d08652ed43789ccbc660643e83cc2484e31ce862877b09344b75dfbb78e2e9bd529a66ef6a44e3067666b3c37a1b4f84ea5a26867b7a297b95737bba473f937a8cd6b151ae8a64b6c264a54a4eb643ccd6aad1637ef06f58ad12449ddd119caefb469b1d0ccca4798b2b30a348b9260548ccec85d4e334a0cee8713bb1569430a696236eca2677525a70a6c374cf8ce6a91472335571687597c61913337a32d889,
0xa3423d34f28f2cf191a7d1a11d42b788f65362ccd0e624bc6e573ad1b8f32de47b46b34a647b28b73b48ab972c2662baf0daa23a0b2e47828b65d62aa50357959461c13dba5933fbf11ed235cb7cb6c8c47a8b72c461b5bfa3c19dbc088f6a904d4e516e76914cc4bc4e941e3722d99eaa5a72019acd559a351aee523b41eafe6a74685ea735cca834b34fa4135535346b945b9da45331511d0f04f0cbae43ca075e69f59174766ab4d82e46d86d8ee4e6a6d9344b28b73b48ae566625e323ea23a5078dccca7825d66326a25091b47bdb8d4e84864348f4926a756cf4a66a72672381393b94b95a40c8fd0fb32e39990a35d2bcb6b2d7237b34f40991b95da6534faab1a1a9ca2dced22aeb9988b144745332853c12eb90f19140eccd4ead9cc851ae91e5b596f88d3cfee586a7529b16747a786697556ce4cbacfc9792f5283238cdcd06e45a2687b33fb959bf98b0d1e94d59da1edc56651ad9e,
0x2308af9bed1bbb4fc20affb7690190fc8eb75a25b31a21f246fb43189344dfb9bacc0d329bbc89cf1e2a912f1fc480e949bdd4a2105a7e87480cdde8dce1057fda7e47480c87d98e87512d10f92375a9139e1e19b9d444cffc58d1da30d32b76b75a03a0c9e43747ca359a8ca2e139a8d4a6c59c439e19b7d28aa2f44bfe78731721ebd7895624d1aba7433b109cdae44e78cef54e2e9217211b6903974d4c5edd79456d2e95e966db1b6d244ca1a7c554a10a673721e6d7525b61336e7eba66a36feefe6b9250764a244cef54e21721103e7db75e515b4ba59a57b6d895353b48b04903d23de515a52903d55b3869cc2f5a4b347f41a7e3fdae9afdb3965df8f12e66c167dc8334b6c3a45c71347a34a111d6f4bbd29e6fcba979a01c919ab9aeca2dced22e84e60cc575cf05a9ce934640e5d6cd6504a795998d35fa6a35f989568d99f205210f2c3a99929e8d486ea91631935da8b3989895b9d357,
0x14cb3026e78ba8c2de2dd675e692ad6b2b2c07daab518afc8b6776d0a76f2c3b9349658d26a2cecbfb8b55eba473bbabf7bf5385a313b951b54f2116b973bb0dce8ed4f0cdce1ea313bb9e1dcaff8bec3d4a36a9e504615f859516d7fd19dd8a764d9ddd1e1a35ab5acacf25916a8c30f7f116e1eabf7373385a313b93b33ad54f281b9d4a2e24b9a773522721ebfebd731676b57ee73324745778c7295e94adb1d9d1039ccd4c59b6c99ea54ad6b2a44385ad49a1e4b4dcda34dcea2267fe2c5186995bb5bad01cf21b91acfe4cf651709e3e416aab1a4bcba18c17a945dcc50a6de6fe6a26f67037ef7ea7ead12442e9749fc391d2da1683565546dd8fef4625aefe64205a44c81e62f01e8ad2bd2cd295b62e9a69f8415ff9af20321f98b4794a590f05a923cb5d7e2d7a37d46b981a6592d461c5d377b095f9bc644ce7516dbac8477af129cec237381a90ba3b37fa37d9139e3207c6f91d33d,
0xeb1fc9f4d239ead494b44c369d69cec879e9d0e57ee44e30d127eb0da4468da31b4f5c998b3c955f3ada2b28257a52c938f5a17f1d522721e90279355634c5733828d4fc1599dd9749b6c44c58996dd48bca35ca2c36aa48ec7f384ecf763197495b36da36d327181c8db6a40ec0e21ceaceee8c9efdc187ea3934491089ccbe8c6c26d3f4ce62f6e7f73477f398190f5c936d3ad281b6d240af3d009a3d346ae9aefa35d0ccc762139b5c89a1c36e76748f30290665f51570a7d3250b288db8dbd0311ae8c6c268a6dc64a4c8ceb644cc9ea5161b4c9c1876a65ef11d59401940c331d7d22a9d28065485d07d419f5974d55b386868f0a25ea0fa55ff94dceb1a93865226fe6de306a25d2773449bfcf707daab1faab2f10ee68ba51aee74dd6514ca5d354625f736afeefe68cf4ca8c26eebf489a2dbc477aec539662e9aab1a75a645065ea5d20fa4762bdc8b26e629337f36f05a1e,
0x2aa8b6748a1cefdaa10ded4eecdb66cdb64f8eb5d16cfbe77620deeceadee5edfe2a6899299dd39f3a345bd1500a35a30afc7c7461b7ee3941b934b44913912774944f8cd8e48c4dd67cdb598d1aa29d55d53fb69f4f8db6a165a94bb47f48a5284fee8db5a45446db569e831b0cc59f1d2efae99b1c9189bb488dbcc0a7c736d3e1b10f901b2bb2da53f6c6db556d1927de058a8d1a173351b268555b3869ac991579bd556ce1a1bcd76e3aef20fbcb3b6d939d0a2b14dc965b8c30bf95cd24d61749dd9599b69f0831b05c8db0db1dc9db24f2520687d1ae8a4bee4ac7607da067a11ae8a4becf4c760651ef994d8288d72d767ea7ced82d878b690343e7c3537f9ee7bf59c8898b132d08fcaa551ae1b687e4bd564fe73a4db68d265d636db7a48cc2c56c3fb9749ddbf99eec44c58996ac47f3753d8c136791af197495b58ab8e7b53d3a2946b3d586d7bb7b97b73a93ab9133dda,
0x117d670d0201f5b555d486f428a426e4b2ee6921179b79bf948f0194cd9b6c9899f19fab44cdfceeb3dd845bc5398151532d97a30afc0fb55ae6f1f7a2da07e39eddfc4613e3a9ff889461a016eda656eb3c7407883fe1e48d262755676de71dd959974f0194cd9b6c917cffc448aa917d1f1d6b9f7a2dbb9c41ceebb89d5bb7917d558d3acd0589db79c5d2909ff8898b1155e0e795f648cc3c86e58b4854219dda30b76b75a03a0c9e55ae8d68b7fc155a34f8b839eb7a48cc2c53bbfb5fadfb8e44d27eab3ed1244e26e4415555f545aa2417ad21556ce68944743872133134f97ad225a7f202aa4077415f48f6ed6eb63dc3ac61a149f155afb3dacd9b6c917aafaa2b46d51211e2736f76f6ef73f6aab117942ac5ad1bd9bda89b9f4ab9bddae3dcbdb9189d2ac556e44c8be8e7ce8e7846358065a3c516cbc5dce78ee3562ede45f4b3eb0eb2f252d1226f791fe46245e9eff64f5,
0x946c748e7c70db20f5372267c74ba680b106ec6033e3aba0c2099f1c94fe106e7761b516d1ae32d7e419ba51d49d5c89a0dd514d6ba35a2dc19c36ff1e2c5d6eb6f1413a571687a47913a9ba8bc61b8bba5444c588aa9968c0bcdd4dabc509eaa35b3dd8945ba2e7cade308a6aad9c6d5a4155ac540130dcf78372212f97c8226c79f09b82441ceeb01825202914b339e6910451489c838252d182489afeb4fb43c20a8a7548a68d358fa2daa08d4b16a3fbdc9e5cec3bbc0bb4ef5b948a5ba52094298a3d302609480abbed1b226ccb575fd69f841e7887d95f3e4895016ad3d06cf8d85046981577ed5c6dc89d016a6cdb64f8eb5cfbd16ddce20e775dc4eaddbd006a4a60dfe23e3913661d59d09d6e88f8eaac4e8fe2ae78c4d18659b7163a07b48acca35d869bba8a44d80cf8ea805bb5a1dbacc8cc4eb6e5f903cb1ea7fe2262c4556b06b0cfdc556b3869ac991bc58e64
]

private def stream7_1 : List Nat := [
0x110f4db16a87f556ce5ced00917957cf9a1f9d5b50e67bc4b4223fcbf182695a9663f6090e58e5d4ee87c8b277bb733cdd708b50a87f516b3fac074e39b6877487a8b6e83196e7e86a8772266c5fd69f68784176de7101d0ec94a0c9d1afdec46b73586d435a9dd8835fda0178b175bc5bad0f690d644da7da1e10480c87e87598d12d10f9243ba6038b59fd9ddb9d45b46b5f90d6ae582b73a6eed0e8635483172fc9a1ceeeb16e751aee56034ce505cfd6588574bbe852a6363a363361418d8689e883831c8412afea44a40c65e7d1c280b69e8530daa21fb4a149fed9016b3e577c8950a6aac447cec41285d128945527ca03f728fc90168d8c4de2d580e8041c7c744b3f9465a0bc5ab01afd73b3c60eba5520c5cbf23398256873bb417b9d15fa73a572216a5e987447159a52ad0e538ef48a6aadd66814bc0bbb6f38eec108a6b16e861b9ee7ea443393e318b57571687a4791360360586d,
0x21ed21ea2d98dd3c57fb1facc74caff786ecc2ffa446ffe8a25cb59c8838875ef4899cd6d9a7ba696d5534b498de20e609c6ae5ce53500d6b946dea933bc53ba4cb822a226fa6239103c99ea79677678516c9968995aac99c8cc98d41c98e99d5aac9c49bc9959dc996a2d580fb885363555b9ca62235dfcc77345d27e41da1da7e2d47eec6d1101e420c4b94a0976973c91429448ab22eb4ecc455a68f8536038b56519dd363a8b511fd9fdd140b3169da4515644e14d80d945443d28525034bfb082d3ea221f363657455ace7394cbbabbe5030b7dc6e492a27d503a36d32a26d1a2269fba0cdddb486340b92310a36eea34a385fd01d02e48c428d44daa418b97e552a77665b7534f68d7a0b73b52f0da88b46973b4033e78233baf17e103e48c428d43fa43f8b5a01433a3422f45b9dd8834413aba010dbf90838decc6bfecc386f24ed865d0cc65eb175e26f16eb441a,
0x1832d17946b3f986da4567b3a6a4e444ec4c1e2c60b556305362c52f25ea506306de6fe6f6702507468edbce338eecba648cc2c9a4183ddb7194546b305a34a8722dec579b96873ae46966c37f58a8bc1687a994dce607175185bc5bacebcd255ad65658e351a7305cae7a17c844e1bbc94491e9479678c88f68d08ea15bc60a67a47b8fe66f6ba6be47b556ce141b8d32289aab11ecc8a0c8e341b91449a1968a306e167d9901e8edf75185f6c8f6a955a1ca24a26aad6637e247b32283238d06e54526868d667ed0e51260b556ce11eb8c47b4512ace471a0dc9666dc4d0f6e46b46178144d520c16894fd14f491ae3161b651710ea5fa557fea6bdb9d7ab3ff5ae89b10710f822454ca7524221df187a58c49831f04ec6b7b528a18a6bd888c148a997597fc6f1a8f1ceeeea6e16214f1eaffee5ce9ffa0328d419bbd88388762390f1e18a2c413c7a1e984f651,
0x383f22af30546b93360c09b1db25204f26805e247b3bd5f94e45b32b762fd455e6fb3034ca75f2853a93ccacc16ae76894dd6514ca55f51124c2839ffe75dc6de32250747765d23225075112faef2afb2dcb51288a4caeb0f1930a0ddb79c7765d3f62af661ee9e9ca2d14a35fdaaac142b3fc193957d558d1b5780acd99242c5fb7da8d8b14bc94497a9b79bf9c09bd941d520c5cadc4a3ed5ceecba51addb6514f749951123c7ceb92c45ea6a26de3c750a27765d2323483065b6ae2f27aa8d79d30da473526aa7541e3a9ff4616ed6eb4074193c86e46b4bbf8a922d8c8d55b3855ed0eb141dfb8e51627ead12317ea449159412c9685339d9ce362c4513893921ea6537387ab3943391b94e059256968958f221b5d19c68a1c65e767784c1e3a09981cf994d854645c9468cc92164964d141c44d13982f3ae4b117a9a89b7941d55b3869d6338eee48cc2c9a4,
0x37987aaad39f16239113b448c4ee9b699d939984cc0832aace4297185eb2428d0c9826c9c959c346bb7795c0871a1e6a7da2c419d6bf71cafd4fd5a246245488bf3939c5225eab1144e25f84836c55f435009d99d7a9c5de656427618afdaa50bff4ca55f522676b28a654854c0c87903affd00d0d4e4227a19b5520e4a86d2af6650dcf0534cff065f4350e57eedcbc7346da7cc58b29e49d6aafdf1b648f6eb6ed2afaa214897aac589053f0db5a7b46ae9bb1c8e4a98bdb8f26f28acd1d2be60649d2cd10db66daa11e21c3eb6738f0cbd57eace1a1949659efc92887727ebceb3b3bbe78f87801959c34fb165c90a0c19483172a25b713bb2e946bfb52fc7765d3cf70189fe48c255eeda0c93360c09b1db2520687d20c596d3e8a6587ea0ca34d6157947991957d1a500c89d0fb50bd423f23bdc73539a44cae93cabeb9c6fe6c36f28f,
0x50b1a44e20e41cd8e1b7303f693e943db142b3869483172743589639a1e094eec19f8ee60905e9cc57c88695fa64afa9b3d9a61c5e4bb66694ab7621ca7104a00b7c8551a3d6972c3e3464c64ee4daa1af9126832b3868080c3292cb92141a158d9f38dbcdfc78c128196c889264ff8aaf3af6bba7f464621c1955642b1b3e7298a14ee8871fd8cbb65eaa1fb43b4fc2090190fd0ea25b11911d32a59db28fd472da1da7e1057f480c87ed943a8969664476ca43343b1fdaab1a0f1c85d5eddd0e7856fc26b67d677205c90a3588fbefb68632d34d7226d0f283ba90d6b5c65c78eab14eed0d6b5c65c6ceaad9c9cf30d8b18452f357b3f59152212f9149b089be7d1c20c531118d9f3a21ee850ac06d4a3fb3bb6c49f065202b01b52c5a914eedcea4f9b18da8fd8d9d18a768d9d2089ddd8c80a0caeb0240bbb6f38ba4eec183c70f200b6a99aa09c36b44825520c2b8acbb034e,
0x111278f3ff7b56b9ddd3da30a2dd00ff220eac71bd1b43604a535df94de2c8bfe0fe9dce28d6643dd64f620f5cd5b54050832264dea6a281ddc43f394c51accb656b8aaa9aa648767ea84f1962de4b287ae6adab1fe0223324724940fdb93fc8d53f53e506367cfa0252c4c36ca280cbd6b942a0dd09cc6fb0568cb286dc8c2832fb6fba50ace4e7c58986ddfc1b910e1c9474ccd873e137284439f1fd2913ca0489cfee20e44da7d7f51567557fd9850a285b2224f1ef63bba7be956bcffa2da30c41fd3f86578de6646de955b29062e545ac7343d629dda35fe1e151728bd95b2ad87756b83055465ed947764df1fb3bb3c22ab59c3f5427ec2c4b45c229dc77710fce530fe89b9b3e99cb105dbaea14eea31b6632b465a35c70e60897b6661367cf8eea90bc59c55ad70645a937db2a44c9c61041959c9cf8b130d3f5c555898452f322699928830d844de384a110e7c650a,
0xd360ffb0ccab675d7d3a9e9a521b1b54db4494471c90da98758a469c6a7a62855590149677aa66668c9a651663edc975e8446e4834759936069cb224afd866555b38a6e9449f232372554c6917cd63362ba8a342cf28f1974aaad9c94d8b32f5531989ad8495d69ab9929a812ecfc85112731e8ae174af97adeda853143918ebd2353661acdb8c87dc94a6f6aab4a6c599a1cc4b3e84d72ee171942ba5a8359353975805619995a0b73b48a5fe134c0dd2ea2e5a8ac7fc77bf1ab79939752f3403cf8d77416e773148ba8d09b974ab38695d6735cc697d2535b3acecc9c02a306ec89535598a98599c34228d7a0b73b75e662a6aab6720954c5a2e916014c87a54ab64f6d1fa280546b80d535558d1aedc75de5efcbd4d3f1ff1dcd7e94f204e6a7b896cb73641b3ebe29a58bed22be1a41ded46847a45ff68434835010c98208e9758a7c63e8a6,
0x3314ef82a0f96c25667b7732a2aac684fa327b948d00a8a9913ccc1229d6e2d46d1b92240a806bf2872a17133f4af9b332a6067d042be7b72a1a5d5143cb46ab8a2952df211f07b59956bb8f28d39e624aab6714c5a2d4e18b95839cdfb3146b9950bcee32853e3d9b336fb030c5682dcec36998825558d329664fc8273e4bc942dbcd82d1e0aab5ed2fa248e922f851769bcd9b93a9bfbee8998eb5c2e1cd8449ce00cd4afca2a5e2743cec2da0f1c73d89eb370288cdf9020c6a27fda5c7ac80d83f9d4d3e90243e40731748e9ba886896343c925dea28d1f5de55f65d0db966c42224cea5a1c12e6fbafec0b17ba11118ef4fe5a35a8c71d82055c96979602555b39602e573d292c2350fc123331d79191b92aa6348be6b15b19125558d26f467cbd4e6a21fbafe3c1b995077e5e393e42ada83d45464cc4e08518a41940794804361ba64f4e,
0xa625e6a70c1ecdb8db3a7c1b637e6cd2bc2559c5a2ace688f169556278496e36ceb48ef0fa6c7c67dce1a3969451ea32182ed2b484a59d525056ed1239aea7681afcd2be63cd85d5806cab4aab7c2be0facb545426333be57d4547383f0aab1a2a2ec4a16ecdb16bb8f36d68d75f555b395b57cab2a625e61f29c316e36cf6621b680d6d4684f091996e36cea759886c8d76661f7c00ca92df6324153a584abeaaebb693e06d55b4e0dd886c1f59694ad6d5563454159dd9b62d771e6dad1ac36aab670d0a8d4c6ec43e54159dd9b62d771e6dad1aeb6a9b1f2ebd514698ebc8b7a64a89c1bb13b77618b97590a65556ce179a98aa3e01f198aa28d1f95516bb8f224cf346bfba2c6322ccfbd13e79086e65452fc9dbdaad7d36319fbaae5737e0e51aecc551556ce4c950a62d16a70c5cae6fd99819becf64a96c373e7c995558d09e,
0x506d6db586b484acbd1ae54673f3de9ee2511aecf95b04306aad9cf332caf7095458ac91acac4f25a5581c239d586d59c74d55968bcdb5979965eb151aecbe73e9ea2361b5d9f3b60d6d572be6a8b117917b46bba9ac3595682dce998999a8aed5123427f917965761c6409e333687b3921508d979c55825eaab670d1564bcf36f662b3925d9a1eec68445eecbcfe6b06ed5363e10ec41ecd475b6db6076774528d71627c2b2aab6715654c4bcf36d4e3a776f771995b8d629f0a35ddaa2c68445eddccfe6655563497d8e9119da66f554ece5a1d5075b7f627d089598e1a35a8e4840a74e6661b1ab44944bc472f51a0b95cf4a4be0049baedd204a34042892f17cf48f96f168f3db3025558d2652fbc89bd19fc8dbf9645e3e159942988bd58ebc8c8dc95b7bf358cd8af228d2655b18a495f2d212278496e36ce1b234e37d2bccaaad9c,
0x16309bad2bb93c78179908c02986dc08f1d89f5fd516a2a4a6bad8fd6feaab6722c6796fa3c76425983a8919494d75b1f8dfd556ce1a59cb43c58dfd826c20968b2ac3ac168b57b8251b8f2778fc5bfdbed0559cbb682999e3330a268ba9717bfcaa46ea504411075b20ab38e9afcb532a8e5a37f4a2b71f148d175b402dd4ceb9e2bf3bf5bf69f8a0ff62feaac3ad745badab397f3a6ac9a2c717cba73a93ad544d988dab486073ba803a3b876d9a8f4239b3169bfab3868d49d77d7ad1485fcfcaa9ad162f28d68d3587583163f13c57ed7e77ebbfa8717c3a3469b893a917980d9dda4bfa8d0c5ac1916698aaac69d22cf76dc10c9b05ebb56d492fb1d2234dec9cd1bc82bb4b43d9c980dfc7c67dc2d2b31b8f2922e9b468b98b0b107659fac3548635034fb7b17b74321829b25ea3586ed354306ab60c127abe687592d26ff05eb6a847b392a327abe,
0x100df684682aab672b17f1f457b2f32783646b419969df3911654176eba85fc55cac02b43a3493d5fff4aec33c7237f555b386939f1e642b934906caf74e708a7ea5e77f211c91becacd665bff6e417fc7e5483f61f586824c823ae3aa95ff8a6036a59dd20b49d0fa9045691b6411237f5168d4cdfcc48b1c8179c1287c80cad423167625561e37a359e571406929a30d20b9a1c6028da80405670d2c0e11ceace95a830593b770fa8d05e72860149eaa551dc6dd1b505d7687ef90a3458dac562581c23da4d21e8ef94eade9da93ae582427a942340d9e7625220887ea42ace311e55f65d0db966cd1af9d46256b9579d6d5a445b68b6d99dd40d7a97a77a33a53d7be312aad9c349cf30db93a733f584568b423222c997cd44118db5a3108848105d2c52bf6eed8747921c53da95d9a52ad80dd88729c412422df405468f5a5ca518d193193b936a86be449ac4a361,
0x1e13cee43b987bcaba1a7dce0d8ef4e8470f8dd6edede2ee2de78baee709758b5862d27e36ff24511e1a02a91642f383581c23d50e96ccdbec0d49556ce641a2611ee14be3c86e46b68dabfa43f9b0fa4aac38617693c80c85672c0e11c36825aa27cac3a55d12fd6fb5480d6a3ae8651a3139e8a49167ff02f7f8aac3b8f46bb6f8a555b393cee13d987a7cc4aab6725e5a26dd5ed611c59c5ccfc4beac17bb3c91ae6cdee6bc744747b76d539f6d9fc555b3869c0aa6d0f672f6b7b1f3f056770a5e59f9217c2ce791f9d78d60bddb6aa35cd9bdcb6c9d08c5edcbd558771e8d73670da746d5a445b6d9293d38e8ddb4fa5dbddcddc7f1556ce1a3caba1b72a93ded14bb18652199e52b6925c2978be3c86e68d3f36e560aeea45cdac3568ef6a17bba92f517971052fb1d71d320a82aab670d104c4c1360616e77f11639057b2f33c86e279194366ff,
0x93ab2a1e11e943743918f1c34ebbda98160d636da35a8e32c80814de53976e20a74fa44017af6b038470daa9106ac3a57556fb75b033aed99a31a2b95a92aad9c595ecf3ae86dcb0a370a822fbac371e5c08cad1a8d75420605b0fbdab21149b5ed468e9f58aae25eb038470d89eaa1d2baac91d6d665d758181a92e5ea2f75a05d1ae8a70170ef6ae6b10741ec3ad3ef7b77bb7b92f5558d2e2e0de4a49eaa5fc5da74f369215997aa05da1ece549ded6f63a97b77b97bba4865d2fd2b0cbc5db36a4a3f71673f14976fb6fffa50bd8bc9fcc32aac6971e5667f3241673f32f52ca92b0f1bd1acf2b4f3eb173a4aab672e15a84be8db3ca928d072e02cf76dc1360bc80fc4d8f9490f562acbb46deaf9966619249e7051a7e39eac5597924f2c0e11ed04e97f15569b346bb71c0424cb36abf19f5b654e3ef3a777376f7719e555b3868c4,
0x145c9ad4e3e51a16895b8c9b1429d176939576b517ea7051a458d4fc899cadccd86a365ccae63d3a4b95563479d74f1ca63d0ba9cdaa878172de9b880b44adec8326c508a149f4f964a5c7a593a4b95162627693a586d3a7b578935c8f39cf8455ca60b60d1ff9b5558d381f65b969081da4e961b611ce9e3e744488c29c9b52a7471b3588979942d11a547c47ac78529f828d2a16f4dc6710518a928d1e55d0de964797747e0d60c8e4e514e5e3eb8374575b5dbbc9f130efb9ff7e37665a7b8e0aab1a3b4b3cd13826eb835153a7a45e0a3a586d3a78f9d05a6563c4e0a34e70e53124f3afca090a2624162bdbdceaab670d1056afd6bcde05c8af27f29f76dc1524e7986c58908fd6b15a1cbeb930d88189dc9b176a0a880eb5045dbef6771775777c878a0ce8cd8d1a71a75a73c65b4cc079f241485e95f24f14a19d19b,
0xac758fa6d546283a84a2bf316431ffcbad0bffc2ce80f72a28d28723ac2aad706552686d3b42bf191bfecdf9754036a392399f895e13f2fbe6079eea45858632b1556345717adcc643e1cadca43caa4d0f9e16588ac1c99f2b38683b0c9da62b5466890da73ae42e3b75f04b545dd5c7a3ba5116758a3428b2c5192baaad9c34b98c92439517487ac4a2a7159622388d116142eb381a2d6ee3e68da31c02c79f2ac1b8481a53e0a34193b4b094649ac76d128d8ba8d3994bb602e5c7a2b8bd71fea1377034edc8f832589451ceb518cd9635096e6b59b8a47662ce551ee43de94d1b127d6a9faa29c72a48a5feb57fd91e4840934b39591d98b48390feb5518ac6a0e9e5710b3c8c80f42f36a6f96fda6567326e1d5d97c3151ca769875
]

private def stream7 : List Nat :=
  (List.flatten [stream7_0, stream7_1]).map (decodeChunk 11 256)

private def exportData7 : List (Nat × Nat × Nat) := [
(1685,0x820006824100,0x80),
(1412,0x20000000000000000009001104104816102,0x2010),
(1676,0x170000000e810124,0x988),
(1688,0x1700000006800100,0x80),
(653,0x8000000000000000000002c1008102002021,0x401),
(274,0x10000000006060203,0x87),
(613,0x8040000020082000,0x18),
(215,0x1000100016801680,0xf),
(248,0x200100016805680,0xf),
(552,0x8210000012220000,0x4a),
(533,0x160000004180,0x39),
(219,0x1201304100000000,0x20),
(160,0x8040000000006000,0xc),
(195,0x20000000000000000000000000000000000000000000000008440004104830000,0x321),
(332,0x820400000a850000,0x91),
(62,0x40000012401240120,0x3),
(78,0x8056001000000000000,0x30),
(180,0x8000000092009200120,0x3),
(186,0x8050805000000000000,0x36),
(194,0x4012401240212,0x0),
(206,0x4010c000602,0x20),
(484,0x2800028400000000,0x18),
(521,0x11c009400010,0x0),
(237,0x8010c000500,0x10),
(196,0x802021038003800000,0x0),
(197,0x5400900400000000,0x28),
(86,0x840100000140,0x1d),
(201,0x2004e00970246082620,0x5a212),
(162,0x122000000c206100,0x180),
(23,0x1000000000000000000000000000000000000001060b0002,0xc2),
(142,0x300000000002021,0x18),
(157,0x4000000000000000000800028600002027,0x600),
(47,0x40000000000000000008000000000022a7,0x180),
(53,0x1000000590449000000,0x0),
(148,0x420000024a0,0x0),
(183,0x200000000000000000000000000004000000000000000000002108a100a4,0x608),
(124,0x48001100110080f6,0x1800),
(166,0x40000000000000000000810000000000a1,0x20),
(38,0x21000000000000000000000001000080b3,0x180),
(40,0x24000080a4,0x0),
(6,0x80000000,0x0),
(16,0x8008000000000000000000080000,0x7),
(26,0x8100000000000000000001000000,0x7),
(27,0xa000000000000000000020000000,0x7),
(31,0xc000000000000000000040000000,0x7),
(41,0xe0006,0x0),
(48,0x1a0012,0x0),
(49,0x200a2002,0x0),
(65,0x2c0024,0x0),
(66,0x10c0104,0x0),
(81,0x8180010,0x0),
(83,0x40184010,0x0),
(104,0x8280020,0x0),
(192,0x20282020,0x0),
(193,0x9080100,0x0),
(200,0x41084100,0x0),
(209,0x60086000,0x0),
(214,0x8500050,0x0),
(221,0xc200420,0x0),
(222,0x9400140,0x0),
(230,0xc400440,0x0),
(235,0xe00000006,0x0),
(238,0x1a00000012,0x0),
(245,0x200a00002002,0x0),
(246,0x2c00000024,0x0),
(250,0x10c00000104,0x0),
(251,0x81800000010,0x0),
(259,0x401800004010,0x0),
(261,0x82800000020,0x0),
(262,0x202800002020,0x0),
(263,0x90800000100,0x0),
(264,0x410800004100,0x0),
(265,0x600800006000,0x0),
(266,0x85000000050,0x0),
(269,0x881000008010,0x0),
(276,0xc2000000420,0x0),
(277,0x882000008020,0x0),
(282,0x94000000140,0x0),
(283,0xc4000000440,0x0),
(284,0xe000000000006,0x0),
(286,0x200a000000002002,0x0),
(287,0x10c000000000104,0x0),
(288,0x818000000000010,0x0),
(289,0x4018000000004010,0x0),
(292,0x828000000000020,0x0),
(294,0x2028000000002020,0x0),
(295,0x908000000000100,0x0),
(296,0x4108000000004100,0x0),
(297,0x6008000000006000,0x0),
(299,0x8810000000008010,0x0),
(300,0xc20000000000420,0x0),
(301,0x8820000000008020,0x0),
(302,0x940000000000140,0x0),
(307,0xc40000000000440,0x0),
(308,0xa000a0002,0x0),
(313,0x1800180010,0x0),
(315,0x80808080000,0x0),
(316,0x200820082000,0x0),
(329,0x400840084000,0x0),
(331,0x81008100010,0x0),
(333,0x84008400040,0x0),
(335,0x90009000100,0x0),
(336,0xc000c000400,0x0),
(337,0xa0000000a0002,0x0),
(340,0x28000000280020,0x0),
(341,0x108000001080100,0x0),
(343,0x808000008080000,0x0),
(345,0x2008000020082000,0x0),
(347,0x4008000040084000,0x0),
(348,0x810000008100010,0x0),
(349,0x820000008200020,0x0),
(350,0x840000008400040,0x0),
(351,0x900000009000100,0x0),
(360,0xc0000000c000400,0x0),
(361,0xc000c00000004,0x0),
(363,0x820082000000020,0x0),
(364,0x840084000000040,0x0),
(365,0x900090000000100,0x0),
(370,0xc000c0000000400,0x0),
(373,0x8800880000008000,0x0),
(375,0x8000800080000,0x0),
(376,0x800080008000000,0x0),
(36,0x904c0,0x18),
(366,0x480800000006,0x18),
(377,0x40000442,0x8),
(378,0x2040286,0x0),
(379,0x2010686,0x20),
(380,0x120000004e800410,0x100),
(388,0x580000001006,0x28),
(391,0x200822126282221,0xf),
(397,0x2801100500000450,0x90),
(389,0x801000006020104,0x60),
(403,0x100000e020504,0x80),
(267,0x100000e010700,0xc8),
(411,0x11000000000041d4,0x80),
(153,0x1080000410c0440,0x0),
(413,0x4400000000004c2,0x0),
(414,0x2011001510f06d3,0x28081),
(420,0x8000610804c2,0x100),
(425,0x82000000680804c2,0x300),
(426,0x50008000590806c2,0x400),
(429,0x5900980159000773,0x2029),
(258,0x4200602162042275,0x6b),
(435,0x2001400620c0450,0x300),
(438,0x8000600805c2,0x100),
(442,0x1000000000000000000201822126092221,0x801f),
(446,0x80000000600805c2,0x100),
(362,0x9800883000000010,0x40),
(449,0x1001000011021102,0x40),
(454,0x420070210a252645,0x2046b),
(459,0x4200602162042275,0x6b),
(472,0x20170216a052775,0x10134b),
(473,0x200600042040550,0x80),
(475,0x2030000060a0002,0x20),
(371,0x80000000200a45c0,0x100),
(218,0x1b600b01126008200,0x3),
(476,0x8000240241c0,0x80),
(483,0x8204a00000000150,0x8),
(489,0x1002000038030050,0x14),
(494,0x801000008010500,0x14),
(495,0x820180010e034510,0x810),
(105,0xb0100,0x6),
(72,0x280001c0,0x18),
(417,0x200f0512,0x12),
(279,0x1012021a0000,0x40),
(61,0x4010000000000000000000000000000010000000000000000000000001000104e1,0x3a3),
(278,0x30140,0xc),
(354,0x1222000042100000,0x58),
(509,0x20206160000,0x0),
(519,0x1148000000004184,0xb0),
(524,0x40226020140,0x0),
(496,0x1742a00126001144,0xe00),
(531,0x4019000940100005504,0x1044),
(431,0x10c000000001184,0x20),
(432,0x4019000940100001504,0x824),
(543,0x1000000000000000008001a42124010000,0x401),
(151,0xa0200000240a11c2,0x800),
(549,0x6201200100001142,0x80),
(550,0x980080000a065424,0x116),
(319,0xf60080012e065747,0x2061),
(553,0x200f600c6012e005705,0x406219),
(203,0x401b600a80126005504,0x40204),
(304,0x800000049810f004f8000000401,0xff),
(305,0x411340100001585,0x1091),
(306,0x4210000012200000,0x5),
(369,0x40000000000000000000000000000000000000000000000001c001260126e35442,0x200034),
(541,0x10e00000006010407,0x419),
(249,0x10031003100000030,0x3),
(11,0xc40000004400,0xf),
(323,0x190012,0x4),
(355,0x49001140,0x30),
(199,0x100000000000000000a201800124091140,0x2408),
(223,0xc6029001262c3755,0x240123),
(71,0x4200000562043775,0x824b),
(342,0x4200820166283263,0x55),
(10,0x10000000000000000000000000000010000000000000000000000001020301e5,0xc47),
(58,0x10801c0,0x8),
(98,0x10101c4,0x10),
(99,0x61120010a4105c5,0x8861),
(30,0x10a090002,0x32),
(51,0x6000682,0x0),
(89,0x1009000918801880000,0x0),
(68,0x18201822426282670,0x2a),
(21,0x20000000000000000000a001a4109010000,0x721),
(37,0x20000000000000000000000000000000000000000000000000200300109090500,0x605),
(80,0x280840084042,0x42),
(82,0x1200000a02100000101,0x83),
(87,0xb000b30011040652,0x8804),
(64,0x860000002250,0x2a),
(106,0x6000c000682,0x0),
(33,0x10000000000000000000000000000000000010010f090702,0x1592),
(15,0x200000000000000000000000000000200000000000000000000000000000143e1,0x397),
(32,0x4000000000000000000000000000000000a0000003c020510,0x700),
(35,0x100008084680,0x40),
(84,0x1a00000000004280,0x30),
(90,0xa00024024180,0x80),
(93,0x1600000008084280,0xc0),
(97,0xa0000e024580,0x300),
(95,0x40418021000000000000,0x30),
(44,0x24180,0x8),
(88,0x401801100005104,0x100),
(92,0x4019748a80126005584,0x206408),
(94,0x301000006020000,0x18),
(109,0x112400204124003144,0x12),
(85,0xa02000000004280,0x28),
(67,0x120020082100,0x30),
(107,0x10000000000000000000000000000000086019201104b4681,0x50821),
(57,0x100000000000002000000000000000000000112013e0b6781,0x191081),
(100,0xa02000030020000,0x30),
(25,0x100000000000000000000000000000000020112013e0f43c5,0x222085),
(29,0x10c40000026020403,0x407),
(46,0x20050000005100000000,0x30),
(96,0x200306003001260a0000,0x0),
(7,0x10000000020000000000100000000210000000000000000000000000060343e1,0xf887),
(5,0x10000000001000000000100000000010000000000000000000000000000100a1,0xfb),
(13,0x24180,0x8),
(17,0x4004100,0x4),
(0,0x1000000000000000000000000000000000010021002100e1,0x307),
(1,0x6000183,0x9),
(2,0x10021022101e1,0x403),
(18,0x1c000000452,0x60),
(19,0x60000000000000000000000000000010000,0x2),
(3,0x1000000000000000000000000000000000010021022100e1,0x603),
(4,0x100000000000000000000000000000000000000004881412,0xa0),
(8,0x8018204410805c3,0x3011),
(12,0x44004c2,0x0),
(9,0x1000000000000000000000000000000000010021062107f3,0x18849),
(14,0x10001011001470847d3,0x11821),
(20,0x4421052,0x40),
(22,0x1101000041e805d1,0x5011),
(24,0x16000100,0xf)
]
private def exports7 : List (Nat × (Nat × Nat)) :=
  exportData7.map fun (i, bits, signs) => (i, decodeClause 263 bits signs)

private def stream8_0 : List Nat := [
0x170256a72acfabaefeacfebb2482b7a91d89a8248f17e3b7969aabdfdb1542eba7bab98a9cad423a9b97d0ca3aaabba1a0b163c573572cad40cab75f29c395315ec15ad532365b252062f4ad607de7d28d5ccd2699b55cad4fcf745dcad6a101c57b5d37235eb077f5753b178b3cf9d155d1d5d8dd0f0eab771b02257b5614cb7f7876095cd2515cb787a8467d5d72267f5d93af149e64ea62c741e19baaba3aa23e8e855b7f5a07323f07eb81b07a85b07415eb3eaebb3faec9d78a4f32753163a0f1fd539c028f3b9413e2bb4af681cfea8db32443049dca14be1fd681cbc762e713cf9d0af538e2f322bb77d0d94e55bb092bda073faa36aa9cca03d68c136128531fe57b40e1c177d9e95d304b337726c83f4dd736adb617326c2bdafd7535a1bd71e4b2c13322bb77dd42adc07d849a1badcdd5cb11adcaddada6075a26e2e32d390b9ba81cc6b72ec6f322bbb9977d55bb99,
0x108a5c7943fafe6eb4919b11da27d820503adf4e260778b63783763bb8363fb8b9b9ce5c6e1175ceabb12e3eb8184880c8fc1fae069fec0bd76149d14682953d7e7a7b8799915d892a120adb2524499ced5dee3ee0242b3c44323a3572c0ea32eb912ecbf3ab8ba052eb12182489d08d01a883e4a77f20570ad0fe96fe4a6c12e8a07392d19d1605eeb1221e582508489caecc546a8407518bd2a30f3546576f899304b8bb80d49a71d5efe2afb17571ee373ba2ae1d8d6dfce54ea58ed825c5e07ce8c7e4b29c337a3532be41255b2b5689dda35420395e58379caf6c1f70272a75ee4662a66eecaa024882b59dde486d4486aabae44bb299a38a3968f68f2487415baace24d453a57449546686355e375363730557355b811c53734d4c036c4893648dad729b5891cad4fcf745dc4949939715ad42519d0c6ac6ee16ab2576a751a81c57aaf2c1bce57b60f,
0x5c4a7258e485535c2889f9a1959ca83ab24af11eb88c56f5cb423b5a29c0f9127e4aa4ade81d63f486c32124d0852d89392c6eab5f6aa639656f163447992b5d100a57d26f505496492998c82b3cace3aa673c47aa3bfb153b59479868f052a8457249cf7b60ad4b7ebee52c72fcc763449624c95ad16996bf99991de029b527bd45f0ad6bee52c72cec6892c4992b7a8af3b93b1e015ad2b7b6ee5074559d9e4c133171d799e01e5a6a8de8e19aea8f8bd8b49a7ec55080e30375cc4cc6bd073ec2e99b9f32b3afbae5222046b87ce87999b8c8396ece642e1bdc40a34331d79f1cba2e38236d99f99fb1e4b0fe0a1909d9a226eae581c5a65baccb896fd2d79250d323210fcfdb6cba281c91b467997536c2012c993505ff2449178398151b75f97f7ad35b40ae581cb62b665a746ca1fd32324a4dd692243f36a3516996bdfda82dd259be51ab965b1687595,
0x6ca3db1f8f581a4dd1ab9607323f07e98487a06f882e05e9f6174cdc62d19e03089d32baaf3196cbee7011d990d867267fb840ae5a101d3e651ae8ad15599b88ec63829e66460adb252a3c323a2da3246d1ab441f4fc991d2b0d2343305a07190d867b371128b68c91b37546b87d375aedbc5ae1430567bb894b3751a1c09aadab9bd6b4d02a36260b4abecf77159e604e69bab96073659811cf82a8476ace6c321cc7b1b69b98bebfc6c6e8a8407206c4f41cfb0ba66ed16bee84309f3ca55f910af635d5643e743cccdc641cba2190b86f710289cd965334fb1e6d92bb0fb453f25a23ca18c8649510ace73280b6c7a69f2ff15ed4256fa4bfc1c74fe9c92bba071b0c95f772e397614447332179f299ae5a101ce36287bfb81b235c913b0e755fec572f01a6cb0ba3d8f15be515bc74559d1053357244d8aa11d54b8fcccc4292b7443,
0x46d57264cbebbe977a36d468a37a42d5159d2b4f697d5135111b51a3a1b485ae5a101d64699a46e48f5e4cdae5a101d6df22e2c91394b2af313485b47722ba99944717555c22f7e524a64cbebbe977a66d396ab9b4ddb1b3a64d4224e962a4bfc249902cb4a3aa19f16f162962d72c0e23946f5537e553b949294a95a8b7c2f82e570a38fbd4c95349b485a074ddd624210db7ef8add156b5dd9375375d4795bda3d3108681d376f8832856e8e750f13579f87638921d169ca8e7d762161d5ce061fa17a399ba91c571ba4d04cd59e3b1a35d3350cc59f5d86e03ba83712a4715c6e945d341ee1aed1385839114ae15bd72d080eb239baa3c8debd37572c0e913b6f1648bca5d5eaa9d59ba2894930eefc322608e487d72c2923cf26aae56eef35df37503a8d5e2255c1c916e99dc46fb33f84915c4b2db9f20e8ae581c982395cb0557225779,
0xace95bc26c0e8a90a81e0c2ea78695b48da56e8e3ce5c47345dee236d03a989928da6949699afca4953d67957d46e9152fd26fe88db4ace95a3a2e92ade93749aa7b5cb11dd2266aafa8da5fd77ff13369d54bcfe9fc49bae1a2162c3ba8dd7719e4a55674ad6c3928db8e8b4171dbcab79a5b32ddd33681c8db5e7e112d24ae149953b966aabee92d0c8165a36d236a36d03b9c8db5e7e112d24ae599d94baab69e20b6fde4c9a4c53eae5247955ec0d1b6bbddce7bdc74fe4a7f78ba51b69d54b8cfe665a5d7092ed87d0c8db5cb4203a6e60d34e7266efb288db1311bd79f89928e7d6b6f46bab576198c4e6ea4c961361139943a8662d473ebbb18757285e3f4e4cc7587d885326944562761dd1fa7332fa733466a682cf288d242d6baa9c969d1d8bf579b10989b0eae30fd0b9c9c9cc91326adbd21681c4e16489c8ba38db7989ae468d3fd79f91cb49290ae4,
0xa1b1851a31a974946d57132ae4f4d1033f6329cf1d7c66136d0dc283b1b73d93c7177b3921520f41b4171fbb1a91b49a689c240b3d719f46da51b56f4bfca0e8ba4d30f2d4f5f75edd324a4fde538a920e78fe42691a9491e19ac9934eaba26356875e359582d2f31250d8d48d18f5a8dab8995727a688b194e78ebe332a66b9d46e91b5f754f4f5cf0e88312816a37561ce2f256ab7a5fe50745f754f546d324a4fde538a878fe41e93c3c1ad253bf85969eedfc2fe7b295b5f4aed53da7b75cfa576a8dd376a71950794a4d0adede864c9a755d1576979c16beea368f4a20f0eae47252b69d57456525e765a8db5cb4203a45c5922729757a53a6268da4872256e50add1c5d54d39cb85e68bae925449732355d71a90c8ea129844f49669ce4ad4c956f4bf1d17495674972c548bbe1d6bdbbedaadcb23fd2b6a86e136499b4a36eaa9165e77c97d44f43fa46654ca64d7719e4a5,
0x2b39cc7b1b697c33633a80e7a70f58d5080e24baf19498ccd0c39b10b0eb0fc9cb949d3c905de81ce36dd737723056df63106fb286462eefae66a1961dab592d62161f1eb2f12f30fa6ea749a4d9711ebae5a101d63238989ae3b2344a76b95b84cd4bcf455474982d473a1b1851a31a9240f59a0910a54a9212aeaaba8163af4902766e4c539e3af8cca99a1b855cf07636e78e7b22ef67242a41e83682e3f62ef5cb42489d0cd7b8b0adca74c4d70d1176344bcdd26934c8d1b6ae4793f295ee4aa239991d522b913d26fa54928db40e85985b96f222b1a75a8df96ea8e6d425c648662b49ec78e9c679633e6475cb038c8ec63350cc59f5dd8c3ab860f242f72c435e61fb15309e711dc2ed23b4d8dbaaba4979d8d46272c6ec335ab3abdb19ae567971b852b5324d2c656f4bfca0e8ba4d30f2df74ebd10526936547c20125e43c73586a4f0ec6ae59d5744c6ad0ebc6b2b05a5e624,
0x56b2cd4482c838ffd03bb85469d1ef80db97b0b364079169a3c79a8eae5a8510767f03b92c5b134c71efa076c563e64360e5913d13583de63260f9a444b7ef83df509f47c24998d5092beeaa982adf3c5a36e8e8a4d9e59648f7d0ca3e7729262d2347cf2f7acf8ceaf8ad190c3fa3eeb7f0663df43ee632a2aa4905908aa38fbd0fe8ff900a0c8fed1a49a68de8ced72d080e4e0a16c5a74c1d14ca37b854223e2d247a036e5eae5164d9c080f3476a36a13b37794972c5b13b01b1aa101c81377db98f4b23c9c10ccdd8cf089d8ad98d98fae58b579f845267a497d6da2b39cc7b1b697cada33633a80e6e70f0bca8fb609bdef29d3c7ff93940ae581d33f163358d7b19498cc39d71bb1885874a0514d87d29d6991958fdd33b949d3c92c6abf9705de3f75cb0388a729d699672bac5dc811cec69ca0add9d370140d06d1ccb19bd86671b1a81d5ca6521f578cf59e,
0x33933f767189ae581d3e794b1ba863324a64301e63a645b721f5bbe08f4bdd5f968911b64aed11431d99cf907974b60e666280dbb9eb9e9bfc3df40eb1883811cea27b8643619c99fbb3d8d5cb14cd7dd5f90f9123c57658a1f0e2d8d42896d71b5cb0e710489d5fd8d59eaa72963df9437863e034a66c2c8b603e3c396e315dadba20b156ec714ece496f841e3aaf11e19eb8c48c4d2989e488c41f45479f4c71c5a0758fa08c86c8b11cb227a25087fca92c9253319051c5679594ee6f9a226149bd41008c88ea99c31e6da6c6a822fe31f478e7963be403438a37b02aa0238b492b2bff420b1ffa070f78ffb4ec06dcbd859b203c8b472e3cd47572d428839f3b3753799b03b111efa840758fd2190d863a44f44d60ff98c41721a9264023ff57f4245be4175083fe9264026f458930c79a4dea25920f20a3ff54894f2176f130981ea0806be17c3ab49be11769bd2be02,
0x59555323946b46f1257aa9dc5b369d2012af8dddf13b29a249b92371c5ac53908d421daa4bcf7900d42038adf7c55e4025474772bd8222522747b55d5cb3375574dc47f1d85d14e855374572c0e21fa3608806b968407323f07e984878c4d42f31e964897fb44e946b8acf9a30aac908ac8cf488403dcaa190d10c7664645b72c5217a7d5bbe03b339f7532e99813f8e6b5f189a0711e995cc8d0e8850236273100be36255b57320ed8f1d4eb5db5f0a100d386a5ed13c6bbc4a48900900d3d6a8e940d38ebe2bff62a21555fb02022723da2c5215a8423db97bb58162aafddab960765235c3e1ef45d925321a218ecc8c858a43f302730f09e4908d72c0e1ef2047356770cf4d8477c0db242e3c99262c84abaee07854547be81cf3f57e8e760ab74434799190b147147be81c60270c4f31e964897fb0e568b421ef1857d98c9959070772a24c86c,
0xe55db05b5eeb3739ae994d72d080eb239b92157085df5dbfc86df8ab35af57ac2a496efc1149f70a8dcfe4211a840748bc89938c4edbdd1566c221134e7194efb288e2b84631a38244f97db71f3688b3df953f2d6d049774503ad1e52eaf704576646aae97eb8eaa8be89f4936e2fc329a6e3ae12df44ff783e3a9323a97da4df7929cb7e8a9dc47955da49a23aab2da5fb2cba49e0d7096295dd039d042269ce2bbdf6511cd1c559545c2018d1231215d1411e09d15cb038926af652f0456a476fca4958956ca4d1e57258aaf49b093a49d795dd038926a1ebc49340e23dee6091bcad685856e437be5c9b8846ba54932d6e82935c557471df4dc69ce6e3ae171949b40688c0dd140e22522b364dd5cb42039d11ea69ce9b8844658223b23daf157efb288e68e247f545c2018d1d1236a44c91b8e2d629dd15dc2a23d91ed72d080e6856356875e3,
0x6535cb1df9e0df1984da423550750e32201a07518e8ec9133076c3eb4cac8ebdbe20473c4a8d40ea192118f519b0eb66bcb84034cb01c8d77ac8e746a201df650ca4806ac8c804806a109c56e6274cdf4b1900954d1a8d40e4c10dd7b5844240340e5955c597557ae922559b3657ac0ed15b0c65ac779a3214cb9a2244c80686b11b13a35038be6c3ad9211af2e532c07235deb239908d15bd31d05f50395df6a46eb71b741089a738aef7d942f8e8ec45d3075ceb722648e28e71330d4750bcaf9dc57740ea19ae5ad9d107cb88ba69b82361189a0b0bb88e65f503957513c7854616b0cbea26bc69b564690a576747618395dd4203995e52cabeace866b951aec6704b90da692c22bb54d323f792fd13f4457740e2b5293a89a497e1a4d0388477d9432982b3a3b170c1d1c5f15f2e64871dc63a42340eb19a19ae55cd107c98,
0xafe086498698a5a2dc744ae12c5d41089dfa1cdf084681d4fefca4915f15fa97d77d3b79dd59f5a13c73c911883e9cb55cd5c5485a6ed9b8cdbeb8465cb14f2550c57c5ccd6457e927528cb16b74636a101ce820fdf706509b51763448c7043223f465240f24255d530c75db8da1f749a556cb449df8488a26a2a654c59836e9be9d66a231ae8a616b08fc9b6a101d2c655357a6524da5f1218568f823b555b43f42fa49445123e7e32db2c9d9bee908d4cf719852adba41e41f5cb4234593a5ff9b444df5c3243b5a4c21fa17aadf3a3e6a524a2288cb6cb276641efba3a3532adecc20fa07100bf162a4996149f711bd57f046bbf47c421a5fc6397d49129373cb2935dae581d2268e2aaf496dc6d0fbb5c24d2937ef7091144877a4926d7e32d900b2c92083d0fc74598ade4db40e5c471557a4b6e368ae149ba243bd2490abf0c8cb6402cb24843f21179f80bb173c9b791b7,
0x7b9b23acdaf107d039d1be20471ca2e468d0ec2ad728aff2304322235752576916a28b09d15cb420388dd1aebc9c48534127feb7711cc57ea101d6476de6272c6ecae546babdb19c10c971d0d864435e7450395d4845b4fac27e1a4d24978a4cd77b9a27c260ba2a10aee8c2ee63d2085e4dd0496402bf31b7b4cfc87d1a88a49b457e066275ea457e91c68ddea457e81d5e59456a38c87ba281cdd6e374634e73a1b0ebcfc15f7d758a04c637ad647be47345dee1d0d068d5080eb6fa096b46b5592a9c10ca59517beca136e883e4c518da072e58cd489d1d9bee0618c1f28773b3f2339133e38afd72d080e917913275b798994eba2999426d4715c8d145d15f211c10c88fd194903c55d57590920f1d74c5a494451196d9654c46dda635374572c0ea6117d79f94932deb119fb8d2cee0c68af9078afd039b6e58eaf607fb88e64818d20f,
0x19494a9a4374739cdcbe8c6d0395c52e9c485eb309a39b0899494aadd0af0be7372fa52f56cee1a0994d42235c6c74293297a8407591b4e989db7bb258cabeb95f251aeacd7304322bb57521a493fb08a5e92688fc6a36a1329b710f913c9fe92fce9785ef4a9a27994d153b84fe4ff40ea81a8baf15dd1a4aaeb0bde0f91e5d3688dc71fe4d24ff5cb42039d1cc7a108ccdfda0862c6627f8198ad98d78579f84535ca67a497d6137da1011f9368415d93e982994a62e89f0d0e86e8af783e3a144988b329a0730ef030fd28d69aae9ce9d0d79f8a71fd0c2f72bba2212080927fbdaa061ce1ff809fe81c4db70a45394eb6708fd1cd2ec22723789fe1567de1ceb963d46a8a2e324ff5c0c3b472c3e4ff5cb03aa46bcb29a154fca51de6177221a99f89d211ae59c6dbadd116438cd432fa6ec61d5c61f20fdf10706520860c4a7e26a3a85e8e5d140e,
0x2fb39a886c31da7d6a31e1e06a135f97b7994f73d717d751173ec9d15080e91771b913a35b795bd337d04e55efdee856f6dd4bfc10e8a717086dc9d24c1a49ee149d1a81c44b37574d7879690d7ec0ec4c863d34e547aacac13bf7da395b989aa9accab7b6ea60d53ee5971d1ee285a7f8bae0c786e8a8407323f170228b0205c8277ef2b356fca36ea60b3ddc1d176b4ff4a74e0e1aa9fdc78637a2dee4a7af46ae581c80bceb2ebd6b3631346621163a1836c869ce6eb71b18d8b21c667d7a1929f61d5c5f9d8c3e4ff821914befb83283d72ea89a1f20503a485ee4aeebd4951252f5cb038ccfaeb62b66d3b50aaa653eb0bd348ad79ee77d9437a85e99ce4e484ff5cb420389ff7c8e3945c8d118de4608656df5e662653b5cba2297295222b0d051cc9031b5080e297467a8126d1e3f131562a214bd2ba90d34a5e81d50b5e7e2c452eece31bd6613473611,
0x762e1078b7d42189a5fbb258eb96c64abccd5719e7dd3ad7b72931e38ff93de4e3a4a45d95ced7f5498c2b962f1aedfc49e4c73b272b96840754791bd79d140e300b09cbf746b21a739c6e45ee0644edbdd1567824e6fb288e3142157cb95ba8ba30ee1ded12924eed7fd8068d48e6916e42c518542157ca58c138b852aa9b4974c2937efa22b7a5fc3b8e8f09d25b0646f6e92e3caa169ffef1eb8baa728a9dc1845084fdf54e9174c2c5473720c2a115bf2897eddae9292fef266b649173b0c2abde99496aaefdee92adf5c23a299a9c2df4a749b6c3dba85a7fe0c2ea7869ca2a7711dd22dc7e92767536c9395080e5b169d6355533136379da291ea59ad9653e1c2a66fa5e6d1d25ea1fde7e4a9d24a4dba281d46e63d266fec393c9c10ce2da2fe22de84e81818cd7d995f07729f4c86c33933f767a3503b293e714b1ba84256d2dd319321925,
0x688db2dd9dbee2595fab9684075daba484492e2c66af2a798cc56a30c47995c39b10bb17e61d45317761f99242be5c1c89d497fc92ed40efc1fa60e2b5f715b16f3e75cb57e31a44bb450855f07c5baada5f69776f1cc6c4bd8231c59187853fd4353e45e6ed5cb039236ed321cb767321ee6c497ae1b3b7dd7f12adda81cb62b66d3a42b38f631812463d4fa64360e5dd9d9fb864376af81fc5cf63542039a158d5a1d78d656c9f66c7ca23ab1bdbec50855f07c7e1ef2fb2dd56d4bb365bc73411a5e8f0c8c9f2a1a9fe2f231b5080e71b6c57bf6356875e3595189b7d20df6522842af8637adc89958ea39c4c882aa688b5e43a86399189a0722a914a42aa9bb173054335ca66ae11a35482d47348b24576b10988568467a7c70eb8c6d0385bec8dd062690b8276572d8c99aae370d5062628427efa658239a4592286423189aca25fd314f460313466a197d7,
0x22842afa344624139182485af3313ae56e133582daa245a39d0d6f120b3c9951fcd0686c98541a39df53904ae5a101c46e882aa75ea2b7e5b7ea3ad6d68e673231340e7efb237402242d79e0a52eaf5b84cd60b6ae4a5498882a1e9a9cc21f3d4360940edf532c8dd0fde90b5e78274d6dd94babd3357dd7493af4424d949a40ed4a9e41c93c33c51a9177a7c9471766f8c4ec8eed40e189fb731e933704376201772118b19a02461e96635e15e7e114d7299ef5b6826e47e3df142157c1f5319d3ab6ea2de3987ac211455d478462912511d20c4e14c58f7d0385e62842af8ef52ece9d5b5c2d62ce61c3af5ed4565f2452a76a2deeb23991fb019e1eb589085854519f71818a4ff31b97f8fd50d1eba8b198c661cd62561470ea8cf29c17b4398bcd03bf07e9838ac56c5bcf9afd5cb142157c1f16ea5dab697ddbc362731b12f6a26461e150d4f93d31ab177a48d,
0x18c6e02cace94ae3b630eab0fce5b11c9189d3be594594644d2d02ab3d54e4963dd6dd86a43a2520ac4c8463e0362d4b2eb36b3a70306ac73f9959e8540d4454abfa350c51a475fb5c1d59c7447553cde65c753652964041675f8f73ff5b76da2aca3cc1462aedd33aaa0481bb5c7badbb0cd4ed4ad425aecdece6ceecf2a063a2a527938c1a1501a35039d7d89588d87cb4d99e627b25d40514a3b254346d55268f7c32550d8fa0542038acca9a93efd0c66355342be113d509b2c7d029b755be3dc7456dd4a6ed5479f76bbb51a3a60b53bccb5296db50dda965d66d6760d58e181b391d7f14d9a87bcf32da65db24e31508dbaeab20670254511598c5039018e58f68c316434e738dbdfb75824590e3350cbebc18d5aac2ae51d76ca452be5533a7e42c5c96ac482503a8e439f4d665a156577d4c7b92b15cb597b237ef365799e92d3275cf7695d1bb503aecb82ef94,
0x7998b27c8bfd16d969ae0287abcf55dda70e5990b53b12b52b11b50b0f96b8d0d2cbacdc1aace95a98e1771b18b30fc5fb11a80b12a054b68a2c0839cc3ab830b3304ed12fdec72b2ed1ac7ed1f870c8a031cfe62eee0e568b3d0d98a79bcf8b3a7f8c565d1eeb6e606d42d4ad4ef9354b558c8d260b6ebcfe5c94e9fec3ec52c46c4e814312317688f755a32031cfe6567a150379f62552362316761f4d518a408f70596ddc76c69cb925cc5fe814c77306ce40ec8cd2de7d89548d88c59d87d35463ea3dd6dd0187d88d89589ddae59718a06a023423227928145a65af482146a19856a53476a740a184018a072cbd1966e23d6765ce0d4e05c76c6639fce72cad24b99e84bfd40cc903f63f46aca5daed523ad0eb2b6a2fdafe2caf166c85de3dd4a56dc754b6ee6659059975d6d97d98546598c62698e7f34d92b3d08bbd485d41e64bb6c69278b5650a35d568c8116,
0x11eeb6f42a071809c302efb53cf31e8446c3b4216520e0a89321b072486c8b56658e565d8ff0e1832157d142fb18ae7959c8b685fd1cd156a843747b1cc6e66daff0be9b18e4d69d776d0cfc5fe85fd6658e565d8fd9070e183afa285baf32c3ec46c4ac4f2cb34a9fe2ca2ce9de2cb4b9944259d98889232240c70d8bf98bbab6a77c5a16167d493fde7c60e81c2ffcf2fd8e4b1c362f426b66ae2fa3066b2645ff5b7a7d60191b5bd37f211da1c2831985c62ff536e6202a06c47a7ce3108d47badb930724165291ef75b79955f5771d51c9a4a52d381ff337296e8f7d366a2a9828f5d0d0a2ae307247269c76c69cbb9a485fe4ca3052991cba7da4409b6c95e990a7c3934b2e5659b6386c5674d5cd6c5f4d656dd6ee46cdfd6f79eae5aec811ee565b71a15293985fd125e65c752941679f463cc53d3526862ff5cb038756c085e9eee5cddcd8e846c17d17f35b22de79b6,
0x19ccbfd9d5a84c6da95a9d02b2830731f44e432adab9b4c43518196dbcc8c1d513b50aadab9b52f6cd4ef910d445bcf1cc430d0cc7c5fba996bd13ab9aadb4c2cf481d32cc8aaacbe1c30714af8b759bd87de659cd88d9d589e5953fe694e61674ef40ae788b4e621a63ff23817531ef408f75b72d7260d0c3c82d1e8ab40ae9b283decdec3ece6c46ceac4f2caa066ae6b64310d5080e16564159d15559ba12cbcc8685696ce2021b9b701118bfed34e36327ad3990efcb5670eb5f1af44f406606362f888b51dae5277515b280547e425fe4e1a1522ea3993d546c7223a075449b05ff288e71af44acf48c9664374396d4f01ed4a642d42f3f03e5aef32ea7a90d0d63381771438b2d03a9e58768441c04375126ca152ccb1cacbb1f8aad03b9ea146b8b29916de9f63de46d8e1b17a17f31555bd35b361460be908ddda74c8fe542a260d0a2ae30c1472ee90262cb594401a1,
0x25dbc48d0d182c4794699d5cb03b83a623b321b05fc59ccfcc87b8cea686ce6d4ecded4a5aed4231b488918a9459eb96070d0cc96dc85d6ee3de46d8e1b15bd35b50179f4b947de65fe4d5a1572d080ea1202d2b48900b3c6bf3c3de42e3928ba8e7325998a10bb8dd24f2cb96e97d9c3a30d72b63dbc6c5a7a20c687cac8235ab6d95afec501c848d8be4a2e9da672055adcc78303ea07b591efae5a111751cfb8dd24f230d72b6387d6baac6602c70e143fa887663935cb03b828948ecc86c2fb1c98a116f3d5cb4203b2889331f1162ce85a42f1b76f4c897eb9588cb1c082d5088f2778f147c559828b3d03b82a24c86c1c922d48060dd12ce94459eb96072073c42f321676e58d7218b75665d4de66bc565d92d4966a240cbcfb0c81503e8bbf94c7f3d4dca7025bae4b5021a90b728306ea731f44ff93242cf40e61de9902642ceb32b2e43452be2dd66f799,
0xd0accacb98dbcfc0f8e496c96ed13908d3a9bccea43935f74ec4b23435cb03a7932322db90bd3eaddc7bc8dcd86c58e7a15bd35735b37f460be8e4acc90abe2115973851a1858c9f313ca931f5b6385632243935cb4f235d56c686c0725c76c6437f405096cbfe493ca99132181f1a1a18d1a19e0e4c2cefa4475b240964bfe769e51bf9c082d356ea68916cad088e956ee961352eb644ad51c9a321afb1cb79f81fa79b446841675377dad8b64966761a1a9e366cd682cefb5b240bfc966769e5445bc497397f8506368ce3211a179f81f77d6d17532d95a4f0964169da795cb0397b578c5959045557ad79e84b4b67348900c690d90b990cc872635c7be8c6e8976f231623c6d9a1569c2ce43740e3211c917fda1b193d69ea277e9b2d59c3ad7bbed0196b8d8ab6a8ebc490da244f5b0c6ae5a051c9a55f51fb7b8434eff0d59f290dd19c342d091a4f27c54a393574,
0x168a21cec31376bb5590eb0c43064c6571887965965d65f31b79f81fb31b4f40a6417edaef15518ae581cc8fc1fa6030f7ebc7f6170e3d1c550284432d2b48916904f235c7bf9e1c55f97a485145e72fb362d391dad5cd9b662a56b4a5770b5e70a3ca038791b19093774ed7c9fe1752fc0b4079bfe20295876babf536699c38b4ae6ab6d376c38abf54f0636066025b1d7e058c15b93ca074c8c94fb4f3c045b53c77d2234856c4e73ca18d37f0588469e1b8bfcb6669e3e2f5223a78905a6c46e448e05684234b6631aae6ab73cba34ddb348c478e2afc3434236b76c33ca567529590d89b69bb9ac8b98e2d72c0e9e40cc07908c6b90d32322db90baddc7b9bf8d8b1c428a2769aba6b9c2ba8ba9bcc8e290d44463966fe43366f60166d9c447790d4b33142dd59731b79f81f1c9223ae581c423325b72175bb8f71b1639e84d5cd6d4d45f4846872c635b3416,
0xaa32044cd4ed4ad43cf450845ead351c08dd2c059b8cbde2d6923ce373d4b3ac822aab36b2eff6d2ee88733d46f339b6353a2dcf38282dfeaca239c4c8123353b52b50977d26b71b25741b9fea2715befa9831eff2010c43542353b52cf1a85fbdd54e046e3ba580b3fd491e2a97faa3b4bffe1242f7a95f43fd4b3ac82fda2ab464059b7556a75976a56a12d72efe13620bcbfc6e967c0df463e8adc6269badc1cade98fda3131a66fea706d8821a923d5464352ccc13acb98d999a7c4f6a4df231340b10c676672f0a43572cc0221419a1b7086a85da5133b5fa9a96465a84c0cb6f853ca406a76a59196a13032dbe151a9623476189e40ae581c98b1da87a8561d5c20b02b79b8896923c6c21dbb48ebf7baad18bccb8c63e0e5991ee4f6b6f7125aef3369b61b76a40bb2dbc7bb6e8bbb83bf6bccc5a01dfae53dd06ed564230750b1e87977d,
0x2774ac50f4d4ed4b3c6a127f3811b996263263aca20353b52941b50f3c4ffcf5030de2f527fa59d64118f155da69d772cda3799cacbd51a9cc3da96784f350a2d977f0526c4f8e5508bc648f646430e44eee0e4febd2506bced4e6666364f2afb112018314e87bc28a364435352cf1a8485142f5283a381755a459e02cd4ebf1bfd243c93fd51901d55a9da95a879e21450bd49dea10e04169637195497bd245a931d0c7ed2ee4691ca91cea8ed66264f0c7d2f1d3292c63c861c97a5fbc55579e7987353b54e5cd56f910d4fe256755a459e02cd4f0ba666395519025bdfbda9cac0b352b71b5097790d40ebb75890843be1c88a572ed40ebb2f1d79f8433a0837cff34d10e43ad4fb12f4af399998dc2ea7c4f2afb11201824c6dae4ab45776a0132507e4c75880d8df49568e04dfe260db100b2fd491e44b62a6a59e350c4cdcb41e7034564221d,
0x24d281a73ce311cb3eb50b52b53b0c4f150ce71861a20b26967af7bb37bc81428bbcb5db8db06fa473445ed42d4ad4ec313c9f55b92affda924cfd0a06fb7345096594289fcb5cbbe0bf8445f4e8b4772113fcff55337d68ee821dae581cfc5b722f8f763b927f369a9fe1c9a670738159921d59733331b809279b45fea6a77676a5649a852092af8c048769d4e1e5d54b6c72a24396fca3a16c56cd95da75c675595b277e78e05c8dca42af8beda6a960f186e7a967590486c90c5fc557292deb36e32cbf00cfd54cc84a8f22efb49a5deff572c0e5e3239af3f0865a5df73cff34d10e4c643abd2d4ebce6666371364f2af860a40728cda2153a825b469202486ae13a4cb4dd29202472a270e5cf131acc941acbb5399998dc4d93c8deabf0b3112018314fc2fe4b4be6d2404f3d44c66fe51e70317e26e6724c750f388a40597e28faa450597e85da4b63333,
0x2e901f01266650f5cb2c8ab964ec9676622a9938c2c5065b65ea602d4955bf9c888650f508b8d4221a20b90a0eb292df142157c5f65eae46a1ac96a5d4353c53b0cb1371a7d19330654ad85dd5d7a45db96951150cbc9de890c8e493626c98f3ea51381a487927f24da30f33b34898ea10166e32318b50652701c0c5fa2da887855249b548a50e0b353c2e9a523261f4a3496c648759496f059b8c8c62d41948702e373c47345ee59773118d2f6b20af18aaaf5af39408c45ff6977390ce4cf5a9e90d4a61ed431365de5ae4731b713142886f292dee373dc055379137b44e224724634baeb22454850231887a0bd3b6977522aa9d6b99cd21a9cc3da9646627e26da86f92faf765afef35164cbaca15092df948988e5a85a95a9d865888c53e51150cbeb951adf97518ce495848c68bbc8e5b8e5f51174239a6196227aadffe6cf648bc69348c69c84622feb92df94471,
0x1137b74c1809c697724da7f8e0493626c6e5889368780b450d11b7197b926d7052479c62951e0f2a28691c91e99e59d91966d65c91d927fa26c6e589feaa4dd1178923d5d0e1db8e284bce90208fdfea2295c219665fe15559788764121d24789abe64886ae5a1091e9150957cda45893b138a20ea0bd4c05a4efe695ba34bc4dd29923d535c1fd210ed6525be268a10abe2f5ac96a1d4352c53809a9db8d62ba404bfd4433fc48710f131c090d59496f05a266e33812318b5a48f38c52a3c7faa116748659b887bbb4eda2cbaa9a3599cb79b53d229e6a59e554b6a192177dd1a086ae5a13288ab2df54c614fa35d2162339ff994d9477e21ae8dc646243568a934bf486a455473aa14281d765e3e71a10dd62410eb4cff1409357a49dd79ca1e2842afa354bedc913505d27ce8d2404ddaa914a1e26c98ccce945a9e92d8e464a1e9eeca1d12a3b
]

private def stream8_1 : List Nat := [
0x887d8966455565d904874acfad48a5077489b3332636a7a51919a4b63d8aab64831ab43af1acaa242459157141964ac9843dd99bc4d941d72d3b138941dfc60250740e2d7eb309a24b0896f9c0ec455ed4e0b48cc4dd3dc2fa4e7933d5bf06c55776d34e46f339ad76a7919e17d1ca4b7e890e916eeda69cb3aaa66735aeb36d4f485979196a530fbe350c4da251926faf76b22ae1fb4f964edb4b2572d87584573d87d85574d865755d74af79261b2d7a4fd4013da4c7b257b4caac369fa49b40e219a47ac49b10e532b322aab2ec8243a56713507d0acde90d4892900c1648e1cabee94a31374866e47e105674dc7883012afa29989a83ce0592d38a668a3ed9b13539a54f48cd55b71d25b194cd44ddddb4b81ad733b46fb653d55b41bc16ca28738105b110c6e32f728fad3b697719ca37b53d52466795b8da2e850f508be7944738989356662842af965d10554d114bd4ec686,
0x185499d85d864c3c5a53e4fd2bd0785ee898e26c86a073f16565cdeecdf566d64d65cb247ed84585585d864c3c5a53eb6d4fd61d078f661f52f3d917b17ba61be485a681d7662116542ba2bcfcb38837c432e0b069a6c513141959bfc2d3d66135c54736115c75c931b38130d89b600dc67776a8a10aa14be51168aede6a16a56a758a8e278e4cc6e8e04161e371c5a97b97eb50851a96a7da9ede5889ea38e4cc36a5bcc3628422f92f56a1d4352c53b53b71ac5748c9ffa025b0ae2655855cb5895cf58d5d358f5d575d52f3194cf4e7169169a3d85ed00cc66a2638105878dc716a46261b5cb039905674b5c55566dfe597eb4b79868b3c8cb22633ecc614fd24ffcff5042c9979bddb7198cd3fc8e6ff54b78f2e8dc716a46261b4c90b3c8d4956f44ff9622d7ae5a125f7cda2a17af95649bcbc570acb2f3bab37136b3a52adcaa22b3a887a0ba0f8cba464a024a0e81d94,
0x385978ca1f1544b8a0e9646915d4fab26c1a69c90d5c2488e5e25e6b9ef1338d5d1649beb08b0ab0b987a7ea7d0d20f30eae30fa2395edfc3574d2348a506c82b3a2f7776d34e15559b5971ab387ba44dd298bdd51dbfd4837a432c8ab9eec6ad64d88d89589ca4e5957158d11e5f7de6a1758d5d72c0e245788ec6f68867bb37d5931ab30f33b341a40d5d0393e869b818c961d5c5c30fd46969ab1efabd37ec70de83df43f93c33651ab1aba17b62117ba076c450648af327ad3d44efcb574912240307e5074486b32b2e43b7489b218cdf3e283ae581d476b87f96469362245788ef62ae5890d204e33b164ac9bdd90d4a3b155fcb83015c503990567769a70aaacdacb8bd922bcc9f513bf521c3bfc2f74435d1fea3b571be8bdbe5ae43499d9879a0d205ee9a1df4c05fea0770cb66d3a68c6ad0eb2ac1a3f6bbf7644b04baeb22ae5db17b2c92e37ba89d847de,
0x219804413729f3156e16d40eb8858312c1a2f6fc65b5b76598f7e49fcd8e5490b4d54b6351240deb27a2488dbf708f9ee2a075228bd90e922bc37ac9eb4f49bf2d5900c48e9d6017ba1ab243599597b05d226c86337cf8876b9684b01e453b0b19bc67b59d2582b69a710d741aba6657fb62a3b591a422da0de90cf766fab2764accec22cd2c2acd6c3261e2d29f434a7ea7d83c2f740e17b5b77e2ddc7bc8dadedc445bc93f9b1d0f2a485a6aa5b1ba9206f593d12446dfb847cf7150398846adb8d11cb346d571a09e2892975c4489593754f5197b8a86ada1cdfda24a0da2c876e913666a66ecb0d5d72d095b2409ce908a9f4a0cd254efea9d4339dbde94d267283a4479ddb6d5c283a64159dda69d671c28aaacdefcb2ec9e3577489b9db9dd9bd659a85076c74fa8ee68b84ce357548448ef4fab8684d250745063571373b661f3bb293f41aba1ab7bb1aba68,
0x2cb99399be6226ce16d26287d148e43b1572c0ed89b8cb3511da1241b54492714f1247a30070a9d398197505d8ab6237f599ad8a0d65d12e958290891e762a64159d7ed15559b22597449a0bcd11ea0b84cfb1572c691e21f243a076c443aeaa48af0ded2100921c03b2443b548bb115ebf694ed3362a07159c4d96c66e48af0de900d215ed02d74599b02cb959d3f6e9d770d5b244437aea71e267448725855a2c49d3ac6ac794ed2e28edfe591a4221bd7ed2d8167bb482c9d4e964cedb15039696ce20df5c5b13f196d6dd96646d6f4a4ca74dfd66628425978d5385327cc5c54c82b3ba76d055566ce1d65c18cc2e329daf368abe37fa9b59d37966cb8d65ca4e81c43a48af0deb27ad3d26fc402486b57123a758362a839af9df4bbc90e8b621d6e3231063332059f53b2421da17b1abba02d6059959721daf368a936bea9bb2f3785eeb9689b,
0xffb30c924da43c30876889c895718443ae8a7f30a9844d266e53b306ea7662c2ad630965cbb60d6d0c6d46cd3c5855cb03a084624a0d70bdb169d5e21fa4753879448994c07e1a752d2a04cbb1569db13a29fda753256632ae5075cb4203971477b1141922bc83e43f48efa4d660743135d112913ae178a0c875df4a7565c64c28352ed1b31b5b434f1283a337933869b43827b411b31b54f129da301fa49998199bb08a0e81cf96312b85e21dd3912af5253eec54e8bfc9eff8499d4bbf5fbc43b44ce89522aefbcd4ac7d3a81c43ab6efc5bb8f791b2435bdb03aa949b24abb00f4960ad8b4ea63f69bfaccacbd80cdcc9d9289bcc5d121e1960a0769cdc659a88ed0920dad4ea24a78fa091803854e9cc0cba82e9d5a71599bfc4dacc99bacbe9d4fdba76d2ee38722649126a2d099ce9d615718e58f82158de49625fcf4ead8a98fda6feb3290,
0xac7163928dc0a5c51d935b208aaf01d17e13dffcc47bd26352e44ab988a07581656bd4fb60bc0ae5889c89570bd6096be2434a41beaa54ac8ac9d82a10df61a511c03134bf588ac6a948b434974c14ad7258281d2df48aa5b60b88876e9a70cf8aafdcc838713d8608c892099571f76465a9daa4fd5aafeeaae9a9160d1639214513dd9692024996938d4a467e463c73676a11a96a53fb6a719fa37dba464f629248769fea3b6dd5d75913af7e5e7a582c297589721a6e2ab038fdd34e37d8c94419bd82aa01b6c47525b6b0ab1eb12b1ba7572cff51dae0df575d64691f946f4b26c00b4ecc4271b05701105628f2cf23db91ee572db4c4d2fd62fa5214afc835360a075c4e0f6091db0e73f6b09f8cb6b6f4fa43acb323748b7b4f66fe3231240c9ccdffe7413179496150389af4e21daf112ae17984fbbb1470d98c7cb0a890e9f6929ec6464e66fc4,
0x316fb18bd9af18c62cd20b70199c85c9453a67b61f741e4cb58558958d58f52f319dc5319a96bd59f89a78b5f02b108e2b12e6e1d9cdf6936255db057fd0134755bd2622a324df4cdd1090a17bf368a936a6cde92167fdd40e6ddca2b7c7bd337c3a2b6f56fbb9c3090c43f4ba2fc0fe27b86581f7570896ba6bc5d231537696e6072c1b8eeae97d54a92f2c9d5cac8d8281c3a388b0122bd46243a7d16520f2da7d82c0f9b5cc3c13c718f49ebe22889780b8fba59e5e697ec49838ebb3db0503ac1307882457ad3e9f711444e44b2a2b85e86993337db4378d1ba37f1140e5c51da41d167bff8804b7303960dc77122ba4eb489d71f85c8a2290a07581a771048af51a9f45960b44e903034856208954a570bc90933c452c52d72c37db05320d80557114e3f8818745f84309ec6281c367c0af53e8f28c1fb8c5112913c9bfbcd4,
0x148784a90d48d39f1b92a5f6be83d72572c0e5a5df2fdb917fdf8b6ec02c064871eec0a527f73a4ceef4a1747914237a43e70b14ec1a546112956155c61744d76b0f8bf7a5560c4448b24b561f2d397e96595bf49834c5d84585d857a540efb97d7b848bc86f51cd7e478c0385fbab96ee67d13670a8e20c660daa1aa90a898ebe01377b95cb0f2e843fdce491c46d5484d44d5465fb95cb7fd013192a9e45b8662e1c294a953b940eee44da3898a8daab1485495aed1cc65fee247dd40eba6211c5706d4a55485495aec65fee240dea3988ddc409ee51ba9a895bf25f754b7fdce47491551e0dec50918b9281d60231245786f569c90e93816adc62019f78914419b8aad0308507b60aba3908a025d9d627255808747837bb85cd89f7513cb3ecbd88424512f7726a0bf5c95cb03977704f96b4b67343af1acaa38b32dbdfddff2520268e29f5d762b5db,
0x112d7d565f07309521becdd0d2b95f51c0c1eabac84aaec7a920e592919d9f52fe70ad0c9a5f2eba5b66ed5233471d565b3db65972572dd2755723a4967dcd2468138f9999f713dd315d03f5f2dd1373abd2a0757cfc5b72438f791b2957198e5bde9973b0f96747c9337bf9b38d7d40e2f7af12194ab8cb0b2cec73cb12746b175f5261b2588fba81ce4fbabe3132a531f8fb92f2b70dcac96b94bab59f17e32da8b84cb273ee4eb3acc59b2e359772503acbee92e60b77166d10b12cb9bebf0b8ef8cc27bee50391c570a92f2b767c372b25ae52e7c51cdf8cb6a2e112090d965174e8c9a6d6164515ccc6c32e32a50391c6e9dc589f8b6e4871ee52aa22a5bab81529d9e891b11559bf7e3016ee5464cc1c2edc0aeedd2027fe5d722ab55db7e3f602d8cafa85ee9346e89b9f1fba9c8aeb212abac952407e21fad629f121b9196dc797528f740f,
0xada84c88e8542a229bdaa04229e783a545344ac28b18b361517984f13143167d2a84bb23aa2bd20cee87ee8790b399982cb2eb32c2a809ba517c5cddaa11df5a112cbdd55df1bf450c04939b28d6cca74272833fc620c0b17a81cdd776e46098431d2b0e7103aabf7b92bed13f4d10c4e5e4bc5e73ba5618a3fbb844ab85e7dd9bb92f708f75b758a586f757354b412f5510b3cbcee6922cb93dacdb31677b86fe44a44f2c5c2f59dc7cd128feee112ae179f764ce8940e24578ba7b95491eab92a5038a9a296bcf86e7e32dd3eb2cd21c2da2b30645c7a2a0768a60f88b767c374a5a8aab570896ba6bc68f5c6cb6cc6593852a503ae965f2e60b22166cdf565db17c93727b22566578b8f455cb4279b444df5f4927bcb3ebeaaf8c4ca8374bccf8fd2beab2f05a12fa550df659e5854a0757cb74a5f11455c755b5e5c,
0x5fecf503afefa57bb84b2df65cee4b3b1d09d4bc1ed0a2e7fea8f5aa3ed6fb4a84ab62efada911cc0fe8b4a7fb685b1447acb53362ac9f04e758aabf5b0fdbcf979adbba9ad23de46c6c56f55b4dfce96ee535422d2d9c40d04beaae89688f43404939d6d427b8611778d89598540e992dbc8dadea5c6ff5467a5070ab4eb53b8a07177ac965cbdd66f7e59d65137f21165356d2ffdb906eb115ca0a93fec2a07190d9522b4b673489030bad42afa8a744e4a247b82c0aaf177f03fbf97b173d0aa0267dd92a11b05458c5ad11d31d12996a15c6574a2eef61ef1c5d151bc0c0f8be6beae5906e24e460a5366869f0dc4fb557c1d2aa1749e2679e22cbfe85509d2725ed11e38a8eaaaecb5b1d06d0fc55d3c673d2aba10dc04bb399982cb2eb32e4a44923fca223f0821fe6d8e236794a315ed4e673d2a8477d687f897e6fd12e86a8127308,
0x153b46cc6da24c75f0f84f7e4c3366c2f8afe58d3b572c31b30ee4463a7888687353d2a8407121696ce20a89df969e6dc0b57122ff30128ea51b3eac2a8407125ad2b4890189f93265b70b5b7a7d2436598f791be01b1612ded65aab92fd0d012976e2729839dac14c70c31546ddb19fdf088b4db4ed466005f64c7db0f0b99bab0a81c62eb30955e6fe027a431b7431530863622ef64496155b1b929446f62262bc6e3396152f9b48914915ded1ee031565a13aabd0da82732f761433d160ae3e218aa60dc84cf3675061546dc6caf9b48d42928c45fc2e62f5865adcf1a47a40d6c93c62a073bed14b0aa44aeeba6bca6b0da4c8c4b6f4fa4871ef236cf0d8aded65a13aabbe223d2ea391667fea85437fdba7656d535425f444ac667aa116831ab267ab6bfbe8897726db4725475477a61da5447c9f9beedc9f6d36955b12cd65977be276,
0x7f0fe9e1eb49a963ea3a55cb71202553d926667c70ef8a849f71e23aed34540ee975a65a27274a9a448ac90f83a4f8557457ad96e1a51b2acda152e7c676cb6e16cb34625a33c688621bff4aa7b5fac59f6943c7ebba10dbe2a0266b660ca967dd924f86ecfa7accfdc2fa55080eaf3f2f624baf88a5695a44822efada272404d1192a111e30a81c622457993d85d2b07c565aab92fd0da888fdc0c6bc4b85adbaadc8dd1d38262a9874bae8ecfb8a84074ecf8987475dc4c9c2d6dc90d15d56e3dd1298f1b1be248ab6b71f1560af12bb32d477dc4d963e3651258d585be2c496e96ceb21e4cdd928cb440e2b8db8adc574d3c443439a9dc55d0ea663f7140e658ee241a1ac42cab2333b05447cc1dd129033013ff1d7b8c65ad8b940f9d4be281c37bd29b4c996dc2d6dc8a59663dd64362f8acb55725f80988fa195cee8ffaf129dfd2,
0x2395100ae6ff4a9d411f39d37591825038105c31647a733ed042f27425318985d224327e8a48aaf5b3f74c3b919961367c1a53265b70b5b74574296598f76e49a8d8d0cadb5477c175580714cb5fe67473090e0c34aa6c9375b27936ca38a21640b19bc13c53b097af8a07115a3bccac0ccae581c37a8c6abee4a79fdc89352bf6686bff3260122972759060831985c6e4a9dbeea07392e95b3325b721b3c88a63dc166d9590d8c50cdd5b7b0e4a88ffbac1f0e3b3b56587ddc6605096e485fee16b6eab7236f7b38324ae5a61ee931fff25153ccacdf5c6660b292e82cc48a3acee14b66d750362d8a6d7c572d01237b7471d9dabf50deb2d98140fa93c96fee6d9927625896a976e17f7503890b4b67348905b2efcb4e3debf6b56b5b122f7a2ceecf0128e670ab26013335ffd154203aa46be5a569120b5be95126dc1a27c2aba3a946fc276,
0x95696218342aa124f860d0a81d6f579ed5f83e6454c34b2548d229d5a25c08f6aba1b30aee6b9a71a77a736b541d21322a3bd0c1a15215addeed9344fe7e2197615185ab08c86ddde4e1a1572c0e2390c554dd110f5e7e5ddc02cad97292a1cc19dc7ed2104d044e5c824595080e89bdba99ded4aa6ac5c65ae73142162aea3d901b5aa0a9068b29dd41ea573ef375c1a8550810f6a2c8834676b9a77a756b51650388a909ca6e460922526c6f60c5b94a261e62a8cf3cab654d5cb03a21c111de506b64d879394a4d950afd4f13aa26f109360940e04e66f9badcd6c8e3d5825d0f7f822cdfa39bc02cb0ae20b9c45682ae581c08b8f46df6eb73573774b8f5eb7226564763b0d6b830120af201124bf7211f1279339a0254203812c9f68211877d9af8c3f312fc3dc91b04cc89c8973060b2d904abfa129b918a7976eb7357c17bf447,
0x992acb2cf0a152fcc1c5582cb76855080e07d23a666b0ebd7b17c92591fd08855f0e042aeabac848f08eb9b6d0a873ed642ddd652cd2ad2ec3d4b639508be764449559fe312d8cc4105ba4db4b34ab4bb0f52dd0aa2251dd1eceac9e31572c0e7977356ebca3e0b8dbdfd32be1a23c0becce6e4711212c10f5a6564763b10eaa74d3c07caf5dd15ea625744553a8acb6430584e528f61047e629e5a111556cedd4cf56e8f7980832f615394d228351ed5ace8730103be6b19da99a7c7b283d0a81c6929bcea9d7477492051f1207312250322ce460bc622851ad97296591dcc5781ee4a5e486bc3232d2c7337cc06cfb3d2613c385bfeab991572d091374ce936e334c4f91229b2a9cc28888b1db0c36a10def4984e16ae76e6ffaf0454c256ba430abb611be2e952b09cb8dbbbc1829c2c2a0750b04e52e16ae76e6ffbdb520fee854c2a15dd48,
0xab68faa9faccc171a9d424752a3e227c75742aa40e12acd0eeea155087072a97e6bdc5661183d087d87b98572c0e5403e91d33342d9a70e4ca75a657b0e2fdc5ab68a922113623ba1542038b95566bd7b17cd48a38e508a419013d64736e9729a679d96850aa63e843935e4bf183d01cae5a101ca807d23a66665c93c715651d670e4eb4cba5fca679242c26e67b3166866c1bd4f86e2a0e549223ed14eac764f8a924a0757af6a9123fe01da49489358b7b74ab960732d4bee5239387275a64abffce911a91fdec395080e1da6dc04966caf196e63a4a7484abaa62c7ea8c8f0b6dac3e17fde95490a269096aad6dcb5549b1b1e974ab9688fb7926d53ceaed57309f0d8942f4a90ad724ae5895cc4a70416c8ed558284b7b392a101c79561d7af62f924b229e0eb45a9888fd57c203047072a101d246c123b6cdd6,
0x529a24b0996fb08bd281cb949bf46884b28e7e89332b48e37d67a779d9430bb0ab089648ca26614c5fcaaf995cb039a158d5a1d78d65448b66caed3b1ba2e797413d3994cdf375b9ad91be0b04ba1efcb3704a807d737239c3c9edb25c9217b9771af20f921963f3a53618a7544cb094bd20608cbed6ae942adf062ac1e51d1ad936b35fa611853ff3dd1755ca7077ed04337fb503becb8f46eb7356df73774d7c1ca3a5f5b9132b23b1d86b88730120af2248e11fcd9c4c944bf63e7a51a43cd817edbc4ce85a140855d4c390957589b8411d756936f36dcc0d1da55b67e69f4daa3ec8133d852b870d094ebb63e2fd1ca222fd53ade92b2690a0e547d9026922a22fb59208470c138b6a7f6a84074c1500fa470e4cc905857492595d9b2bdf75c6cdbd61d0d04f429c4d18e2e51244ea5653694581f99d4775393eb55399ec478d38461d50472b96847f9,
0x3f9c22694152e65273621dc6dcfd928635099f9d5080e5c76d8480328e36e7ef46c377d4490eebcfc5a7c065ac24beb17ac438bf9f21909ba93d281cb8cf748ae79d7a721f2c64592cca5dacce487a766994335bd2b9684072e443bd191bba2bcfc3e4999558bfeb1f45e55e95080e5c6e3e63d1044dad870f35e7e125f3b9182197d88fe18c181f4e9d41566a9584588c2b2936cfec31396f7cde655b18bb29f6a89b9dcea072e3d1c5d936c04c4dbe6dd162ec64e8e37636fae87721614c85625055cb4203972d8ee048df284835e887533ce936c4f8bf955f3a81cb8cf748ae7a72305146f9637a2e665471ca44dbcda4dbdefb3fe473ab59d343999d9ad9a5e94b8e36a679dba44fceda3bb2c2eae5a101cb846f5e7e3d2be79b8a58bb89b49b4a3deffc8e653f12a873c79bebd297328f3b51f10b39ae7ee36be6d22ab713f747d12ab,
0x2f9b48ad9b2bb4ecadcf7ff3e07f07d52f49f37b176c9361a4d19e4f44de2064cda553e2ad699a13d3ecd5407d56b50fb99a6d5879212508ddb3bc8026aa7a6a903ed25cabbdcc3763b29a6a1e236cd4ae7282d16f1edaa97329bd0aae8248bb9bd93d125422e0303e863378e1d566a94367dd8d56018048c49d352711875d394494b929262eaeef4e24a1bb1d91ede38fa4d44584c14b91345dbebd327dd068eb553fe425c514d4b8e7f8c64a994b91b3943fbe13dee36e7f52ed8f790ed92195088e503972915c82fb7230514714af368e2413dff00f89ed13cf8fa30d31f2663f6adf58cbb1216bd7d89127c49b378ac52673e20a983044a7b0cc585e74d8558477d4b974859867865cf8129732939ae36f3ae7eb53f6867c126522616fb52e5d3ecb4eb4afb2e0e562556837daa1276c92e6f4f8d4267fb52e3a0f9ce7dd8a54717d7933,
0x13949e9a3c7ef2297224de6cbed54f6e41aceca549e5450388ea46c3af118d48e40f91d73ee47503971135e6cd84624750397226fa0b63d6e4591d8eabea39ad2d795fd605f3e1c560c790ebd0a840744dfe2923cd873ef5ee024be8503a2851348c4d9f8a0750bf1306e8641f3ac48347aeb8618d964650d64deed9140ee46086559689b30659f49436a0aef529b31e7e2971d07c64475a0d096aa7146452e4fbbddac8d22b964de6f7cc8a64ae91d327aa22450397232626e60d776e88e7013d65d7a4572edbcdefa8540e5c71b73f7778a5a4f9bd64a938213e50e21db0eae6e9577c8c13f2589f434967dccad69703ed50fd40e641faa144940efc120afea4592ecefb52e384aca3ecb06ce64b7a572c0e5c6eb7a37bfe63d3ecd875e7e3dcb489f0714dc8c10c8488e33ee8cb0b3c44f8a4799508b8e36e7f14a24,
0x3e572d080e5c95b8216eb7411b914ad2b48d79f9d6347c9471557659cfe1c7ecae8f5c8aaed850e694aee0a41c5752e738aacf96c2875752e2d1e55df759482fe557f6a5ce61a47ae48289b4737cf98324734a5c73f89f79d4151a44d4cfb20ab2d5d493ef39475c9e9a3d0d1fa694b8f364c25efa857572d080e5c7d75311bbd1d22babca87ddb6d4120a970647c79b89b473a477cffb52e4dfe51cfcd0739d48694b8323e3cec4f9a52e3b6802d1126e47c9d7e65422e2fdabcae0b06d90d048483cc95b5c369f5fd5b971bfb48dce1bb6bd2bd561647d61ec940e5c6ebe6223aabd658007c7e64721f5d0e1922684d828a2a9f32b8291d05763219530c60f1faafaafe475039d8c42c3f2e32727c7b3b237b993b309af74281cfc32361a26d232281cc8e811dd6e4591d8eabe9f2bcafea8a49f7,
0x52e3ceca0cfe14d2cdb8c95d2197b50388a7ad32e03657a23ee9f70c6d65c783e71da4fee7a3829695a447be3d53b223d25422e2b892f82923cb4ad2372a11871e0a4478d9fe4f3981dca971e74e1e215926a431f3506e2182d55abab9684072e003b69f1c25657b0bfd48d13ad2aba646422b243e0a41c2333e572d080e5c57705247a1bc8cd2e1ceb17f8d0908abab96845c84d21708589fd2ad1ca949b7358a072e3ce99fedc832bbac5fedaef12f1f326aea845c8588a48ae512937b2ac99784502d3ccc9c239bccecfa15d40e5c5b365722944734eb4ca122ed303d63bea01a8689d62b95a96bd4470a6d4f2527ca845c121209a38d9f0a36b65d8695cb4203971f5d0e3350cac2b0ef4c327648a907c10b759f08dd54f2853f5e7e45880625d0
]

private def stream8 : List Nat :=
  (List.flatten [stream8_0, stream8_1]).map (decodeChunk 11 256)

private def exportData8 : List (Nat × Nat × Nat) := [
(457,0x80010000240241c0,0x180),
(228,0x180000041840440,0x0),
(347,0x60200000a132402,0x88),
(385,0x8102000041800000,0x28),
(346,0xe010203,0x49),
(353,0x480010060000,0x18),
(592,0xe80021001446e000,0x100),
(577,0x301000006020000,0x18),
(647,0x4c0000000c600000,0x40),
(459,0x460120020ee04080,0x2401),
(613,0x4e0002060000,0x70),
(669,0x4c0000001006,0x38),
(205,0xa00000000001e0014,0x3),
(253,0x800000030010000000038010000,0x8f),
(250,0x800000124002d0025000c010000,0x103f),
(251,0xc00500000000400,0x6),
(260,0x540040180000,0x18),
(254,0x3400200040182490,0x3),
(265,0x480010060000,0x18),
(319,0x1005900000059000000,0x0),
(285,0x44000060006000,0x30),
(56,0x4022442,0x0),
(345,0x144000040006100,0x30),
(291,0x51005140,0x0),
(255,0x40284110,0x10),
(429,0x9742100126009144,0xc00),
(174,0xe0100000f004306,0x200),
(271,0x70d00010d210643,0x10861),
(348,0x8100050,0x0),
(403,0x440400000c400000,0x28),
(55,0x9000140,0x0),
(113,0x9742042526005546,0xf050),
(117,0x1070142212e231143,0x12021),
(182,0x401000008010143,0xd1),
(203,0xc40041080000,0x28),
(187,0x40000000000000000000000000000000000000000000000000070d02010d014643,0x61045),
(224,0x40000000000000050100000d090603,0xa11),
(115,0x1220543090441,0xa09),
(186,0x100000204030e0005,0x203),
(242,0x8000418a0442,0x100),
(244,0x8200000043820303,0x405),
(190,0x220000011400000,0x18),
(177,0x120000000000212,0x18),
(192,0x28042840440,0x0),
(200,0x8300000041880602,0x200),
(197,0x820041880602,0x100),
(207,0x32000000212,0x18),
(227,0x6001000500000450,0x10),
(272,0x2102a1438c0692,0x204),
(277,0x8c0042,0x12),
(225,0x8200000041880703,0x405),
(40,0x280000046840000,0x0),
(47,0x400000000000000000000000000000000000000000000000000201020146850000,0x401),
(107,0x1400000000000000000000000000000000000000000000000000000020146850000,0x101),
(167,0x8080000004c06100,0x80),
(195,0xe010203,0x49),
(297,0x8011208100000000,0x6),
(198,0x22000004e034200,0x144),
(318,0x228001c00000,0x30),
(209,0x2210000002840000,0x28),
(267,0x200002848150,0x80),
(232,0x400000000000000000000001000103870103,0x84b),
(278,0x220102a10fe70000,0x2201),
(279,0x844004c20000,0x40),
(283,0x221002106c6c380,0x1),
(304,0x8440000004c20000,0x40),
(314,0x400000000000000000000000000000000000000000000000000201002147c74381,0x4a023),
(89,0x220000042024202,0x40),
(129,0xa2000000000022c0,0x2b),
(326,0x40000000000000000000000000000000000000000000000000a201022147c14182,0x48012),
(331,0x40000000000000000000000000000000000000000000000000220100214fc143c3,0x14008d),
(342,0xa20006804100,0xc0),
(293,0x10000008000000000000000000000000000000010042000000420000,0x60),
(362,0x2221300106804280,0x401),
(179,0x8000000000000000000000000000000020000000000000003,0xf),
(191,0x8040000004c24100,0x80),
(201,0x120006804010,0x40),
(82,0x120806800000,0x28),
(221,0x20406000,0x4),
(212,0x221900104c24100,0xc00),
(183,0x8200000024c24100,0x180),
(288,0x200a8080,0x3),
(289,0x301000001104,0x28),
(152,0x8201b21102811101,0x489),
(269,0xa201901106804100,0x800),
(98,0xb001901124204100,0x400),
(104,0x3400000000004080,0xd),
(142,0x4000000000000000000000000000000000001c019800100520000,0x800),
(130,0x8810000000002080,0x3),
(131,0x600820400000,0x1),
(25,0x200000000000000000000000000000000000000000112010fc36610,0x28420),
(35,0x4019001090c6113,0x4009),
(97,0x220009400000,0x18),
(92,0x128046800600,0x100),
(88,0x109004a00000,0x28),
(150,0x160041088210,0x180),
(66,0x840041080000,0x18),
(87,0x840041080000,0x18),
(21,0x140100000012,0x1c),
(26,0x20091060d00f580,0x8001),
(28,0x40200011201df170f01c517,0x2592107),
(48,0x3b0090044c446400,0x1808),
(44,0x3000900464006400,0x0),
(58,0x20a00030202,0x4),
(59,0x3000990e45906402,0x2010),
(51,0x420840014200,0x4),
(27,0x100000000000000000000000000000000000140109010612,0x490),
(11,0x504000009004,0x28),
(20,0x424000008204,0x28),
(24,0x220146820fd047d7,0xa40533),
(1,0x20,0x1),
(4,0x20090012c406500,0x800),
(5,0x12010b00a304,0x0),
(15,0x1201920106023100,0x80),
(16,0x1000000000000000000000000000000000601924106333100,0x30848),
(17,0x100000000000000000000000000000000060092410e33f500,0x188250),
(19,0x20000000000000000000000000000000000000000000000000201320109010000,0x311),
(31,0x40000000114104425042,0x80f),
(60,0x40c0e00060c260c2,0x101f),
(61,0x801006300124023082,0x200f),
(3,0x10010a210101,0x19),
(37,0xc000100,0x2),
(41,0x60036010c208182,0x3113),
(45,0x1000000000000000000000000000000000601920106214381,0x18463),
(50,0x1401b00100000104,0x80),
(57,0xa40004826400,0x100),
(62,0x20000000000000000000000000000000000e0990010e850504,0x39019),
(63,0x10000000000000a06300102850000,0xc01),
(0,0x400000000040000000000000000000400000000000000000000000000108000683,0x387),
(2,0x4011001468007c0,0x1403),
(7,0x600100100006100,0x60),
(10,0x2600120047e00680,0x1809),
(6,0x400000000040000000000000000000400000000000000000000000000108000783,0x705),
(14,0xa00408130020000,0xc0),
(18,0x12215081185a8006,0x8820),
(9,0x40000000000000000000000000000040000000000000000000160110010d210783,0x6d0cd),
(12,0x1601100149c02002,0xc00),
(22,0x200468086d6,0x18),
(13,0x820047080600,0x100),
(23,0x201120109090541,0x1217),
(8,0x160110010f010783,0xc04d),
(29,0x1201100111422000,0x100)
]
private def exports8 : List (Nat × (Nat × Nat)) :=
  exportData8.map fun (i, bits, signs) => (i, decodeClause 265 bits signs)

private def stream9_0 : List Nat := [
0x32383bb8977db06c54ea6dec4983aea5e523d2cd1a65487c17af70eefb1cf1831cb4cd7d35e38abb3d04c72a0bbedb70db507f8882f5d4bc530b1eeee46f6ee1cb8cfc8d361be513be533360162dd23b543a0986396a7ad05c88810402417aea1387de8c82eefb1cb24fb97d635e72d7e77d4873a6bf6503323177620bd5e20ba34efa60cb749857d63e5f96497efb864682f4cd7b41c4f5a09ca5cf5d74c8d3bebd5467fb19905c167c31143505eba6ea5e78cf929858e2b232a27dbabb87932b635577d98ef88c72a1a6c2183b311fc8cd74dd4c27315d8fd7225f5efe14a06911034a860d80808dbdf8822a287b448c969b42466af28062fdc55ea4b8e2f5a15b558d59f0a6af66974dbf086ecf68d0e88327c27abc7a9883b017d17f1cb843578e4382f842daa7e27287dbfd2efdb0ec1f9f5b09c252fa583848da81661012de0bd3be96fa46fddb836fc25,
0x22ee24edd5f27e74129fb8ad0ba0bd335f52f105e24edd6a6f8104a7f3df0cb73e0209b8aa985942a64f42efce82f5d4bc082778cf9299c56f65f6df8684d0f505e9fcc873082f5c1be2817e1a83b4174129fd0ba0bd335da0ed0704de87bc0fb750773c2a6fc053b30b417ae9ba978f7ff0215bb53f90fdb158f0e3219c7193f090ad335f4d792cb06382f232daa7e2752eab1af8e1c82f1caa27db6e556a0ff11036f66e62dff32fd9110209a562ee34476851a759d7fc206d5e45fbc59309af9b09b1cffcedc1bed897eeba6bd55f9222041586a29925a0691d91da8fc4eba06d752f2aeda1e2ed4c3ef4631d5fba2f5f9df702fa92595e96fba29d614589f89d75f9aabb46923bdf503d5dd3bec90b7ef56ba6469df503a33a06ecd577578a1ff6b018e58919832faece385ea4b7e396a845a1e60eba93071caa6165c3c5d97d1cb5784082014b0712848d,
0x5527fe344a477c4973b741f4e654cd7d4165187b47b6ac348a0c691a682d37d365811b09b9a8a06d335f4dd45795fd65940d2157936874b556991989b62c0a650f8d1a43fb4f3902de3cca65516f3b672282f5788d25f6f9d9d19d03699afa6ea5e390f63e12cb06243f4bb56a62bb5f0a209110102bf1035c5525cbe9878a93f8c55c2487eaf7496e61cbeb78c55236a932e81b4cd778ac712282e81a43ea06d8a817d1ca4561a43f5d4bc7ad8df4412773651be863b1cb5c0829ef8d1aea5e0413887fc67ad53111020b06c87e90371881b5d4a118aed7be88361a4482f5d4bc21f40d6d5b7f291222041586d80e12d7d3b76e382aa640daea78ca61660ee07b0c5f1a481b5d4082730de307ca69d9277204160d90fd74d7881b883788572082efb6afabfe43f56a7e2ab7a57676899f215a563c3b2e9c57dbaea5e418db4a0bd0aec7e313,
0x2494ef45b3671a35d4bc767a0921fb87165187b489b6525826db35d4bc76721f311f8b9c583da44db38269221faea5e3b3cd887c59461edb8f226d9c134910fd5e5f097cecf6abe87e1b1bb3b861b0634fb736933b8fb8721542343f83123b43fa66b2fa6151a5b9be423423ae9af1d9e826e1d1a4b8c137ce846725f2613331016831a66be9af7d1a5f204df4c105e81cbe41f6e21fd5e3b3b62f9505eaf1c84856e1cbe3f504bb397390ad10adc391d90f90ad5e17d412ece5ce5c6daae8b7f36721fabc5ab5795fd659a53be18312fa64f5aecf6abe840989323215ae9ba9794b242aa1687e43e9643b9917c07cdaa7e194b2d2e93958e64e2b7b282f095f0d42be9d553547ca5fe265482ecb240827d39d79d337365d687b032f98ea0bd5e42cc2896ff99f4eaf1ea47b4b7d03586f32fda7c5226cf60417abcc2189140dabc4178311ed40d9930d60,
0x1d5df143e21fabc8bb7bf944b2b8acd9e763a642d22da264c89b95a55d8a2ee186ca2af28062fc7b4b8e64e99afa6bc563b8f91998751371f9eab507ea7da1c4df24599594583e9f95c47b7b291757912376784385330f578e4343f83e44dca9282d79dabf79dabc7d72fa615c8544dca9f30faad31354fb99526e04a2da54d9f7c3dae0321734e5c7217530f7c31d346f6223a5efea6e6d076a72a6ef7f52cb1a336987aafadc6466a0c661544dc30f3637e742de2cd8d1abc721be12f90feaf10fe345f26d53f48c91dcc39bd888e9993944db965395379457525966d30e3b5c38b28c3daaff78e4522e516323dc51f987a469b09871ed9912cd9857892e3749fc26fa6ccd4cc3d5e3b3d04971cc8d74d78e825f261693623b016987abe1919c81bd1d20b1826cf13d02a1919a9659b418a88d8fa1e8b78b36466af1c85efe5966d062476db25f340ece42d1,
0x525347779455a7b36a1b876a1abc6a16b799bf64d693bcecdc59037296692db31a86b0e6a16d936f6a1ab41fe3d9d4ec93b9020896c92c8e6d9a9f56a1aea5e3b3d04abbafeb2cd29a2acc859461edb8f226b76e5957b27455abc9912e76d53f5bfd43cabf62766e26e35156af0855c55e74f5d2cea6d42db323243e1f195993b6a9fa788aab8f316f90ad36cb44c9b6e91372b6cd4c3ab1b6cd35097cd434cd7d4160f6abf8f29149fc8b8c7b72ac38c89a69a3bd9e7c2aa7ae7af57843e1f195993b6a9fa786ceb8f316fb50d335f4d78d4283e64f4821fabc21f46523b7212156b76d99ad2faf8d0efbf74d9d3b90ad5c790a90ad5e5f0beb90f97c87efce963514691b363ac07b522cd6c70c87e937d3658026f1b1a89a8d5e73283ea7c16a4193cf1a84a450e48ba66bbc767a09f420bb62d5553cd8cb45f8a937124637ba6ceef761be4f9583da43e61a98b67a96,
0x87c307662b4ee98293665579f06b7eda99afa6bc8d59b2253caea6a1b50e83ed35c8d52e3ea35a6abc4557150c169887d3e1edbd169aaf0ac3db71e44d2b6d6288b4efb4d5787b36b6dbaa1e91aa4a64e323a8d986afcc569196c78bfbb3410d8a70a93d2f9cb8bfc3c30f831aea77f6ca5e9e2235208e8b4c9fa56a4ef4f51d14efa6e5583bff571ecd5e1588881b95496d6d235b746446c7cdb3412c289dc826c5b98e969861eb78ec4ad5d35e2c1f32c8f5291adbaa1aa1ea4b6b7723e678bd986afec3236173e74d30a24c2d8b80c185bca2f80e54e4cd74a94ae2fe431593b5a61d13d94f31d92b5276a778eca76d5e36aa0372d27d7edd0dabac1d5e3e48cadab7c28d3603da43f6b63663229be2d67327aea1e91bf6b89455a9916a1cadc48ce9ebd4b2cd8855154f5ee44856af1c85155c55e7515699afa9788aad422c1ed57fb8f1e5225839176b799babf6e519118f,
0xf7a8a70ce1c855ea48880043df4ff6ffe6c670f4576f716efe0856af0be941b788d2f241727a971b2dd1efabc281011d08a20c46a66bbc7212152b0e233f692a72c27b18b9761d82338ac3f95aba978567157cfa1f2fb0e22945fa8f7cd6d169b2bd7a2b82d988b6a7182b55e15882e581b4434371376374856a66bea5e0b8854d870e388cfda4a9cb09ec63b0ec119c561fc856bb0231b7a30de490a52492ebfefa588f708d57856715a1f2fa5135b45b7a2b888b18729c012d9387afb830678dee945158be725a21af862525fecad5796df162ac7122d34b3690ea38507a7d187608c6df7df792422225b215abcbbfa1b3878a44295f88d45636f2fbee215f0b6da6abca1b2b11523d6c45ca49b19afd6c56abbd25b771182e588b7ff2b574dd4bc5b7c09c1199308c824a4f9410ac61b4cb7336efb6ecfdb2257230c75345550d,
0x4e5ffbfd2a92a35c36cd750c0eb06d25a965c6abea8e89ca04304d87496949583d5274676a1473461849b1e9de1839d9fd1736a1a66bbc8595c3f6dcdd024f18839473467a7c99f57fdf6dc671958391f2a30a7642eb9434a33da5f654a5fd9140f6552d760305583a3a2024ad49d27dfe4cd359355185169ecbb2afb950496a5f5d4bc965844f1ffac12e2e436c7ad68d22208a94fd3faf66501825ba6ca71bc57fb184f1a8a94f52e54fda66b8ff214f1d40905889eb5788aaaf2bfacb2f9194981cb2b8ab0387cc0b55ed4ac021829e307a41721bd7a99fd2dd4f1abca892819e1d2a0cdbe909e3578f5b4f5b1c84888214da35155c56505f22ad33593dc5497297c429e3a8120b1115699ae86e2a496eefcb94853c6482c427ba2ff599860f87be99aef1fc659610acf938a8f78e233f692a72c18b91ec93d90aa1c7f5cd0b2eaa56a7fb6b9949aff3d9abc,
0x522380502b31d1f1e99aef1d5691c4763a7f83d22a2355944d7d5fef3b5792d2eaa697d1c44df60ed72d71dd56af0a04a2d01513546ac755abcbf571b5fd7553296076056012dd7a9b388993e08594624566e038dd5e3aabbc808a06ecc465498b1d0ccf530f2a9ef8eeab520b2a6873bcd5e1b7a50dcccae16598cb75985975d56af1c6cca7d912288e0140acc7471ba1e711d8d5e57f59660f6595a95675527ec33f00aff6a37eca4556d94a289b938687a70e7b3b738dd08d80b20f5f36cd41b9b7cc2de79b9d7fa2ad5e3e5162e42de2d322ab6cc9eb31b0d6c7adff9a34893f5a6a6c736fbef4fd226d9abc8a173bb8b2e91330bd6b31b0cd8f4d8e8ab27ac3331a2ad278df79b79127eb63d50dc50b5cb9ca0ee33c6a92faea9e9e34d30e3692c8cf327183d966393d69aaf0ac3de9e2de3d938ab6cb63d60b52905caabdea43048560f67f46f7b2abc6d5,
0x1ea7b27f1ac18fb6a541183dd60cfd2b8dd9a79a9aa4bf1ceccaaf161e45e8a5fe18d7553435894445f6362d830568793d955e3d6c6db78c8bac38c6bfd891a1c31a97c6c6daa23237d84cdc4aaf3b23f17a98db2b3afbcebf8d8ecb8a30a39ad2121d8b04ad5792cb106e36eaa6def3b4e3b0f2f8a23afd580e8502eab5d3060de4d043ea86ab1ab3ab6c5eb3d0f2e375d4a16b2704ad13208bafc7d95aba6ea5e3e57df37ee426cbe752f50f9add628697396bfe1fecb04fc699aef1c5686eefe826a4d40cfc5f24829d28f8c9491efecaba9797608ec94d7b2e7d2dab1e1cfb708d30b882e4e36eab7b2f531b687bcb511e75fc6d9da6a79da2336bb03ced5e252894fe65348a255e5db9b7d40a5290652f3b578b56f9205b78cdfc58dda851d56af1c56efd02efeab3a6771bae9af1a6715bd971b7f16f13297c779d755523a4513f10194fea1a6f744d99aada6,
0x5cb5d15d3301307a7b12a6c8526cd2f5aea5e3dabb3b4c7e8491f192f8d29af98444ce33b8b4d4cd7d3752f2c1c88df24095315c76110816519c85bc5b0417412e1b55a7df5e247c6311f06baef4dfa572cc0574574da6abc5355376235ca592b38ab4d097fa56a66be9ba978b2760e446c22102ca333d9059a579ea636d0eda67cd62759561376969a99afa669883f8281ee503ea55446a0e5ee9683e61f1725f29fc314ecbd5a6abc7d97e730f30faea5e509fa59f54d4af7c67d57c971f822763b6c5ec8df96b9720a7f642a765eed35159f23f4248fdfeaf8f02f9c0cc4c56a66be9ba978e42de2f9acfa446114620b67baf1a159a69bfa15e0f0368be8a88a20a10fdc388b92b55e52ecdff046bdf6b4d5d4bc7c18b3a17052e95a99afa6ea5e2bbabcadbafeb2ccc971e97fed3105d27b3ddec6c1957bec4548f78eb8e5665f5b965d57f93fc49f2715,
0x7e35f87255797d35b78ad9b722d552f40fae9af213db3442234523f9741f8d335f4d7977eee250e12ceaa4d212a928dfce83f154db59f7f284ab5d4bc3f15358cc78b5ee4a9f2930d794b6d5573613f1abe3149fe6014635fe4a733f588b63f1abca596981258d91fb0769aaf1a67153f184bfd69aba960e446a62b8ec22102ca3529d61d79c34fc4fc6ab0f1243bec8fc5b8e3a61eba7382ba2b967e346d717aada7e380a6df62aeabce3f1a6cda087d5635673f1ab98fece15b97eae5ae9ae8f65578e42eda416ac7876fcacf672b6c69e25441745ad9b0fa41747f2e26b4dbe3ce9e8a131720ba69882e12ff5a6a66be9ba97960ef9111a98ae3b08b90b78840b28ce1a4175ec4bb236bb653d8c85331520baec983d4c5845b45c34dbc414be25f9d5bbd9576481208a5f7d25a71e350c05eca99aef102483f9ca5f0c65a71e350c05ecaba979427e92f5,
0x29dd8ebf8b8fa1ad13b52cb8c1e9b093c8577e6a1778e7ddea66bbc7ed5c5cd0b25b3bf742906093c93eabe518612dfaaf14ee91c48231e541d50aa4d24f21c5c74c0dfe553553ebedf2cb66ea570a775786df132cde062faa854eec56e430f8eeab5f66d65b2b853baea1b1fe611cbf678a774d9a2128aaf0fb88e3ecde6065f4b23de1fc61086af1c85bc54edfe503e8b5fb5705b2843d040fa6cd103f903dee40fa20b53ba6cd87d4a7abc84d84f3f9aea5e202be4e42de24aa7e37b58cc43db7c27c46dc86158db344084a5f15329b1316ac7c9b5cecff36c94931b3f1a3f17f93f92bf3e14215316117fbf79c369060dbe6b67c632db46c34fc6903cdbe6b69edc4e68f7c5097d5f762a3084342109755e5f337de2dc862bfe5247bcc6ed881f5d35e7e1c955e7f25f4d6b37cdce8bc56cdb90c4a4a3098d910fe6ba9787e26c40f2bf149fefde189ad8cbbc3aa1,
0x8d9807ab1f55e761444b66e50d6f03738a44295f96cd752f2848171977f389c078216cd5e3668816b8a555e0fb37762146e563778260a090e70166ce5ab459e5aa6df35bb8a7a284c5cb3eba6bca092472d550da9b8fdc65c96631786b7616ad5e761444b56e50d6f03738859d8afcb56af232c9b5e25c4c10b56ba66cd102d52cf50d52f547dccdf72247b1ba18c14be8732cfaea20292a96cd0aed08b4a772bdabc7e26df45ada2ad6ac766eace4ab578d9a217ca75148b5e6e3f1abc2d936f84f9addc53d1435e3172d9a6cd10be16c97ca1f48307e765eff378a5b35ac7e11296a96bdcafa4b66ba94124ab76255ae9ba97949f76083f17157794d7b2e7d979fcc26dc8610ce1bcb65fc503ed2e0f5435aaf50ef541dc7aa98a99a07d74c5b3c48231e5114358d61e667750c76c726c25b346decde067557c731736bafb7f95c16c96cd74dd440f433421,
0x5da11694ee4317b57895482dd7d43cb64dbdfc4b5636abc03337c4cd7e97ed44e88b66af1bc482f127cf56556320ba103fa82abd58eb055971271b255aea5e46c4ab5e7f97e5b79fc956a1996cbf89f8c11f128944f4955f07b692822a6046ab86fd446d45aad2ee1eb9e81e99a7e3578c765b30463ce25118d692abd8e5044d8413510de5b3492ea1f132305f597d8a96cd74dd4bc20b4332cf2557f12d5535ecb9f65e81e86b7218aaf83d59818f8f0de3766fba8fc171a948edff23992ad74dd4ac1b1d9716a583d43570f366b0896e4308e7bf2309608ec5ab4cd7d3752f291c4283285a24f21e5c754c59f46de0642566fa431750f755d65c8894956af1c85bc482c82eaf6529ebd1b5752f1f27216f1255081651a94d9eebd4859f42bc8b563ea2d36f56b6d15635675658faba62d950da9b48632d54abcb5e3e8f380f5635f15675f556d5739ed7f92c52ccb6,
0x779fc61907660ab1eb22cf5178a7d022ebbfd77aaf1c85bc4bc636aea4caa5da6549807b5b28fbefe2de28052344f9d950543135099eaea5e3bd1f38ac6c102ca3529b3dd7a9082c9559e7f1b4971f6a530383da8319faf727d8b24aeb1fed3e2d549b59aa2ef25f12495f58faba6bc889af3293b916ad6fca1e8c29c873d6424d575ffaca4bd4bf18518339f27dab1f511249a66be9ba9784fb4229d71daef678a0db907ad4a33e4920687b51ba89e39fedb5d9ea36551180d5c58f924d33ccde6e6d526ca493374ec582cf55e1b78199be1ecbf4c64bed158ad44dc8a768b54b66a6db9485989f4607429d373495b95f3c2bbfd93ed5e33d626cde6e772be786f9db50f716cd1b7a878199bf590f662e5f3aad8adc8b56ba8d9a2109ab43fa821f482eabef65635ada15dab059bd5956c559e2056cd5b59e9495ccc567b5b8ff267b3aa6496cc03c9255aea46d42,
0x1ab905d5e159c56f64dbcad578e432678d8616955734d57970e80af9504b9097c6def671764eeaeb08a92b5335f52f2ffcacd333cc7acb609319b16ac6aaeaf5aecaa3abdb12db7db5c80decbdf5e845ed26527913f0c10c62bbb472c5efdb4c7712cf5752f23e67d6d5255679e1482cab5c54925fc4b659beabd20502af45d26da13e3dc99eaea378a93a4ab6229e8bd32af532e195b982844301955f5465019136b8d696319761c3e6b8eb9aba2bab7725b2ff19fa6696c2f29ba6aa2d25b35ae49f3a91612d9aea3c2a3d9059248199bd686abd67520ce655fe853160ae1924d5e33ce2b407f2b1954ab2b3d578e431b368d3cac65daacb1b57528c627195f15f3898aa5c6771255ae989251ec0ccde8ee84ec6ec6a4935d43138caf8e1cbe6c97146c9e493578e42de2ef368d3cac65daaca4175d4bc47b3618adfcbb5a3614ddea6cd10aaf66f679fe553636549453,
0x1d427042f9954b8d133b8902d335f4dd4bcb33611904840e56ab9ab73042fbe0902b1aaa4b1bdac543947df7bf869aaf41fd46cc21566a7116dcccfe8914fba9988c65662a15a99afa6bc2b29bb11976d66bdce2a62ef7fdb3dbc19b3fb4da2555e83eea6182f1eb3150e95faddedba56a51149757372acd4cd7d35e178c1997cfcef1ef1ad320f96cca78f698bd5e390d6797c5e3578f9390d67bdcf7fdb3dd45f3e6bdd367bab81054ae5db5d4bc721a097c17678b52b135a02a070567c188b1adf04deea66be9ba9794631103912f0158926e45f2433715bd92a700b66abd0bd07dea4e8f1ff1610c84bdfb77a24ea75fadba56a57580e14596cd53d15a493578d315a635effb6b85449a6df2753715bd92496dfad148db5b6bb525f30c8a65e0d04a56abc574b4b4dbd4a38a36d57df0905a63a658c88b58ce8beb3cc12aa5e634f2df40249a07939d3945ec5d486,
0xf33e9d7cd025d25da47936f9832d9c211ed34fabc721249c1f779deabce04150295496fd84c70f9a3ae8de3b6c5df9680e68d4fedd566abc59ac3e24dee8eb357317be18bb4234698b5df18bd7514c69e62e62f578fcef1ef1b62f55bbea8125f42764b8d5e91e4c5d5d6161a02bd5793aad317a66be98c5cd5e37f68f2683ed72826bf21f18bd6f8a04be333b28062dd2e247e81abd18bc7697c62f578f6aecf16b4133d6fc2667625c69f5d4bc721b7f2497b94c2c34fbe143f7b38bb27757586bdd4cd7d35e3b3c5afa1b1413be3ef247bdd68b622ba194d3e8d3f095ee57586bdd4cd7d35e45ab637c7df0aad1669f578b26baec47c0821ed8b559ae1cd3e634d563aee164cec5df958ad6558a566abc7217ad323355a34fb914238eb34fabc7218ef2f8d3eba8a63177ba3aec5e3b668df94be53f5dbb7559aaf239e305df4c5eaf1c85eb708cc8e635eea,
0x1ea568f168da72672a2e62fe9de9da3b23a29e636748d2367609be3da2d67327ae91ae819d19dabc7cd9b34ce2b7b2476e43267d978f2d9aad79178b775363317abca5d36f4792498332fa466b45cdc8f5ec55c5b2282788eeaf08ed663177e77219334cf1e6a28d3536e92873d282cd355e17ce9b02b177066dbb537592f5af4b35aaeb02cd6612d98bd335de3dabb3d04959ebc9adb55b16aa5a2a0702a6c6faefb2a9f062a935937bb7138c36777b69b44b453cb5b23babc563e041176d888f698bcc6bdf9aadc2a59a6dd4eabcc8487ed6d44f51b3292a468c88cedecd02c70f99e2c8f4e16c2ce87760c2df803a739517317f4ef4ed1d91d14f321fa77d23b469b786cc8dce54674676af1f36c44c5ee44d5d035f9e314c5eaf2c45662f9f9e314d5e9df62def54b4566abc721b7f249b11291c19317abca59191fa9757c70e205317715bd959a24dde8ebce1a7bf3bc7d8bd56d4defae666f2df373,
0xcd7d35e4c99e3b98f596c1263358d62155d54b5d957b901b6b2b60153e9840f476abf4ca66bea5e0431893aac58b567d9eb6b62fab7a62d1f0cb4abba45244f4c2fdae4405c055e3ddb1edb5b20aafb1faa7ab0d1dd851a915d578815a99afa6ea5e591e8566d525d611904840e7e3b9dec038adeca928d9cc6bdfc34991a46d57947f9b30dbaf8ba886da3db09f33ba99afa6bcc043ca4b31af7f0d2b3191a0f947a9d54cc3e28c88cee02af1f9dc85f65e3cc4ea6da1d9bcb66185dea23b36fc39de031a78d9d5e43cb3601f9dc85f65e3cc4ea6da1d9bcb66187015788f25f4da2eda68e3c3adfc925eeb0929126b5758454e0299aef1d9e8249ac91db12325a3526c478757129919ba21ea66be9af14dd75d88c87cc5e635effb67b767f69b4b471d57a0fba9d22d6eb44644675c54305b75235495bbf66f31d2c2d25ceec185bf00366ae1b16c5b988c4e96de878ec4eeabc,
0x752f0eea07cf43b9379392f478ac6177266638990bc6bba56b802cd3610b913a8c9d9b9b93f1371319dd5d35e798762c7263fc602ba978c0eaeebfac0ac02563610b914109b7a22e878150a56ae9af0acf52b822ba7445d0f00a34ad47fe803e684adeba7445d09b195aba979c0827db8dbac543b83f7a92172f478d9dc645d796f9fbdd5ad22fedebb7bcb3baba6bcb9d43d293945ee55e4c964d845b5613a4f0b26ee1afb6b2abfea66bb642e85a852de2ee6e31a2c1e611a5d9ca2fee3912a49dccaba978812f9390b78be6c78bd323610b9a20a576e8fb935b32abc767771c132e77e9ee54cbb9e33205ca1f847f6415d1c169b7ccaaf2e5d98d9eb83b3d6d1221b7a14df3de96770d8fb9579c082c0d7ad6199eabca1b767995a1b205d6fe852cf581fdae8e575dc655e555d766557882e0a218cd67a9b1d3c6e5d98f02e5967b32a,
0x69aaf0cd0b65f2d355e29bac9aebb119dc33ae2a366f0b26efb6b2aa66bb6ee6f9edaa87633b579302f47ab146cdf3e810ec87da62228b207a31953a2b751955abf2b507d1b3a515d09b790fd5e0eccc2d18ca9ba8ba3caad5fb64dac95ad3acdc40f45f145a88766af1ea5005415a68bfa841b933ce7dd0fd8a2da6abc77928a2afd1d12bdb01b9ecd3753ab4d45166c7f6b7899c7468be36fb03bd579c0827a9a1f43bc036a7ba91b3a19d5939377db5959655ff5c95335db50b42ded8acfa4325832c9469848676af09d35e5e8f562be4e43e8b63689b7dd1e0088676af1bc6e8deb66ffec85bf714b97d2cc055e7020b036885eb6eb4beb65335f4d79e88a4ad9587c7002e7adb663088a0ddc6e8e52dacdd77d1578862603f695d77194bc055e7020a886ef5eb5526eecc05f5d74d53d744525cb2b55e4c964dc54ee6d5847855955335db7733baba6,
0x175ac3146953055d35e3bcad5e1c55e51a5266d6ec2a59d7f2c9fa2653bfb4c151d6551a7720c6a54915d17d4e218380aef5d6914d752f1f8dfb5406a145a6d6303a17c49ab48a9b9f365e2dfba69f2434e95f82a66b27298ac7b08bc2b86bedac8affb78bf8b8cf9216a85df4f4960e43e5bd1a5b10912093aba97935e4eac52f479845f23eb721e84ed82ec1f992ca7ec7fcd69b7c252bb4f6e118541cd91b2452c83016c986585585c9d579875cbdca973d16b31b92cebf961993e23cccca7a2bfb5174c118d655229ac10f4d5e117d87a6525eb5fa586b97663ec55e36298d3363b23043d2dff1ff08644e40f4f76186bad2a5e8e0aba978e46d126c855b7f227abc8d9867b7f291207aea5e117d9eb47a480d06d43cc045c6c76785b4433618b0f4d752f1d9d504f782a63e445f6ac57217ad20341b94935f364591070553934c949759fb34c4f66e66c26da54,
0x2525d15e375aa9efae33b57833a4e715cfa5bd7fe165c6275335f4d791e842f562918a1da0c999d99f37069c462333613739075a54380452650ab3b3c5a371dcfaaf2164aeeea7669ba9d48ce8463619077fb28bfb08d5793b57d0b3b1126cddf62bd7636c911aaf030469e78e9d4467fbe87d9d8d3113f3715a8d3d5389b0fda7624d11ab3e1a736f77911b3eabc3f83069ccaecb766ef78d8469eb3e6d936fcfaba978b43f830680dae78dd54beaa438cb9c3fa83dfbfd8d915284b1b234ef11e98c6e7cb167d5c90d3a578d3d752f1c85db636c8b04456a16b88593fa41e3cf0166b4dbef45d85488b30936160ae5b9174547574efec8c68b768b62a48aeba8b56b182611a63208afa0453094f1b10dbe9edc180a83b0c9b185db2615c15752f0ad5fb572e8b521d745694f2e99f49839b08aeba6ea60ba13b114c253c6d4ec49ad36fa7b708c2a0e6c22b,
0xc1b0de4ed2af1c85db687d5dd5e59670e7db2222bb3971731fcc9f1e66df35aca2d3118dd697fce8a91d44e8935535c61c8aeba8ef37a25488b31d18365369608ec46345f602dd6b4d57982698467fb2279da52689e89705578fe649b50227aa49c376332911aba6bc1a7e84ecd3394cf1c2430c494946136f9036993299e700a4da6a229a422bf169aaf1fcea12c25f4b98d3d5e390bb6c6de088b05433aa62c22f0ae1ab02bfefe327ee34bddf4cb7c87b6092e98e1219dabc8f17a607d6f9390b788ce8d3d169b7df4d3cd349eb92b31e02b0c33b5d069bec304b2d354a4a87b0cc8663b9769aaf13f54be6fc8869eaf286eefc674afcb95c94a14eb4d6e819daea36228d30cecb1b638c32080d06cd834e454cb1feee244f82716a7af46eb4676af1eb5444c058685b2a1b08d3d335f4d78d827b622bbabcafeb2cd325949455248bed4d73c65e7ad,
0x1e8ec4b7affdf4b8d32a66bbc8f4217ab15f2409318fae92dc8676e857bb112bd8abc76757758ff43c2cdbac0cb2ac8affae4c87f5a4fdfc4ac492e5eea1e8abc8f4217ab14fadf2409a1b7211e9f455e29baebb11ac7ccbd0947855395915c96277732b36d59955e47a10bd58af9390db1b45b87017464494af429cbedcb2a99ae4c9bb13f6c8ca562d8f455e47a10bd58a812f9390fa3d15d4bcbb090209cb833ae2b825ff96f71a1649d5d35e17a611ec1378da4bf8d60c7dd13c81b4c949e8928466a46e1ed56c8c155e6d06128d4fdc8598516415ecdc94a47346184b695d4a41828bee231dd0b23cc92ea4ae1e6c1ab4c93591672d93a4e5d96601a4a52af304466456833b41192944f44b82ae9af1b8946a3849495a5bc99073730121cb3a527506b473c71d4a55e6d2ea7ee7a936f2243a2c5172a3207b4a2fa40e5cf68ec907,
0x3a15d4992db8b28cb72b257f2f4c1f26f1ba5917610c6cca8c7e9dd034358a845b19fccaba932a118870c2ec351bedcdbcb2bd2b78bf8925a32d7d32abc5fd5936232edfc4dba99affae4acab13bb395adc1b6af62ba6bc8f17a61706f9390b68b78f61e94acff00fb37131fe2af3b0dc36ef153ef5bcaceaa496bc02f629dc7845aff622408afec50e3a0fb6b0336f2cabff27ef4afe32f64975f0e299aef0bd303eb1fb31902676e8578b5fa1578bfab26c465da385956275335ff5c99b72cb7676d52b51c55e17a11965026b16e56e0dc85b47b06df1537c222f9106a747038a66bbc721771a193c7ec44a06fee38291ec575264c232598f61a8d7fe6ddc6be99955e7029bb119114e589d4cd7fd7266dcb2dd9db54ad7b157908d465e5776597cae0d975c85bc5b47d0cc2dc2cc71537cb3d342f88917652244abc767e13b896bfd900877d1532,
0x55e25248fb0edfd8acf8dbee852894abc78376332bcfabedd87fdba1ec5145c17d18a52af152648c8953dea61ec747b1579d058f7857db96596f5915c976da07a592d9119a143bc84fc9bac33a14cd7d4bc8f17a6158bd01fb31b3eaf50af21c21da0cbb0cc633d0abc76d5635f15675f556d8d31c5752f14dd75d88fa14231176bb6d021ddc990f8e248fec4501b4d27f6822f5350bf37e7429d8ca2cdbd1038a3b86cfa15d4bc992dbae74059465b9592bf97a60cef493496f9579bc645c635fe995588d0d6e137339995752f3a0a62c2342310e2cc5a8c616066de5957fd84d4ce4fdbc5fc6485b54fd4a2546457f287b650429eba9742870b0336f2cabff27efe32f73b57c49638ae9af23c5e98524d259f5be55e7216f1af11c6a26e07d2631c5750c53177916b9738c50dfbc88e55e6df45ada2beabe238aea0ce991a8e6dd7fdc6be9,
0x177233aff2659e39e18b4f72ba6ea5e76184692692ef63657865827857db96596f61397f7cfa07f1ac1b1d2c1971295afabfea273087b82aea5e60a85790e1d7ee4d96419ee1b7a1d742eaa88bd1883c155e3f8c9ad8ec81dc9981d44f734430633b42a24af728fea056356756d8bd7f18fb65aaf0bdc8eb3c2bedcdbcb2a99ae1be7d03f8960c96d7d5ff3b4b8d60d8ea28a1ed458c3b14cd7d4bc58fe8308c9663d87db58196596f5915ff5c97cfa093f7a592d659fc6165f8c7ee44f906032b3195899252a486d43c95a938c6ab141fcdb154067532ccf64756e461d9f428b61373ab3ad33916519dabc53762393791353932b3b962643596ae9af26cd47308f1ddc0f9f41d865a4d64e6a1ca6730a52996f4a2cf3c5617ea05ac95a9668ed3753af62941d31fcc2fa2d672e2cf57832e33666666abf2a473a73ef522fbc91a4b2d5d8553ca3f7aabf62863c636044ee,
0x436be2be6e344c552ee28ca99762ba979760827386b09a99b78cc9b54817a4be2436392e0c87f7ad82e870a4b683855d02ad2a952fe155e14385433b8d33acedfcb42543d0abc3f52ab7182982abcb492237c971c55bb4805fc7ad44f2e244a308e68c3b421160ccaa605e2012235c27574dd4bc5795b75fd6591713a64e2b82165196e564aff302f7418464b316a3ba5ee2e70378c9cc9a947d014ce61b252907dd9a6e2631750cb8cdccaf7299afa979d0611a491fbaf3c245dbc5fc5c7ed25a663eea0db261561761b61f995b2d9c96e3c8cecce4cf684eb62faa4a7ab5df54a89e850c6c08e9c686b109badc672f0a5c3bab1645fa14cd7d3752f3a0b1ec22b98261192cc5a8c7ee6dc61f6d6456065957fd84cc1c885980d7cfa093f7f12b785192da84bef70a0460f0377a8b2939e60a971e8b8eb9a632656fe2ba25458937b5d592b52790d
]

private def stream9_1 : List Nat := [
0x5e33bd5bd78be4c22c2ae42c2ec3260e5f2da27422b5f136bbc97d4716ba8b877308d62b938f48e290d900d021db64c2ac2ec32c3aecac3e4626699552ba11ac87a3923369ee66a66b22b6e17da819d2e6505231a3013073a115d2b1f020ac9486eaf287df3d04403578a6be3204be4c22e43d861961761585d2b36c950c49bf9e33425b1e9aea183d3cda26025db42ec5335de38ab08be4e42de38ca491fbaf3c2bc585585d865874be4c1d87e2d32a97296e2cab72c58caea5e2e1dcc22812f6ad8ec556b0ae3185d864c04c1e84da25db8cabcbe3aeb2b32b7b2311bfd675526017b15784e7855335c970d7f56f199761715b54ac5dcc74665578e2ad8a189ac91d70746af391d6595992c9b6af24fe325a3662057ab5eb5ad1f408d3e496b3059952979fc367431bd0c10ce9fb92abc3f52abbf8676872e80cb0582a5635f1e82b2af9b8c31b5784267e,
0x4835784634c4337ca8128476b3aa926900aa230f66325fbc0a89d111dd5e5d0bec9b791dd5e390b689b7fe4d9e5f118d5e38abb3bdea02be4506e36f159d549805335573b76f070aba9c2990b28cb2333c2b86b09bfab78918ae295895a8e8ccabacb2ab263d2fe255a36657aacaac740d9e8d3e473f305231ae9af1c54725b34414bc98acaac64aed1eb3ae26b425423d351315db619328b04addb03935d30810917e72abcb4971f7857c970dc55b2105a5538e299afa979302f308e30cd49663579e0386f1ac57f1935b1d7c9a66a0e3edb261561761b61f995b2d5b8f29c8cecce4cf684eb62faa4a7ab5de5aa66a6851c56111c0e4931c7586585d855b21b3a056356756d56f5739ed1c575284cb179064a74dbd0ece9d91b5932898392c1ec22e3ac32c2ec2ad915e8d98e4d5e3908e4de4381c5530d668561960f6116176156c8af46cc72688acbe4d6a,
0x15791b6eda0833b5d019dc15752f2ec104e22370d6135cd7f16f11c2e8902af8d82d6fd9d8c87f7ad8292d6cda06480c63660a9f689755495c3eee5c2da44cfd37cb627574086eba8a6eb8436c232092cc4bb4cdce335752f264c46f43ce2230821b7855396136272b17731d121baea17a618cac525b7c90ee1dc86eb7e616c8d0f684437578e43d82018738cb2f896e888c9c8c223aea74a8dc26edb315c223259a8f29991dd19988d64476a72c26c4e5623a256a66abc2f4c3b847649af9503644a6b96a52ba2f06f6261a5f20c5d323ba9b890494e9bc48c4936ba6bc7157677c94a5c87b0f8d1270a4c8eeaf0ccc46e1aa72c26c4ede32665623a256a537226daa80f91dc6334032f24b50e66abc9b4c0ee3311db78c99c9abe551b50f4198197319406cbb8a524833719aae8558a4ea22932a0f633d2f9890529465c59d32c65eaf36607da75,
0x178a62b8ec224762e25933139846412598b51d25f39e15c3584d734c0feafe2de2ba332b89c55b2a06cd1b356329f5651755e5c4d915b957b6086dd9f5237918064310dea0e91715297b6694f950ad7ad6b67a34925b9fcec6f37155e2c9b550cdf2715995015b957bc2e6062eaa83ddcf992a6145caddada03833933d1375f95239d9950b0dc46b637678678e2d238a4812fd033c2af158d7c55957cca7e26719b35d8d094abcadca8d037d8510679941e654cd77932e746e939e0c26e1afe2de238185eb18c3f632275335d3295483c64098cadfb3b92d6cd10a06480c63660a9f68a18a4ae16d229be9c630a30b4cd778e2a3934c319b34bdd621b24726d7397678a2cea91ad0c03e3299aef2605e611c618c3f75e19d7843bbe438afe31f6d32d958ab0ab0bb0db0fccad969e4b719d99cde0badb6c742f0ab9bb29611adfa02f9b271d6156196171c5a6f119d1c519d,
0x21e912956dd8f2c103db4151209ff5752f1c85bc636b88902d2f431bab2bdae43080bd0727fc8977cef6745a8e77c7255e741f22af7216f1be0d997c8fa6d7ff7fd579d072129be449655ee42de2a82f91f4daffe7252e19f08b4d5e390b78b8abb6ab1af8ab2ab4af9ab6c5edc55d3752f15e57f59655f56057fe6de595f6d615bc60edfc65ee76afa29715ec2d2dab25b4049689e45a41376cc5468ae7e21dfb417dc0a2094ad7fdaed7d5d4bc43b7cabfe166955c6bb0b4d5e2e1b75917916cb5d01f3c969078d51231763715752f3a5463112cabcafeb2cac0affcdbcb2ac2b8cde32430b332aea5e29baebb11ae3cfa9cbe6aedbc2b7893a64f42446661613a970cad47dcf8de6cd0cd5d4bc5795fd65957d5ff9377db43b449d4d42ead5b54190c96b99155da9decd125aa0e64f40cc6491a4a84088332a1f77732279b9957489650ed5e59664dc9d5d4,
0x3b091293ed136ee32ba9791eb01fb1fd5d356361b3c9ac99d43d7d5a287996932b3192a1fd5788e75de8b2e4abc7216f1b31577659941b832232efa081984be7ad663a1931d2755e139a15e15be6655f393fe6d50471592da03f958caa559412ba8098ca65ec2c2234672431722ad4494077b321234825230675e169972253185e4aaf2722135a75a919dae4919578daa8c9caba8b8633a45a1151f8c6c8f95b34608dcf8d676765a12a1c6550cd81e926bb9632ba965edd6b876430e633a45b39040f682547d2ad6f8cb18d91f2b9cb66aced22d0bd295082536286c60e4935bf8b9cb66d258de32b92461f2b6548d9a46e33b5d35e234949d8acf2729caba978f9583b8affd7218680b164b867cbff55e0c2a19d5edf392991cab1ab2ab4b8d132b6bb1c54b7fc5ec92b4229eaada1528655f152d9ab3a542b4230b5d4bc8ddb2f877,
0x21a51228f061fca0ed8b6f6cc4af32abc53762353993793b44ae85d4cc65295d4bc3172264af3342592e3499ac9ac0f99ea6e644965d6148a99c192d6ea6b3352284addf67ab376f5d0ac4ba7c98c86a55a6589bccaaf1d9dc56fe7c8f9729818513e55e378dc5f8e146cdaab240405e857cda2dc3ef3ef9f9e51526d6ffaaf158d7c6cdd7cd5b634ebea5795fd659965fc5335de351cc23c5e5ce027573d6bd66d748f5a07e1055f2715a0af9b276373729b9338d16e563d4cdc093a925cbe82f06186d7d4de2463597f8a66bbc272bcb2cd74de3fe07ad055f240715a06cabe25365f65d957224acff09d5d35e146d44e30894f676f644afaaf1c85bc5b46575f3ff07c32bf37120fe2ba9794631598b51abbdbd939055f27b3715a0af900877ec44cf880be5256bb813935064fc8d59ae8b3ba993aba628bba14a1124d6d651bc895798ca899351d9,
0xc9e061e0c1bec5183141da96f51e92fea1a14cd778f936ac96b01b3c723f104dc5ef7247f0e2dc55795aef4ab82c923482cfb2ec8b3d8b5d97c89269831b64c74df17d1c5abc6cfbffb31e115098168692d67571ce5faeb5c166dd7b1e4aaf078ca8d00e50ee24fe347a5247b8a958d7c55957ccaa5815d4bc715465ffb00f88baf90b164b86dd751ff46c135dc8611a47cdb3cfc55e54b7f1f28aacf87cae82e0a3299afa8ac6be25da31aacabe63f62c898c148ac0abc5795fd659fc2beaffbedcdb9f0fe9936af4a4b6818132ae99605a1e956152889efe30d2496eae8914c90031ecce953a64eb134890d6bb4c74d36010c9bec0abc5375d76235395df9372c95e344998ea60c7b3327059921e2f3a92a87cb68d5a56a5299aef0fe7ca685e96826460401fb52550f6bb1ab3314ad18f9955e5c861720261460d4feae9af1a1e9664947ed9157f1,
0x6599b7995752f1c5518ac6be231b36adb6acabe611461ed5795c37f526176ac45293aba978daab2b33f1a6855e5967f17b3edcdbcc6bb3bd2b44cff6d90a337e53279a5b4125337504aea29a84c86f9eb55aae1bfaf8ca6b2feb8abe27c640ad82b13e57505c08c232092cc49dff3c2ccb847c680b1643dab867cb51e55ac018775bba807179217511ccc6cd2cd537539bbaaf2e26850156c96957a02199fcd0f4b5af3423d23b2fca3e670afdb34e893a9bdb830e8a0ea22a4fe6b7acd7621a36d939eee68518c93676b231e477bb355e9d383d77263ddd5830b79a998d45f3ebbb1daca923e7578a6eb27342fca70aa72f2eb2e893a9acc830c6566d41ee85d3fcca4e3c677676b830b7a658f4d0bd90c6923c74cd7d35e4d0803f29c2a01bdbf9ade3a121a889a1f6dcc46a4afb30ecd74d78ac6be387300bb77cacabe6daa8030b1338cc9684a866d029f2538a9,
0x286a66bbc7217a72f9ece2ed04c9cea80fb5d4bcb8f2ed4170138894c5427a9a1f8c743d985a018bf2dba155e3e47c2816e42f5a0fa4a65f50ccd298ed0aaf1e9e4ce31c9d5d4bc715767043e17c902de9f809cf6af5f596ae989355a4731025752f15e59645c4e2e7a30f6e09ab9244ea66be9af0a1434dc928ba09d578b2407a304a66bea3cfbc29f09c08c0a159cd8391198aed25a2c1ed6eb5c33dd57583bab9c95aa9ca9b8d988341f10c66f2f33e574d54a8df6082768574dd45795fd659fc4c6cc95f56057fde95a161685d292d685ec326eb5c3b5f1f17732a3861f1abac2eca72145378ff0c146f45baa272c062b42abc9ab5a340fc42e546aeb896853412889e497902042d4413a34299afa6bc53be16fe506d0a66be9ba979e34d0ccfdeddb7c14ea33283313b7fbb50aaf1c5518ecf32a636d93593ad7de6d5c4ea579,
0x1b56267195b4844a7e6857fe2f7837def2fecc6939bb5a96f157d1ed39ea09d4a3f7419157149d5752755e38abb3cc918f6a4d6542f36b42b3b36aea5e4d9a16611e62304a113a8c3dac06b257582e2b35a24655e57f59666ed5fd804765859b99b1923d8bc1f08c364ce30c12ba8b0f22ea6ec46b964e616f9718c88c7be6d30c571e3da69a68e7c982bac1cd785c2ae9af170f4f3cb26718682a53358f5422555da2ae2af38482af907d046fce3c833fe2fed63b00b849b6ce17048256ab8ae9af0b64713e513ec8f1164a4d125fdf3431804b34db5e9479534661a91b05ef2a1f55e390c79e652505b5c692e7c21f3e22a494cdb7855d4bcb7b07d7cadf5056869e59338c3273a9d9ed63d2384d07a52b5a8f40b9ac04f7d5c62a47275750c9db754a523d0168633602545724ca3898882f855b3129be4a71a738c1da4996d0abc7d72f9f9e1e73e54f549,
0x1bb5c65fd5ffe155e2d3cdc28e12616a3e4cf9cecd04e74c722f079a95d3752c0b64f8503c28b09123d47c94da1e946446c51bc305284c5c8d46a2af169e66a34428f0aa6455eddad4ae9ba978a6eb26baea72b2ebb758f67b266b32a71a518e894f2be4ea6532e46891999352999247b6ea35ab9a5466eb35dd60a502e84c4956d43491554e5161179e12e14b57e13732d7250f08efa7cae2875c7553af8543223629c273e30ed4aea1c2acd9d1d3dc8d0d4189a891aa3e59281c25275111b17257bd056f87c2a5a293a888f18d8d8273a63a3983cd4ad4162a46a8fdcc803231311cc159059989978b08afa72ea2af3ccb4d43d4d8239905a65a638b5d85ea29b1626d45752f04964e6294a47989b6ea3ef99698853901b55265122a1313c5905d8391c9530fc376d6697cf6706704f1764e74f50a94dd88df3661578ac6be2c05655695f340,
0x37ebc1c2f9932d010a23869cf6903c9c757a7cabc5375d79a15395dbb3d3485cf6322670a3b0ba9e8bae55a55ebbe80d0bc663270abcf1696d6fd52778f30f1a65a739da8b78baba9786242bae75795fd992c0affb42c2b8d70670ab12f527490d203391cd32c82de95794cb231eb2bb2dac6b10aaeabdb42c80d9299afa82e7a590f8c232090126cf0b602ca30f6ac95cc02ad1eb739303b9d92af09d4292d6d5e9587e11e6b35f65c85f9e4c6c65d2d2647180b36c299afa6bc98db07abed94ef829ce40a0cc4d4df444df6157972360fce64e62748b0abc60287a92a46ad19842469b0a51a573f03c552a8059ec531db75dec29614cd7d35e4d0d0a635c90d3a8ed94ec8141d3c989e8a854cd779722f96a1ec49c5d4f458809b515d35e189a1ee2350d42997a948f51fe134341e946448bce04e8a22183556f929ce9c60f0bb998ea2ba862,
0xd0f4bce2754b5c5d939d52c062b36a7e53854df405469d134c8617b35be755e0ba68681485a7f9cf62e9b361753a2a058343d29c2cda8b5cb9fdeb0abc9a149332b745687a5403192a7394de92dfc79062a691c2a02a1d58a0ecc7ddca5aca9208ae4d34c717de7538085012af214470d39ce645bd5d578a72a7aa43706907266a82bffef06c805435fd7dd6f3a87545ae7815ca2b2aaed6507e72a4d9a8515c9a698e2fbcea1c34e73b516f575335de0ba684de062b9ec5d34107ef9055ef4ad070a2ea5375d75395db51992938519b4a36804a66be9af2684cad5c3f7c83015798cbd2ab09e28f37d404dc89aaeae9af14dd4e4f855a80632ac278a44a3d49d0103eaeaea5e18ab9d715e57f664b02bfeb0ae35c1ac4852e67a990da6722929d9a0bcdf4f94cd778a0f34283b88170fdf20c055ef4ad07c7b174d3851755e18cc3c995950d2,
0x22c88236e99ed229a7470c49dd91d5d2e4573dc1afeaffecd53247d9c9bc524dc95794292d7a59a17a393f05f56bd82bd2af1bc6dbcab66865dcf92d6694d9106fb60a4a72eae4ae98e15f950053274784cb4c91891874e73e5752f0c5c8ae79a15fdfc2ffb78dc1b8c656fda7cfa0310e5e8f4a2af99573d0a8fcd055f32ae73f574dd4bc125988b859461ed5b959375ac2db956d6bd6a926d05dcc93eca3cba2b5d832189be52b3f251eea78c4c77a5218164d33a0baba6bc172b1af8ac302bee0df2b2af9a012292dc6898a7f90bff152f16bfa55ea22a0e4a606db88f4c64a36766d31755e0bbf130ae7ad56e7ad73017c3e6fce5de2eabc6f11736af4a4b680fd427b178374dae1059aed43dd154946848e7a53bf1755e4d89d427a50590190a87a8d4f8e8c9332ee507bd10613bd0aaf0aae65ef3f5d0aaf8d156a5567ea6dd6bb745,
0xcdd2175335f52f1e8e2aecfd09936d955bdaae1b7584519645427bb2ae41b48e55ea9ad8586cf5493e392fad795d3002cfd7496f6305f30529ad919b078cdd345061b74df7a574d782e7a2b1af8ac302be5655695f3242c95b5c689a6862f57fd7f4887837cdd2fe28833ee0689928d7a5335f52f1e8102ca32dcac8835bacab56de81b3c936b5eee649f651e5d15aec190c4df9f97534c717f85886589e95787e7a3a6bd8bf397d366f17a590fa17bd5c2542a92a9af4abc7833859b5752f1e941b3391e948e6d5542fefe17fdbc49da896b9b5d8877ed31f046d3a6fe9f202a1de95780b2032151b50e744f9106f47515793274552550f277d86ae5ada7536d27cedca9332690c7929b88b6593aba84e50f4dfe752a9108d58c48badd8d649d508b8233aa8a239454bcda7db448eabc6f19a15217452395e57f56057fd6164848eabcb05213ad7afd3857e5,
0x586105e98699e2e65b1e4772e4a439445dba0bc163f55e0c5ca0260d6146bd5794299367d0366b74950aa6aa4b83cb0d98d97a898b970d3ff449caf4d8be3632eb7210375a9bc5fc59231b034da99aec148345d4cd7d4173d2f63630970d3fc7dcf8d607c6ec7bb506c29a6cb72b25b72adad7a0274ec56aa72a6ed9bd62f33638d80cf4abc6f1064327e41664aa2ce8fb2e8aa4aa429bed222e62f6db10d5570a21b050e6cede59f4e5b8ea5064ed1cb398f63dbeb55e3e1d35f9dd4cbe9f95355e36ea3eb90bf583218d835074827574d79363e37a5272bcafefe080896057fdbc65ae180caab28da89a455859f94fb455e385da0b0a8e0bc3042809242daae8aa4a9be356d222e6431e2cdaa4b4f82cabc213ad79cabd34348a70afca5f31aa01ec5adcf8c6f402913aaf26455655e427ef578a866d5d4bc3229990df3d65c37f597f5c57152b3,
0x62e4173b8c59738e455e522b1af8e1cb0c0af95957cd92d64488ab899c664f5ff8a35fd7f16e9eb598d97a64ae1bfc5767ce93b3fb152353495be188a918523f253eb5752f3ad5eb313f5ec6c5c34ff7211caf2bfbf857d5ff6f17f1064b5c3160766a8b58597b9219d9b54640b1179519d2d869028086377a29f3a2b87a92a6fa678d58b990c78b495b334366abc841239454be7216834fb6ac968c8f95b3692f36b860bc8eabc859a02396ca4b69227e08da15790c06378bf8d45d41d79ecc474ed5eaa46daae1e4755e02c45e303a5b0d211cd9a46a14d8950a429bedaae16a4a4750db8daa67a738deaa29bf64b48eabc859a02394ff2fa4b4b06180c9daa2ce14e8a4ef0992d42ff6cd4d4f5be582af3f8be2bebf8ac0cbdac2b9299afa9782e20d5795fdfc5d8216057fdbc5fc5c65859c052b685997b9218516d5719209fbb63fb1f9c934b7327ea,
0x140ac96bb0b8352169f50747383560165d0da3cc0acc3552c70e1b04b329adb05b338bfc2c2fb69aa95a7da8ac5b34b06a7df328e64e87068f53d8a9a3c5e2f7b9575291018424535b250c69cc7b38bbaed7d570e655e032193f2872ea6315d41220580d255e558d80bf10084de95d4bc7857a2e37cd238af206063560207b572af3a0608a5fc9018b31b97e1456cbcce7fa74570eb7cafcf2cebe33db546e8d937c62ba978de2fe3725234919d1bd864b868fee42a32a586031c4c22a9ef1c6f59848672ae7233f72aea52a8b8215e65ed6064fee55783172a7524168fad8a9603fadf85156fb69f18abc7f1ad9206f3a94301954b5074827f3a37eb6ab96f5a99afa88ca136db75cc8aadb3570db3c21645427bb486a9a606c2a4f5a106d9544c9a745362eb6938d80c60a18b9759fc674548d28c6efad5292a2b3a3d6aea233a546,
0x4023952e79f17d272306074950910b01de95cca1d34ab57a732ba978f4086035952390bb6b68b78caef62afdf0566dba4a6d178e5f56bbd2af072e54968af4adfe56b37129d39a9ae648352192782f8f3a28db98aa69b7062470d33ecc692ba607132dbca6a4836fd82fbdaab6d26544d24d4a60be9066e07e4a60352ed2d4e5f06a4aad568adb5795b75fdbc72d36c95fd6ed80649501d96f499c7142e4e56fe45cdb64a5ec472acc691d35ec6514bdc8839438a6a932926a5305ee2e0f40fc949cfd255e3d1c85db5b45bc6e0db862a6f8405f558d6bbd29e99f3a2d2290bd2d0242a4bc17bd2b3e6ddae374db94a291082ac6b5692a91e84172774645256a4ef0697633d2b80882a1011542915750d94631573d5a8f8afeb2c892cc6dec1f6e4657cc21dfb67ca4ae8ad763566bbccaea5e522018bec6330f269ccba1939935471291277,
0xca4c2d9c5d8dc43a9eea067863aa0eca2c9f674dead3ccbf74945f3a2c38a90d089faaf2c764e64d5d0541d42dd15496de5214c91ab7a95a79859461cd2f4eb2b3a38c985140aa01e4244a90c10ba2bf2ba9791c2f52105b7c8abc3067d49727bee4331dcab30bd4914b2ed0696edbd495d35e58ec9cc9aa85981c81ed1d4ca36aaee85ad54a524c82c3079157882a01b957a98bfa0d30558ec9ca83a85c2482a66bea5e73105c143b6626ca318871e92e66064721525f8fae5f2a7b8ebbb967994985b70a24a1d0e9e53ff32af2c764e64d541e89cc350dcc8d42d495d146074b78685485ea56968e8eb19368b02e31e2ee66a782373f2af048a4ae8a5f290d8ec9cc9af21ea541d42d326d16de165aab8c981718f1773353c11bb91503b04665224abcb1d93993574132348d30d7453a0c14851d569c8ab950c60a93918303b953d239e804b6de9578e42de36c,
0x14cd7d3752f175cd38162cc47dcd946313d2ef6efe86d52672e9b48290945fa5d15e3be6f135598934a54f97369f521649f5f9edf6fa9881b16590574dd4bc9399352f147a7cac745ad9323b531b5cc2629a0a498b5c2c64399395742add78aacaa7e537d4cd7d35e173940945d09fe57e30f669e3495d4bca4df50e9a3b8dc1bac84182b4d24d485a7eb6dec6515d346dce8cb4ef62f77115ddd13a9e2178ea257a4825b5dae6553650634abcc1395d30555aefaba978ece6ca318aad6b9c7c4b9fd1494cd7d4bce60f2b51dd8207c70e581f7360ffb2cfd9c85bc636f08deb66fdfa6e5d98d8631ddc4b0dbcbefbbed57949f62037e9df5c9982e5686bf1743e24a8fdaaf220ddeb9558ec9cdc942e40e89f7db4df55e5232080df8807e777763
]

private def stream9 : List Nat :=
  (List.flatten [stream9_0, stream9_1]).map (decodeChunk 11 256)

private def exportData9 : List (Nat × Nat × Nat) := [
(1137,0xa600000004402402,0x120),
(245,0x882002,0x8),
(517,0x20000000000000000001001120109c12402,0x2208),
(522,0x160040014600,0xc8),
(1223,0x110049880400,0x80),
(580,0xd602820041886503,0x9005),
(984,0x8002000041800000,0x18),
(391,0xa2000c400100,0x70),
(265,0x4400cc20000,0x0),
(450,0x8411040100001504,0x124),
(491,0x450904010000d504,0x894),
(246,0x44000000cc20000,0x0),
(704,0x8441000024020140,0x160),
(562,0xb002364100008514,0x9c8),
(847,0x24010000144100001504,0x64c),
(631,0x8001160146810101,0x605),
(553,0x2401360100000580,0x235),
(924,0x168134010e000585,0x12215),
(955,0xa400000000000104,0x1c),
(137,0x5a00000006800000,0x60),
(942,0x1200000046920000,0x80),
(390,0x1008000040180480,0x40),
(377,0x120232120184,0x0),
(805,0x4019100140100001504,0x824),
(294,0x4019100324124200504,0x8184),
(358,0x1280000006900100,0xa0),
(317,0x110a1030010a100000,0x0),
(43,0x4011102140100201584,0x22a8),
(76,0x10e000785,0x21),
(297,0x132010101,0x29),
(157,0x201000030010101,0x41),
(260,0x4000b000b00001c05000,0x803),
(291,0x2200000009400000,0x18),
(373,0x60080044,0x3),
(375,0x2019001680804c2,0x1000),
(257,0x2000000000000000000000000000000000000000000000112480001,0x4b),
(425,0x300000011402000,0x20),
(171,0x120049080786,0x808),
(19,0x108000200,0x0),
(150,0x280100104c00144,0x203),
(168,0x1000000000000000000000000000000001201121116c30145,0x54017),
(172,0x1200300106c4a5c0,0x6002),
(219,0x1041b00100000000,0x20),
(270,0x611300102840000,0x280),
(258,0x1600000010512400,0x4c),
(280,0x460004c28004,0x140),
(210,0x1201160506820505,0xc09),
(237,0x1200000006801480,0x87),
(274,0x160400009104,0x60),
(232,0x1041b00104c20104,0x0),
(149,0x9100140000009100,0x8),
(155,0x1200000042800410,0x40),
(158,0x100000000020e0007,0x87),
(178,0x42014100220141000100,0x210),
(164,0x1200320106410105,0x519),
(131,0x400000000000120e4006,0x107),
(197,0x100140810041,0x43),
(216,0x204000008204,0x18),
(231,0x100c00000281,0x31),
(147,0x12020000300a0104,0x81),
(276,0x1006000030420000,0x20),
(226,0x1002000030460000,0x0),
(227,0x3002240a0000,0x20),
(242,0x184304430001,0x201),
(287,0x402200008000,0xa),
(202,0x1423022016386c546,0x68023),
(296,0x400200008000,0x6),
(54,0x100140a10081,0x81),
(120,0x202200222120085,0x1),
(126,0x2010000004e041804400,0x603),
(179,0x100000000000000000000000000000000000020002020202,0x20),
(57,0x1000000010081,0x3),
(97,0x200100100010141,0x43),
(86,0x500000004443,0x59),
(173,0x108040010001,0x19),
(156,0x100110010041,0x3),
(251,0x10300000000042100000,0x30),
(151,0x301011010181,0x141),
(32,0x400040010081,0x3),
(71,0x8201900142810401,0x5),
(27,0x1000000010005,0x3),
(0,0x100000200,0x0),
(12,0x40019000d02100004004,0x422),
(15,0x412000000052,0x38),
(20,0x620042900000,0x20),
(5,0x4200d201920561800440,0x800),
(45,0x600148010141,0x11),
(9,0xd201b00566000640,0x1002),
(68,0x92018204240004c0,0x502),
(28,0xd201b0056c010640,0x2022),
(26,0x4002720150010580,0xa00),
(4,0x410041c0,0x0),
(24,0x8021821024200185,0x401),
(38,0x500000004446,0x58),
(58,0x800324034145,0x801),
(64,0x200b40090002400b600,0x201f),
(34,0x201f68360011144,0x1d000),
(1,0x108010303,0x29),
(21,0x3000041004500,0x60),
(23,0x82010000902100000000,0x20),
(11,0x2080000000002080,0xf),
(30,0xc4000000150,0x10),
(18,0x200100106c20144,0x403),
(3,0x800005c26402,0x200),
(37,0x1200000006804010,0x40),
(2,0x10010a070707,0x455),
(7,0x20180000f030500,0x384),
(33,0x828001482402,0x188),
(39,0x200900013c82612,0x1024),
(22,0x1001b20100002000,0x4),
(10,0x10010a070703,0x229),
(13,0x530947834503,0x14021),
(17,0x2a0002840000,0x30),
(6,0x52010a070707,0x2455)
]
private def exports9 : List (Nat × (Nat × Nat)) :=
  exportData9.map fun (i, bits, signs) => (i, decodeClause 218 bits signs)

private def stream10_0 : List Nat := [
0x8f5dea4ed80932d261c1e1de9ebdc9559a569f04dbf616e55c996d640fd45d6bf7e14dc5acfad192ad2d3a22cabab0c94dbf9ba9b9d3ae10ad3d261c1d86e51e81f84bafdda33d462532b3f0db6ff7166ceb46b4eb4f450edc27b29f3a436d261c2ae646e4661964f6704a75b9513d995585bf616c99503e12d4333ac0f5e11a016cb34d142d49b7199e9c0703028544f58401eb44fab947ab85996804e0648656cdaa3669661667665255c1385b6fd86d2dd9b3997ad8dd712a78956850e05cb09425b3d60c212557c52dd0a56d8912ad262ae646e4664f5144a76704708df728f609ddeb79ab7c32d0a004e186af42ec3876ddad9a24af0f6cdbd87efcd4a083e664c371fd807201fb3d4ba0d00e1c92aaa0b6f28d4eca6ec6ab657e59975f27738658633777ca92ddba55b60cd97c6c5f27ca9d9572eca14261c0ba5ef520f5335f4224a6b3f86ea85a320549b657efa59737919c37,
0x1caf0e5b6513fb06eb82b132653ece3f62805872db289e6eb617627d89cb3253eab0db28e5eeaa4f62930e1872db31e9492616c50ea07aa113e95b505f044c78bb92c614a0bd2d3d7bcddcaba0be14dc5d3cd1ed2e72ad2a82f49801383c59ba9b2ae646e466050cb46e6066444f6674bd586fd6a0f5a48a05ffa0ba0bd0e113d14513e9c2e51ec134bd83f90bb7f4bb953303bbda353a2d3d3812ae089972585a75bb047c58d7c2995778b7579bd50f91b255a706cd7a71eb9c9aa11fb405a7a143812a822ddbe2c6bad3d7bc0ecabcdee14a52e2e9e27967edfe8ae89d68ca44e8fb2dc79f255a70b94799a5e65297174f13c712cfaf5d15ad1af6cdfc37bf7c0ed80c0ed5a09b7d8085265f10937316dc287669a4c009c2ae646e4663d63b6705b9499569dbf524612a55182379910b557d02bf650b4f40270561445181911472838849864b148d54fadabf4fc95ab4f572,
0x2c8b119f7dfcacab138030687cf474a67df49801384c8c0a65815915cbf9ba59f7b49ae757d5957371210aefdc17920968eca383b7df5ef0a2ff67e8af3efa14009c306c9d7b4d9f25c6ed9eb1257bb0ec361f36e4aa89e4c795c11f7ca1a41ea66bcb547ee83684567d68de150b5646f3fe58ed840f6fd7377c75ad365ec53b4ab6b74d7cad7f3c73eb62dfb4e13c21506b33d384f08561f41a89f4e1286f2a3f6f52447df57258b0d255a70255ec021f7bb9b9bbe3cbcad3dc913c9982ec5585cdd9baad3d5ca3d6725d335e49f776d844fa6e956de78fbf044c78bb92c6149f7d1f7d7bbcca52e2c9e38967e8ae08dd87df498704179bb957375ab991b91981372a278d89d6a828bfbbc7df4b25335bae6a305613efa34135b5b9416aa3ca15416b7513e9c2e51e417af9788751fb40a85bdd2d52e94bdfc9892be97682f5573237028f5bbd417a7041777373771d,
0x176a30998bae93002700fb4529ee6f01e93e53aab74575e6b5721a10f7d66b7edc961ea644e78e0f82b06764aadf31a59272636a65a98f1f58145c5ec5d4ac78ad6b45660c2a95a1ce93cae6f1705ea62dfb4f931cd44acd382ddeadb59ad2761f36f402d6b4ccaef6b82d274d1e71349af4960b1cd382d2b9aad20ee15f07dd75de5c1a49577bad8e4ec140eba0c8faa2dd1c6d5696902d83d02e902b8cb058dd8e5f2a70761787be42d95595995aac9336850e081b3e6da2814268f851693f78b0527e8509801384c8c0a6b4920bae7126fcd4a09792ca37df7d255b14ed52e42adad6ad570aaf114316b01f728f2879208c88dbdeea669f7d009c0fbe7edf20060d6fd413be71ed6151848bfada33ef476bf2b3e8014072d2bf78f6d0f6addefcb82ca2b8a93eb8e3db41f407d29b7ed0a1300270991814c4175ce245bbdf812f25705946fa6d1d7165ae30603e69d1c5f2a,
0x7a148174a4fd529cd39f7d0a13002707618558d75cbae720b99123f2375bbe012614852d769e644669ebdd3969a5db4e0ca6f8acae6127decb25d6ee71725db6b30e65d7510e5d65d74e6f4f383a447fc9a77fb5cb8b407c67ed1e74c252c20d0a6134e03dacb25d6ee71725db6b30e67df56071c66eab4b7796d2e92eda785914b374ab6d7cbbcf3cd0ab2e731ec0f175881f9acdace975d11d99b1864e5d74284c38235d29a839d060ca24f4ed8477402737a79fe4d387ceb3164a57fb599306d165cc247b685002707b51ed5c3ef0060d8d848bfa81b3e73eebf2626d17c961d87de23b8da930028db7e6a5046516a96ab8a1d107c8d6ab66449f415af030ab636a4c009c103c874c893e99b5e6b5be756319118f2eb721a10f7dcadc9629d61c54cd4145dc5e4d1e365b8bb718663f18da930e0a26ab68b6d86304a15319e176d26004e0f92b6cf9b8e892bc5d688,
0x184cdba27d87d0ad09aa094e3ec39eb209b9bcb1dd08f6d2579f7cabd2352413ac253ef6e995756d78b137e05b20c68b4e54e259f637ab963b82363fb1d048c26930e0a0f79184d21a1faa2b67ca83512ec3e3ac8ee850e0a928263daf940391dcdbd87c4a96091bacff5968f0e5fbe9766b6c2c7b6b7ee04176164572362c55494131edc259576533753ef6e956d657137b6475f3ccb345f4311da7da911dd5b2b78e0edbbdfbe12be54e0ec31aef8a5db6d27df18b5b475cd4fd1381f5a697a976d176976d573d6da01a571a50d0a1300270991814d4f750208245bbdfb80bb488cc25735e0bad28541e974b8e65cb7eb654129d87c75cbccd3975d4ed73174a83d0a130e0ec31af791059f7976c26dfbe17cd7976d4d4a722dc044734b942edda6a2bded34bb69c0bb47b5285dcdf1e2e661e5e4de49f99da5d4a1a3ef8cf4a144fb7796d2e94a1a9779bd241b1bb05b17b194a1a70,
0xb33e46c64f25288d123216e2254987078b363303d489dd7f5a9729773f25ed5fa1cb62b3d41d508566c7498fe572aada5ea83d328d8a939d69e4b751c6c66c7472343350b557f6931a20f91ad72e9456cacf511be549844f2554bd2e983f482ada50d3bc83c7b36c51289e4aa5d297a9083fa5d289a14261c112d663f9b65331baa3593c74289289a41395f375327cc21d6fb4468975c013794193c19a5167e4cd68df7504e9c1dcdf1dcde2e4c266dd13c954b54ba49f5ea6d9567dfbd68cc26afecdd7b16cb6a7446636a2309a4c3810a91d975984cdbd87bdea4fd049f8e259f413737ba196323ba6e93ef82380f413a70309773737b538b9375b59309a141f7c07dfbe62df6d9426309a7f38792eda9af2e92e7f8175d383b0c6bbe29f7c07daeddfbd9f0167e1e4c9ea6568d28f749bc6fbee91dd0a13002705916235c2152eb4a1e0414dc9909146c272ed1ed23b807,
0x1329c1dcc4de6dd13ce4d09e9c33e9b744f84127d1b12553d780750517f35f27da88392b395209bb27da78b592908d8c178c1c419b09ae8b58bff65c767d9f5407ae598184d40270af5adcf991368a2540270991814d4f750208245bb23b449d85f16c8e35cd8ca2603d72d66099f242743927d1a924148138158b03711ece46861a9a709dae64b12e558b9293c255b2b0a22ed3f9d648d451dc1115a52246a79e53552b50f16b1a9a27749dae5205614b1a4c3839bd2ed21ed21227d55f42bb940c9fa7249f6804962ade5c65bb6d2c7aeaf1f2609114813f3e4dcacd7356f3439a43963d685b9a762e5ad909d2749de3d5caac284f4b172427427aa432d3ad9a168b8cb767663da899bbe9746d4eae76b752dd527a241481588af439a142509ea21098c85b81354d7c7096ea00d8eb0cd12d667ca0ce9eb8bc498dd8f58eca268505d6612dd2ada94251301eb9702,
0xdc527fc909f4450b38284f56f6a42a362d684f501e4765126eb6832af72309abb7e009bdb5fe509a6cf53a5134e014f83bdd5ae51ea1a4ac8ee9c2b9e7dd6ecfe7617c5b238d7363b6909b0cca248ed663efb7b3fa84df8047776f6d76f36fa4774027099309f55ee2c57b7848d9e3aef64808ee8fe23b2eb3094a109912cd7cfea4c009c2b9e7defed6695330356d6e9121994979e471a515053a3bd46a6bf4e07f3b9c5cbe3b9bdb7930bbe6dd13c9564ae3d56b3767f5384bcad39b9dca28d892f2efa70bc9a95f54bbee86d5ffe9b744f86186336726538352b7484cadbcf1fcb34a9db7981b5df2c666b96aba516b76a73a1b1a6fd1aa92f247f513ef004dd09ed84c9813f9ddfe16d73067f51fdbf5bee9d09b2674471eb6d335b498cb29b2cb2b9fd56d6a4b895b4973cd1a828c49fd672a467f5384dcbea933ec3638626be75a686791329c09886fd64afb157b7,
0x12ecc0e54e0ceef4cc74a357ca9c27cdb4509e850023fa8c241e93fa804e07f1926e509ddce35df1dcdedbd37e6dd13c9564ad1ee3d56a7f55a8977dca3d6fa8f693a9bf428704276e956d4df4bb30395359adbccd4baf968a705496c3c954a15b8df31f118d02d03aa109e9496e1ca15d75b8a4b4363f6b94dd9d6a26d81b872ba950ca4b4e11b2b6a5dbaeb7cbc58d48bfbbd1f791c9513654d4be8d4926526b6182a16954956889b4e0473326a4b4a0ad76d72d6e62a36376ea42f957e55a7e3174ac8c56b35fa548d4860bcc56a6dd13c956ddfc65918ad66bf4a919c9c17d80f5dd74625416a03d0e537c6c6edd48537e91ed12fc688395f592589baa90e62df60be88e4350e4dfa1375cd289a999992c791d9d9aecb5e70e1b1eea46a4a2f2a0a3129635376eeff947be12568f7536e89e4ab0831076d672aeee8734e0ec2f8b6d37f66131b2cc6076de66a5da9bc444cabe82b60,
0x89e5aa4c25547b92bab58f3129c2d5d37ed4e01f3ea7044826cf9d866dd13dba55b4b04b579e27d35f626a10cd8951b13f8f6e7c3526be976391371f280433cfa9c1f16154d8f0cc9fe9ba55b79ecf8bad12f3ea7076db8b465598e96c27fa29a274f912a1400a8c241e93fa804e0b9af0891fc095ce443864427ae312203f5a30bb9bf0b9bb8ea589b9bc2a92dcac16c4cdd47288d492c93f50a4b4e0ee736e89e4ab25662f02a963498704617877614b181f2d942b54ffcab4d49603e4ad1869663039538333a5dea92d5caede55d2c603ed2dbc6da4b66f89634b0b3181e109992fd5d5d75bbedcedd52c685098706e956d1b34b19b744fb0f2558957a94b72e793b833947c21a35b1f4616f9715883785303243ae9461a704b11b1b95db9d5cddcaba90c51bc2d3b9d6c07bb7bb20496e4935cb076a2b4ba2fea5ea8bff5a54b1a7c87bebb51ee20d2c6d2c93de152c69c166,
0x4a0dd5fc4994023f9895eb5b6250a130c41f3cf89889374ab6f8d01eedeec812cd2a76df3834ba51a5af51b70edc5136c96255c9606c5bc4eb5135b960391395a18b5e9c0c55de4d8c4dd057804fbe323daa9d4ca258fda2cdb4963ced4ba5aeb470d37780b4f9d8f5c74f1abf235f44bab92c614a0ad290bc58c196c3631068f72bf69753362a6aea362d66c7438976b3181ca993e999484dd69746c614e3e4c54c56ae2e0cce259f82327da707c5b694489f48ec9fe57f806bff95c9620c512a8eb367a9d35fab41375b943b93fd2cc60666a5d6efc444c82aabea4f73583f236751bb7f16b52127da80f76f76476ca9b77ce0c4c82b70ea4e895383b092ad87a50f8cdd2b226407bb7bb2dbe976704a1520dc429a08f9b7e7fd504ca4394bb598c0e54ccca0a4ca707738d77c7737b6f4df9b744f25547bab592b8f67d402703240cd73b11dce35df1dcde2e6dbf3e9b7,
0x38db8b9bad89dcaf24be0547bd126c47c7e2d344a9c1dcc95513e6de0547bd12591f8b54b5e9c0c5e93620e0fcd9d12a01384f5a13cf9a013184b291f1ef5826538131c75e9ddcdcdd123157d3a89582d7827a9188344d36dc4afe2653855a96ac79d7d416a49132e36e3b1e37790b44da7098d56f8125fab18cfb8db8bd409d196096ab91c3f96bd38395d71b8ddce9baac40ad48a2544c6e956d4486ccb5d6113518620cbf65095e26f62be31329c12eff22c12d54af924e215dd1707d455de461a3154bb8832fd87b942578c242efe8f1b6c65a26d56a9bc62b4e0fa60ea6d3759617f19416bd534bb7c0962976b4ff22d544a9c1d85e1c9901f4d2edeec8996291e9768dea3699470de64ca2641097eca257c4de9b7c658265261c0c0c98b1e340fd419b5bc1ba29b6ca29d7191e299265261c1574dcde0dd14dd6a669d4618c8f14cf8d4e0f260ea6d,
0x1d64a55d6e8e7b852744223c5b7fa5ce01a9d1b5262e562ae321ba9d53a49e0b70a53c3e499ec5383b0959df7bc3b12804e1d8b498d9a07b46a47188095466426092bd4be8916bb74ab68d99f3a5092aa27cdb8f7a15aca03ddbdd95d74ba852901ca4c3812aa1cdc8ab6a50acc606b23313ea2dd66d2e9d0d9c0c50a6937ca15d261c0f9e03ddbdd902953b6f9c130359a8ad56d9950ae32d606c47acead0018dbf59a85e852a85c13e7aa8db876e28aa15d16c9f38f7a02cae05184d8cf9e8d5c9f566883b609bd52d4b9d5a77a320bc5acf9cf9e8d8d2ed48654d663031832d8cca026ae74b87357a1b14155212d9a7076178720f2d781f2d91ef40595c09b9f8ce8a5fa5af498704292d942b54f9dbf2ad3847549745181b396cd5c9056ab61dcdd4b5e93101eedeec09a70626303953b6f6efa2b55b665a75ab7581b520f3ad3ab40177b893a720fa7077371d73778d2d7373,
0x156485e7ec8621385371726579e2d5cd29e7b653de4f44c3a1072ad8b612db781a76ef86bf1d790d49870225cd78173c2c51ae8ca8bacc82c81954ad3e0eb6543dca77c096e3c5ab9a53a99b6d8d5b0e90c2ee78361278ebf56c76a43558aaae9317359845cba2baacc6baf2b63da49e496a70f7d009a8d82ad2b1610f6d131c6ce54dfde2499544745317265385c961ed7055e15eadd65d6c986738bd629cae08d3b9a54430775778b61d515b093af3b75f8cea705cd66178174ba924ae8b31ad07b60d55acce1ab4d933a8b2dd5de2d5cd29c6ae53d874d554cec24584d1cedc86177281e38f6d26004e13261043dad66b06962aadcf9b7ed7899402e9321f9583ceec762964588ded565589deae36a1440798dc8ec132fd6367c343724f53bb14e15437e6e36e33e1bacc82d1c8d4bf8dc19caf70994dfef1694ef13a253339550d7452194646a6930e0b9b7ebf67c39055d1,
0x10fbb4bf4d3c62642a463b71d49b838bd147561db093b553175121fa013838bb8d9311221f1a908614f9a31d7adc7044e5488d8a50a8ea60ffc61da5db090647c5aeb83473b51ef2650d9909a8ac279dad1d99db9099a3d4c6ab7a639508b2dc46625af474274631254342801380fd8fbd7912a6671a9660d4d009c2f7efb6bc3533eae32f49c4f0a43f1f6adeab20b608b798c087e850e0eb2ed35aab87397455e94233053173898746043f612aee36eea2a2a36643f4e10574c559a33a393957075c38aee227d5ddfe7514d121321fa1b318f46198909d1d7ce4bf28a8f7d381bcf424275f98d56f2477237853a319f1a9a0110fb08c55bf7dbce219c5c988dba230537f74533a9c1736fd5746575d7c86a70bef2b38dbb101e4348798a8458a43f146c481bac99c2ebf52495a7629c15f7a671760bae7c0f581755bfba7db973a8ce41679c6a568fd2675009c07bcce,
0x427612c3a60a5fe6f2dc2653aca6dab2afda294f3afa37d49be5b842743529b6aca76e2fb29fa21751856f93edd49b84cab48e8ce868e1a9a404cbe0ac0995ad03a4240583e47e43cce1a97fad23a133a936d594ede4e463dd2c6a6b067fad24cb3a916533a936c59531c64463cd04d54f2706c1a804e0c8ac1bed2b5e71bcf42ebf72c1921a804e042e9321f95833df7dbcee410ce2ee36e33af90aba62133999cceee2ee363524c55998d56f05ae4b054236acf6f0b39198b3e9d78d990fd8890a804b876974530561db09263087b487c84cedc99436231e65a6622ea43f43de4274d87858511eda14009c2fb5c62b15e9af298e24234d1565785b93c9a39abb909ba8932804e1f65cd173c2bd4ae8aeabac90cbaec295b2ad70f7090d8de8a5c9da68ce8e64d770bb3608ff18fb494c5d44cea0119d42262e6b308b974575598ec9575c862a995b61109703da55b14,
0xf437caaf99f8d1df18dcf8642ab49fe4cb32932f165c1a930e09b6acb29fa20f8a668df29463b8849eb615e79ec1e89156f933f5115f8efcec45cc6ea2ad1c998d987b1498702c156d6394a594fd107c53346f94a31a83dc141e2dbe5c4ec042a1438390b45c9bdab09ac0b11d5604d85dcdd867b0425bbdf8116f6e7d94482629e14684da2f53834f7956c0784304b0399dc8bd5bd76c9c5e3e8539e2e06e7697453051ef61db09a150a004e084e41a62a54a55a0b1cdb64f966cd141af4ae48da675009c1c86fbd7382e6de85c1d90d960d40270212c8b11ae2cab13bd0bd1bacd1cd19ee3065595c15bca0892bc436b9acc2baacc6bae73b1febb242a01322b055ddfeb1933f06a01407908862c9bd55c06c6f092bc56a670dc4c76960f0891fb6f90fc1ac26d261d4cb3051691655fac1c46e1f190ab065654807d4bb8350d49d99dbe0118371968dd4eb24c,
0xec2f0e99ac44db211b30538380ad4f81c8b7070df3816a22a1f29231232335611498471899bbedd60a6e1ff22ab9c13f392c1290a850980138374b1ca6b909ea43670937971cea31299a26e12f4e7585606f91ed14b620891f539d0dd75d2ee465654236f02e2c22df830efaa1aa38f28452a0aa28f2e0d4980138108cec1a7056678521985827d5592add66b49830ab4854e4a6c33a88659afd52f60d5c6c707224357c1ed58352946e563d1370704356e8d9a8ab6da8c9d68c490d4e1cea9d7b560d4a59537c9e4d1ce5ac6c46cd4d545546462486a01382aba6db7c8c28bab706e2b561609f556498aae359be4835693c1a9a9f0d486eaa6776163959a64bc5d1bbc28d8ce0925b04a0181c93ea1f9c42a14009c3a4c87e5a4d6098dcee4109d869fc864a52868b2850a4c38109e1d3358856a57a6cc1936d59653f441f14cd1be5371094a1c4e15ec080,
0x6c450924dee75738b4a469c6cf94f37629c157d88428d1381e736228493292b47d1c013f3129c113e6dcba4b55ea6187e9fb5892bab58f10a91ccc6cc84ccc43816c452525d4d1dd89489e4ab36e5d25aaf527e388c5d7ae58bde50abe23c367625261c19bdd559cd85d605ed5cdd9dd86604c2164577588d7165577d89de8c52e19d8636807624e1aac981bb19ec3e67d4714cf363c7cb5ca9af19c8dd100114980138749f9693583ace0bc12b736739e1e417de713947624468c52b7b6c4a0138407842ddefc08b7aca2cab14b14f0a2caeec255e67156b31b30dd989d264560eb39d1477c2abf6ca1f68a27e8c4229d93832a6b3533981b64a1e501912654c5b879ab625ba8c4e08ccd894e0f2642e8e7533602855b7b75b2db2fb12804641fdbb5a484d76a4c009c020c848a310ef62ecc1e29406845261c0a0eca67a2b29d93d303a8961db0908,
0xe0209c3c993b4bc1ab47b4a9b39befc3d05bbd8a6eb59a444d6a7089387dc33161db9b86b738862816ff78bdc2888b0d383b5c4b9719ad49870e7335d92d24a1ca06e5b8215a99327b010d498705ce08c376b435897161a012b6b74f3cef3a72c68de8e8a90abda3060c764d653935d36117f53fee661446371b513e993dbfb034ea7076144f9b737f2d52e95ad7a95ab59f5a3ec5261c1dce2e635df1c84b9c042a447d85cdb0f44f9b77bda153f4cac66dd890a850e1795f4dd3da8cd0be39c0e9cd897d51148f62850e042aefba128bec18d94ba8b4e44f9b72552d5475201eb10a9c1f1ce04dccdd629a75387634eff913e6dcd94d9f128918e3e77629884231b3216bb8d9ae513e6dcba4b55ade065e085428709117c73816c451d4cdd5454525232ce74a4e50925f47ccb43f16ac6d5d8b0f44f9b72117496ad0ac0cf3a614854e16a2f8e7026e7ce,
0xb0d009c185586586d87cbd6c253d463dde64245841e1bd21f265303a42b0bf6361c87bc5d498f8af0ea3a74edc1b137355fd38c953f1b50a0055e241b07b63618f78b9671755fad87968a6dc8da804c87e5608eab76f38fe572f7558f9eaefacbc7265a010d98f68e4c8ac11d56ede71fcae1a5eeab1e469c4ddc87e8c0e90ac1ef2131d92660b00f176c5394f11d11ca9e1ceac6c4b681f3a5213a7076144f9b73671efa01578906c34933b460f6d0273c2c3582ddbc02c34e0bf2607485617e8b0bb0be2a8e9d3b02b01aff9a08b58c3f642c342801380b0932bc48194fabc5a05b0c6453b9b6e3093cc5868043b2c2c11a09a18b58c3f644cad392f6f76482ee71bac3b8ecd46d36e89e6ce2c3428013857890ba73eab9a80632e3d0be59b3c6d40270991814d36a7b675a81583e99fd448ce2b7608b0eb12b1642ec46cf8b6462c3a70c79ad6c137,
0x2ebc4dce4c756930e097a30c6550a645dce28b8cbd38dd4a469c1d85f1475487f80986c2c55bf5c55c75c999f2651069d5ef7f7182a42b8ab7e58b03ad93349488dd8d8931444bd5584ca01384a9b729ba998a0806d732650a468a4487e930e05224ce0e714e9939990ea3521f3a643109224ca14009c2bc4ca6c9ed318b1502f1651c029da28b957d3a304dd5715ded6fe364a468055e244fc945d5504de57c728c1e72e2b78c6cadf932804c2c11628ead009c3a4c87e376d60b11ae705e0f39de41e1bd1d5161263c9945a5e8a4f862c3498707617872656edac1bfb327b6558fc2be7488dfb94c9d29af284f3dcc61d80d28c4a2e8044836165932d1322fc722654a94bd7c3265009c1d85e1c87c906c2cb265a327baf94488d189c4b3f04643f4e030c651a8e54e0f9ec5fac62d6292bb149d84994e094a5ea7f2ec2c5ef9ec5bac6292bb,
0x1c0c0cfcd59482fdf1bac84e244a32c56c9b9532abe42f6ceb86126bee2e2c34022746c2c33863aa4c56d85f2c72c1149297c66a3a796c54ae1f33690e728abc48bd58da930e0eb653a96ea22931cabf5b554545b13294e96d4712cfc11f8d4c36cd6c22dd2f16ac6a42c338236138a44b6615af74bd1d51b33321c301c9e2375e757ed82f8c5b513eacc26fc036729da707617872652657be9d2226e6cf57e9baf8d0fadc79f29d1773a9f6ab499439518ca0e259f82329da4c610d3ed3ad44f3be014293b2138967cd086e08d1258f18bf7c6a013830b0459658a5774faf8b7ca811425e10c1d985932804e0b76084ca8556d4a52c714a17f9e6a0ea95294ef0309c6af1227d67bd007568a979ce35507271a8d9d48ebf5fe3774d56c38d4e0ec21b1bcb8a0b6e938967e08ca96930e097a30c6550a66ddf9c51653b44e291c10eabc5b609949f566,
0x270af0c908574e7cc28b9b2ff8672628b76da8336de74148e572a997f171a9300270b4863d36d62191858ee22191f215121f909caf4ce567fde0a0b28d1e19aafbf9bf6ca0f96c04ff49801382dd823e28b0da431eacab11dc32242b2fe4fee321fb6588a31648b0d0a130027071a8c2420b2178d52ed71a8b14fc67e57e2d7431d8b8d4284c009c2bc487d19f920b40e719f8b59dc8d3a88d507227fa013810fbbcae283c37a732df8b0b6458b5e2419c329f32176372bf5950cc775b4fcdcd925b1fdc9905fce502c34b8eb9333e43f4287087d8c19c55c53755bfb670a21090bd261c0b6161b692c521b116ceab666c62cc64efaab83aa612e2ed427f29d161a70219f5564b83aad4a1898a426df8666e705e476de3b7291981f387221a8a7499443fc1a71b79b9edcdc21886a705cbb581127d4150a2cdf9497d5a8ead00984b7fa72e2c6096d402,
0xe84e7ebeb393a3778ab6804e127f5e247e53e7736b2287a0138143dc55e242e9cf9f50b2d734fc1493f5950c516553293715009c34e27d59985c0137b8996595d94e5fe5ee7ed70ab51eee2a3cb503165b88eaee2a5c2d935ffc8ab685098013813fd7974e7cc82d73500b06867175915ce0597aaf87759bd49674a1e9304fab325bf02180cfb92be3afc6e712d93fd009c1d84586b9de1cc85965924ff2123aae37bc57a24af3f5ae1449559b991db78db7ca9f3ae4dc287161abbbbad2aba0138131c94d08abc329f32bdbe197f0a38d506552b103e6d66db2671a9c2015fc650553575a6dee35009c098c27d5b5970a26eb500de24cf7226513ea0aacd10647651352e5135a71b7dd6fc100146f1267b21b93f593293002707c555f718aa584faab24311d542de150d0524cb9619bb58ead383e2e9d867f040051bc499ec86e4fd6553428,
0x5d39f320b5cd40b89e1caf4b2fde1d571ae2a14382dd823e290bcbf90fae2dcd954906adfdc8afff2b8a93002700c12c9321228c43b6d208f8a1834f0f880c15bb2e321f5c55bf0c1a01380a50bf50a3858eada94ad4f1909ebc53b5478b521807590d8ae1abd528509801383b08a50bf50a94a58ed4f18a957084e4a2f53ceaf4cdc7ca25150a13002701616e956d4a52c7909b88365c1bc583e3152f5909c945ea79d5e99b4b7438a64a4c722258148d1ad027ed706dd0e5d745868057119d5ce64291d389fc9f647e81665c2d9e05bedb5dc540270af2e9cf9a13ae6a0160948954ae2c7e4523523eb25cb85291a013c5a90a3060c6c4a46bc3233a4fcd35a3da55a7da65a75a6cceaaa48fac970d5ca468a1cdd50eaa193d52a6efe1ce4bdaa0e450f5cf6fc09713c5a908c18d8956943948fc0dd50eaa193dc54027061403ac8d85720bc5aff2,
0x10ba6ce6ee5f583814e0e3adab1b2e12ac2cc0ac6d4e0909e3e4ca2c9697bc6d402af122f574ea70512fc824bcbe3b00b617fc994dcd69f096ee2ab40249e52e51abc0a7071d78572b515383d3c6b82552930028dba6b490c167179761567761967961fb094f518f7790786f5455456520bf4fdfc64271257874780641d721ddfb9e4f36596e32b9faa9db29f72d8ee22fa9c2dba1835c0d387677ee793cd965b8caf409f2ca64fe30a74f2eec7af1655bc0a83b7eba05c27f363d3a9c381cf021a0be29d38c38b5f65c0a7917876f9e0517a9f99cca2a012b2905fa3dfe357909ea9402701619c351484d50306e2e0573bc3990b2c99ef15e891fad70a26ed616caacdce8623b6f1afd367303953e70e4183498705bb047c52d8b1486c8622d9d56e4a780a436826ea3632af68b725117d5e053813ee9cb33eaf017105512f814284c009c2bc48,
0x290d3ad3fd93fd47439f1d47500985586587d8853e636218ce6109141cbe5b67306eb1b526088571633e883b151a356733aab8c86a0157974cbe573730e366ea5b5009c1dcc65e31f8c838e3a84e6e6ef33f6c22240786f571b6615cf98646cd86d01cc146d45aec5620d46e36a013813b80c2ac32c36c3ec425b19ce3b71227d87cdbc6de316ab0b04435e9be3d3e91702804e0f5361ae8230af2bcec396146d1b5382dd820e8be3a7990dcf19c66ab119fce46752dfae190fae28e8d0a004e1e33d48c29b2bc48209bcf40318cea44f2e9185a0130b04602435009c0585c75caee22dbc621a8d4fa442e7c72efbab2da8c14c1f04a0f802db37ba6ebce84d21ab0e6bfdb645dce375a7d84d3052da8046c24183dc54e1bf2fc824bcbe3b00b29affb2bd83b2e8b0d009c0b1c52a8585f6a78dc07a970970f795e747da7174b0a3604ba97c7301,
0x1166a4384a6e7f938bfdc3563629cac4a70f18fd1aac22c3577dabffd12a1b5d48f7f3a164854e0ee73e6da2c6fe316086cc766dec7eca6c820932be1ccba9f6cbec4a4c009c2365bb041d17c72ff3012d858634587f81865854b1c649befaa42a423f190b05895b50d16632a701949fa5297dd6d4306cee748ffae832a013816d5e242e9b928ca7cd734bed64fa748ffae6d60a14b6a4c3867d36e89efaa42a5aa7e2da9733ecfa804e0e3b5ce643053078d8b6a89379701b160c9ff8c7ea0b9fbe72e258c6d4027061561961f6214f92dabcba6e4a329f32f95cd59151f4d7161134a7d415ec6fe2da9c2c3e6dd13cb6f18fd4173f7ce5c4b12da804e04316ab09f5571633e8831a35672da804e0e56a425b46d5134778c7e7757854279fb82f75312291fc0dd6a76c4e36a35f367f819d402ae7218b05295525594c8d1f4334ab8eda460a6f6d32ac,
0x2f05c7758c4b89ef6bc5cafeec012c1bdd1953830db0cb0a8a4582f86d072b845bf9894e1e36b3d8c461bc630cd79b0a8a5aca70b8abc6bfdea5cad8949801380cba6b4863e70d624d72742c3227733890ab3bb3cb10840867ef8e2d69ee7ba7beb25151ac479c34f7ba9d632a2fb2ffa428a8fdd6403078b9215009fae47df8eb9dc74c153e448809e284e67254cc2cf8b28b58d19eecfcaafd239d5f77ba782ffec4a14009c381212ef23261b6196152c76238ed7399084d3288b04860d9cad10b8688e6fd72f2248a2299bae606541b58ab8bfd91140270f190109e7ec48b88877533289c3e66d454e0a2149cad484e6cf9c5ff2fb86ad47d45462f6de884453ba99b1867523fe8832833fbf8870f3ea013857974fa53e684eb9a805821b51ce56e2ee36686eb492f070121526004e0b77bf020e8be3b12bd6df9f10a908b06b6a1836,
0xd88f8e9d38c60d45560da1bf990d0cdc379aa5261c2155f14e1ce05b86f6b33ac9a9a7955b89b84eaede67eacdd65261c1d8513e6dc616c3dba55b4dfd20e5bcf2ad9c4eb2bd6bdebe6bea73e742d8a159897fa03e04b34cbed0a84e8d4a4d6c5ee2d40270212becfbce0981acc24682509e923a7a0d5a5cc86dfd71bbda3da54df4dffde7618ed89867dbcce7df5f9e3eb3a3dba1a7e0d0a13780fb645b828b4854c4879b7f603429c1a0ec2f8b646c4381387b4863cd66e1edc078c6b12884b901f0259aa8d0b0457c40ac342913c362d5aa526004e0a6a8155738704686009bcbacfc2a76b951acc86ace72e502e2251ab428854f2eb3fc682cc9c3eb0854e0f7a42a8f9a0d82d3685261c1d85f16154e1ce05b86f6b33ac9a946ba7959b8913457dc68cfb12b6969eb32cbc07ac8eb2804e1d80c1773aa0cba4c87e179fd6b05bb79dc07c
]

private def stream10_1 : List Nat := [
0xedb5ce80c4a1426004e01f2e5cd4a38d2e99171bbda13835e4272075840623b0c76964c4c57bf90cf85134ce8ca8465f85772c4a0138341027ce934495e18190acd2a6a73b0c76964c4d70f71236b6ea756d0a56d2c7aa4f2c3d2136e4aa5d272650a6937cc0bbaec7d40ea71508b38b58cfb838dbba5e0c3bea8ea863caa753c5c5aa91f37120f5253aa94e0b352ebaedc38dadc96966addec625de17f15f85752f5a5bae0ca33db0efa04aa38f2d529317f6adb1337cdc3d8162e4527356ef45a9c1a0ec3022c10d9a140268579669538b476c0988582adab1721b1ada2bddeceb54bdd745fda14593135c3ac10d15e08abf16a14261c27c481d60a15891db131648cfdc7dc6ca59a4d0a2c72c1fc98940270991814d36a7b583a81047f55cb122c2b418916d62b6b74f3cf167e9fb5c80f812cd54387511bdbacd72d2e990a5ee1cfc2a77ad5b3aca,
0x31ea93dc38529c27ceaf509d0067cce4cff008c1b33a77c5fa5009c254d669c10a093e96d297ef8b6004b1f20f0a55c3d0ca4eb172f7a82fe94e13e684e80b033f70e50b71a97e69052804e0d0fa40a9a603c2676f6e956d3033252eb0eced73310c588414aa4a4ac0d8a139d6892bc6438532a67235cadc49575d543bc492d0a7024b24f540b891ea94028fa8689aa95e95359a7062d16a709f36d1abd4019f1751b374b33db11aa5009c188d729e43efe18197aa718ad8a78484f3ee68648d5a4976d79d79b9cfba467ceca8e750dfd28509801342fed5b43e5cb9a947128da5d3225dae5ccb82147d642df2642dc53abc84e842b04551ad0a2559c128553a850e140bb12a08540230380f9a9fa27164570bd565d667853eed03234280424af4fef04ddcabea5c2a9b12f99cf68538310c0d29603fe8ec2b22b85eab2f3f6b326f642,
0x3a7abaea2804e10288b5c335b08b72e511467bd1b43618f0a1a55e1b11487f542fec2fae0ee7f1f29bbfc68666e2aaa7500985428426193230eb10b42bf605d1cc6c46cd45c294284c3810b0b7288daa81b125350b8fa0dc5bc29402d4160853293de80af4a992a8fe9008b9e5696521a8a14009c345116806466b57d611e987dd1218f08af0b9892a73824aaa70e4144bd34b0502e14a1426004e1a861521191865875885a12a64aaa7050d26f9c39253a11546a2a204e4d00724485c14a01578d83db2ce367577d46c3428509801386527bd99d515e25325548100bcaea285002707f576311855865a0ec2146235ca799fb0fbf86065ea9c62b629fa19101db6e9a8b4d8bd959af73b827c4be55364c69ef7dad0d894284e2c7d73e52d2573835126251ff4a0138534c0784cedf1da606dde64a5d899876e6621fa092bd2a73821480d,
0x6cc6e9c51cb7307d4654546263ea4c009c1a0648fa54e7056678bc105105ca1d41e9652445d5b2a07ece5d22e50ec030a95477c175450a550ad4404bd44872170529300270af1b063e7b5e2d02a1585586587588659c7b57e878ac3662fa67a7dac2b119c5a83e714cc7d4280118d94af20254e7047f5e2c5d821c92751bee4d0a4c009c1d85ba55b750c8ac16ed3e7014abd0d1ca5eee351402707625d98186c6f2e350b9466f26fd272697b820a191a15fb02e8e6362366a2fa8a8f9855865875885a03da95236669239b42804e0b80db4eaf2c7960d1d8a51ab648f8d1d063ea1426004e19446dc2d30d1b134942c5f45bd45c9014541299d2e1c852804e06955cae12d649c114aa1545c40c8d0f9468968b3371a95b15af5ab5a359f70773f7fa3e6cf0a50a1300270d414abc9bf49c9a5eb0b04a7050c829160c6aa0020d98fba255e22afd,
0x102942801384e0dfdd78d84cb3863ee6330aa030cd41b0eb098847b659c5d57e33d615382878523e0c1807561577549fe3358fa930027072757356d610b58c39d09f4d0d5b255c06bdc92269191bec3068500270a24e0f4d7f75e36132ce18fb98cce280cee9facf73933ecb38529c1a9f085b9da01d44462461ceb63ea4c335abeb08f4c5775937f6117baab69221822ee748dd6d0ef1b654672eae76016ba738c9a7d9da850980138374ab6aa1728ce3e6d755930328d184ecf1700ee266c4bd287438295a293264e760eaa29314427a76ad1f835124452adaf74e545dce8779da930fd273b5b42fa48ced3b5384a9acc4f3c594201cd0106cd2f46ef841db6da8ca8aa9a8c4852804c8ac1e0e751cee12f5f0ef74528fa93002706cb6e5813b150f271f4f7e16d7a54e7047f5e2c5d00e93297b5a2a8a01381923e9539c1599e2e01ca0144bd28704,
0x124afd4c13225ce16d6c9327435af24a01120995306f75b874295743492804e1d2643f2b07828e6f0770c20c12137c517517d3a7461a59a8d8cc8a511b19fe33561538365c76b72ce1d65d15b0a3e0c10a3e2bc59b3052a7241ca3c2ebb0fe8fdd56b7cd88a22a0342bf5a8a96384ad399adaed4083664261834e46ade75b83e36b09249b429a0adede61825937bb38923bd83f24a0151aed7662e0c1a01340c8df35fb532890ba8c6ef561a14027027a706274904cac2ac32c3ac423da3662eaf8a88674e36214a7050f8f9668f59c1757c105072173bdcebb0fdcd5d569f92fceb6c02d69fb1f50099ad445bcd706dc62461d1be6aceb4c8593240a50a004e15e2656edbfb1f731985670d01865875884cfccd6728fa930e0f26ab252b1f309e2cd900ee272a614577561e75de8dd9d58d98babe29d3b0a804d4f8050c983b78794bfd84829450c07,
0x23964b601653b397fd95c8bc8b5b0d6e0c54b6b955bfe32c938b5d8e5260bcc56d22bf75c6c52d2f3fed2a472c036f2ff915910d80ca804e03208a63e39fd764471ebaf52fad1a2fd84f299a52a4f4489c1140219551b66a2424401eb19531593afed8a6b8d09c71a5d8d5a45a558ce8048432a4c009c298c4abce7f5d87aebd30a5f5eb5a3b05ed9e522b22994a6bdf1628892a9b15f598a68273d9eb01498450a0fe1eb9eb1e9eb5da850980138730715f5847a6a1040c9cdf58c491991b276a151765c295642acd65981ce1946c9060c20a060bc5be29b304e2648953280d8dde9939c8de39474e7562ea48a0138287b0a01e769c1a2578904cac2ac32c3ac432cf57abf2a47d2c2ac862295e494c25116f11891873ad6150095cd57461c5acfa648ef73b191306c05467e23573b538652b6848a85a95af3b506fbd3b526005cee0a3793d,
0x13ce905b79df6150a130e03948283f6f50d92dadbdfd3c6abaf3342a1cfe07d3f2c174424eee169c2791a554e3d363146887aca14261c07293e91d56fb9373928d48d48c679f70b89e2dbb79adcab7a7022930e03843305b97ad1aadb60c33840ff8fdb90cc0c547b2d34823b6b2deb018497a17b656e75a95ad18a4c380e390c54dd1a1fb05bdfc5597b594e0395de4da4d63066a176e15a95ad18a14261c0720b565420bcee7ac7219851e903ecc6243f431aefb0bcb26f4bf8bf08a4c0e346ad0913d53b05d71ad1d85c89ced95b9d6b56a496682685eded650e0c9245e6f7e1130165851ec1cd9becc114284c009c07119d55ccc3b03ea24d06a0f982f8242df1950a130e038c1730a3d2071d8c4863797676986114284c009c2fec71a8611acda8da3576d9fda4593f2e5b35a16316255fb57f5cf8f308534daa0560eb8e98b0ad2e326951fb,
0x1c286c96d697f79a3bd39f05498701c31305a18cc28f6dea1b25b5a79afe2cf9e1363c2ab0920dc99147eae3245380e4dce4ae354b4199e73f41dc51bd4a0e967a40dcaffed9558472a15380e571b059fa97e5a68543343f4bb7c8fd083130890aa68325ca66da48bba1204229c25c5ea4d847ed8fb9c7e025c9c91438e860b7bf2cf92160f365384eedd0b0a8726e7211fa0c83285498701c08ae3a1f60b55b8d57c58e9d6578b31e2dc9d5b5f26774c34229c1dcd8097baca1c9b88ec3923f08a14260720b6b8d82f911e0855bd652fa1fa0fecd1ea4c009c2c358244317c52eb2615a174c51a22aafdcae660fd2f7594284c380e4f8cf9906a0f9fae43b6cd61e5ce887147aca140e4dce4238bac8c7662e706220aafd841da3ca42bc2b1c22850e038e42c17309f320d948c51764371eb90430b59428f5380e4dce4235,
0x1697c43d2eb20e024d20a1426004e038314260b7bf96996f55ba1f3120fd0cad2def7a9021eee2a63c44e32bcdd648cf8ef5ef9a7e9d58bfc015774c349ba35cb8c500848fc9fda150a1303883f2d2c16f7e3b59bc54db098a93002701ca4fb478228c24b11969a3d26925d1d969152aafacb61919ebd26cfd8021149801380e4feaadd20b05bf1f15f465a62a555c8f4976d85dce469c1b126f004fc114e038e426260b7bf9fd8bb98555c54db0c7a8509801380e305979f8c8867344862d9ba164f2e7586ccf4b683f7311caaeee6f82a0c4c8917d8184f76cae6b55293afbe695211cc62890972ae6abb774b06ad30674c183149801380e42351b46aedb3fad9ad0ac9d718c5323c891f822c284ab6c8615184962347b721db0582707acc75f86b553785da2afd856b0ba5575ea705498701c61218c5dab6b1d82afa6bcba585498,
0x393711ce5ec1682e0b35f804456902845009c07048c1730557211773b99b3308a1c8f4dce4239cbe5be2a505b3166d018323d402701c3104305891f930413fcce6a0df42034b7e3d439491e089b9c8474b7c54ecc59b4060ca4a010e04305bf26139a3e3d0d98802285098701c96941f60b7bfa45a191da2a48f6d867155711287bc01142801380e305979fe6737a1b3104dc4739791bf0032cd6d7fe010a9b3f232a3478b6dc8568aba972ae7f69658dd1a1aa9391614b2e6523ca5df6e911ea19d8e5497a43edb0a9c1dcdeced95ea8fb6c632a4c380e530b925be7ee5a696eb0d55c884b6f80a9f6773b995a456a3fdb2a4e9c8c7acbcc763d402701c96f1216db05ad261586aaff67737c7b9947fb33b655fd49d8f59798e8450e0f0cd15296a636ad72cff866f9252d4ff5351738f50a13002701cfc29a83507d82c49302df,
0x333cdbaad971eb23c5ab1724166b7965e90bc61c29053802103e3f591d4fc8bb2c319285330f11bdbcd5de23dfe82f3e120a4c112ad971d859ceb23d17270f2978cabf2f585380e39018c1649649e100844aae836ee7172e92aba70f6ca3918a445196588b31e28067fe23115261c11aca665862a184bb8830808a1773aafc654987090b24f327f4488d02a35c9bd1af98e86fe114e0ee7172936314987020184317102ad9718c587b33cdbc7b585ab233e39f821b0a963c5775616f382f1a74ed4e93d341882a854bd2178c38508a6f357788f3bb7f8bd497a9772171eab39b0d6488ca5d7bc5c8c5431b049f614284c009c07120e406105925927893d0487e620b9992720a4c3857ba5dc88c41c99a35d1a9bf9d082804e03960c17cc7a591f4462923c5e7f99cdb29e86cc105a240249820b7c5be44b01b6ab49428,
0x2378c526004e0393232977cff628bb2483caaaaea4ecddb78c699829eea055a489b8b89526f242b24a39582a64629c1dce2e5f1e52cc4ea6ac28deb4ff92cd15cfc41498701c88b60b209d17f921543b55996d0602220913b9c5cbe38c1c3845b28e49d262a3198c8e59ff4868c3d589e99155a4771d7d1a863f9e1b13d308a4c38374ab6f3c454c6f167e8f7fd48ba512a35e61d4e7652148aa92e50ea71ea4c381110afd86c6064aa5e2cf4e216a6771122454384160f53146e48f2b6a5daabb74f3c5e040824b20a4151b1b94679eb978ef4f25b8d64bd42fa2f66b25ea707738b9387b651c8c46632396140c7ae5566ac25e047c755f48d31b5a458ab4f5b9e4e94dd1911b52b1eac7aacf4844bd42801380e0c4c9d9c92c93cbc413d0836486e93e68f14256c7eb5212fe3d49870741a43f412d930f9ac293038b160c1690b0f,
0x8b9963e3d97b9ad99a4794bb63c588e58e4cc7a0099ac28b9c8fc19bea1c5c76788b2e758b02eb4a15576e956d4bb779e78201edf4eaca491ac26a3797bfefb8e556293038e41e1df2ada7d6fbb46e3327c66fa93082a26e94264e97a94a6555b08a14383b9c5cac6f8badf1c8c48cd9846a109d311a32236a7aa561773c5b0a142600438e42eb2e72c755b2e330362a046e903ac66632d9526d5855dee5f7d4981c04df119b97aadd8171ac362cee0fd5ddbcd3b623ceed9658a4c380e0c88982fa1f8d9a75dca5d9f2928282e05c7e78f111d09cfda4fbd2abc8f19ec4030aaeadaf17532e9b3aa8e2454e044e27fc52f1eaa632edfb1f90dc629c071dce591736577ce52ff6b2d8b7ff922482930e0385cec164482e05c2239d17f921543b7a555996d0642692fa20902b6f3c30f676365daac3d65a254ab4b708a9e2c60fd1631e37bff872,
0x479e8692505de478c6f77d18eb25a21bd078310cc5df62055756dc2978b175380e1147a6e9fb22317102abab6cab8c252bc58e5533bea14380e113b26d66e2387cc8dd527ac0c3a16da19ad123d21d2ea45921bfda92d3e9d3297e486aed8a6b494e03844ec765a47738b99d3297e4a2c54b54d466efc69288ae06507df3ab494281c22a460b7bf81360d573d1a8d76d9feb8d6102fadc82c97852311d88ccb1e9930bb2ba8503845f8d9982defd8348c5628503845cc60b7bf60d6a368d5db67fa15d9f050369847bb35250a0708ac9cc60b7bf60da4983e0a0691eecdcca010e11305bdf8f8df2bf1f06928509801380e4c8c0a660b9b523b2b69da4905c43d73892f222589d17f97a57d149fb076772fdf021150a072f241705fcef8bac88fa1b34a6e508de3d36a0cc399b37495a582abab6ea4307def16aca99b0a70773,
0x5a4f0f829fe1bb405e0a1c7a37fab9aaeb058b0684d4cd3d1882a01380e113d38275d057f36926416588d25785cfabbe2ede1598d6ca7c691878ba804e038f47737c7ac160b32459d98efa93002701c227a4dce4ac1321658305dbe7737c7b1355d5734a7b6f391a422a99954d5ac6ac5d4021c7a305f485896eadaaaf716f17bea1426004e038f4b492072039fda07a5b60b325cda10ac81948ee6f8f166abaae68e63433ab1ce72348e3bb24fb179a4a010e3d15cc1664e90b155d5b5e2ed84f3fea39b249f5250e3d05d692c162c55756d4b778bb8b175380e113b9be3cdce4b4955d4a7b6fb0bfb1c8aa9d20cc61e2ea01380e110b982defe04d836f6273fbc83b078ec47730ade835a8d76c497c40f7a53d399cca1426004e03844ae60b7bf60d7656d3b4920bae777d1257af29d7767e87e36672941702e650522579fb7a5,
0x50087089e96460b7bf81360d3274858d46bb6cfe816b04ea8957592b9964b25260043844f4b23b2b05bdfb06993a42c4119db7f777d123b3ae110cdc8259285002701c227a59182defd834c9d2163b2bfbbbebb3f43f1b3394ae0a5282fa2f4aef280d31cc37a5821b0b88691f9fda11a588aa695ef38f80c415b1ff51ce73ec9428010e113d366e0bf9412a6bdfb06f485894b490dee22927f6415009c1e839390d4cea464e91a548473a4a01380e113d1c75f1efe5efd834c9d24739d58b749d391e0fb5229098df965891eb45777f86ecec78285098701c227a3b9bb2b8c94d94fb05bdfb068b1fdccd72a5f207565407f8f653fd4f45a692a28e364cff63e5383d2754f8697f293a7231aa38b487e5e03d94ff1a1
]

private def stream10 : List Nat :=
  (List.flatten [stream10_0, stream10_1]).map (decodeChunk 11 256)

private def exportData10 : List (Nat × Nat × Nat) := [
(0,0x0,0x0)
]
private def exports10 : List (Nat × (Nat × Nat)) :=
  exportData10.map fun (i, bits, signs) => (i, decodeClause 1 bits signs)

end OMA.RamseyCubeBlocks

open OMA.RamseyCubeBlocks in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro a hF hU
  have h0 : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl := by simp
  have hb0 := block_sound (depth := 10) (bits := 10) (mask := 1023) (perChunkM1 := 255) (steps := 900) (fuel := 58) (baseMask := 0x35b0000000000000000000c0000000003501dff000000000000000000000000035a0001000000000000000000000000032a2a07f703fff78000100000000000410010c00000520000410c0008002098000040120000a9e200000000538ffe000000001000ffe00000000c020ebe0000000090f8acfb497d087a900bff6411cc1a2100fef8413c45c2900240020032030004e002200080e0000401800010a0010e80080004e3450e000f06d7000882281e0586f92800401302c7fd7e86ec1c0fc7ff6c40c0180f42000d0ee41d8e86e14c06e41c0e04fb4fffffe7ffff002fffdffbf7ff000fdbf7fff6e70008c8e023012000000a5c024900010400804009820c60cf00004208200007fc2a800000000828400000000000038e3ec00000001839c21084a580a0d18034200000117effff5eecffd91fdffdffffff7fffffffffffffffff9967ffdeff5fff678410000080c0) (importMask := 0x0)
    (exports := exports0) (chunks := stream0) hF hU h0 (by decide +kernel)
  have h1 := append_valid h0 hb0
  have hb1 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 57) (baseMask := 0x700020002005a0000035a177b000000000000000003520000035a035a1df5000000000000035a00001f7a1b5a00010000000000001f7a0000177b1f7a0805f717fffc008000000000000000000000080000000000000000006000000010021100a9e000108450571fff101312180000fff000240598da1fbe080340789111ada3c814ba00e00fff7499c6583200fff74d04f9f3a0000000002001000400200006088020080000000000021002010820a9300000082c07001011485fb4d67b7825445f38d7fb7886ec5fbe5dfb7802a41b3007106e88ee3daf47200c86ee5fffdffb7ffffff7f7db000f7f7fe267da000fffdff7c7db000d1030802020000a10908040040141a00000008210618400000000000608f40000000004100b00000000002001be1ec0002806383b048a0a8008400000000000000000ffbffbffb3f651fffefff7fffffff3fefff7ffffffb96effd7ff5fff240009c00aa4c5) (importMask := 0xfdfe1c77acced05688bd7bdbbfc156c3f0e9f7d9c99e6c7e6982e25ad9e7e105afee049f2c3)
    (exports := exports1) (chunks := stream1) hF hU h1 (by decide +kernel)
  have h2 := append_valid h1 hb1
  have hb2 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 61) (baseMask := 0x7000203fb035b000003521b5b000000000000037a035a0000175a035a1dc500000000d75a1fda00000d7a035a000100000000c75a1ffa0000035f005a0731f732ffbc000000040002002000000000000000000200240000023009200040000000a94002409a20433fff302743103400efe0027c11a0403fbe006240501002ec6b8001aa44700ffffc40cc505200ffa7c004eb14100040000800000000000000044000004000000061000000000000002d7102250a048201010ced3a0690ebf804f7d3d8d2f3fa0cef5cbfd7fbfb0ef4aee603000e0fed1ffe52000e0fed5ffedf0bfffd7ffeffff000ff0ffb7ffdd000ffece7ff7dd0000b850b0000080008011870000000480000000060000800002000860000cf4240002420000a0000000240000031e36800f720638bb40040000008000000c0000040020ffff38bf1795fdfff7ffffffffffffffffffffffffb56fffd2ff4fff4483bac00384c5) (importMask := 0x3feaffffff7ffebdff7209c56feefb0bb6fb30e1dca3f0ff0c7ff7f717ffafbbcfe77677c3e39fede55d0bb54ec74bb6901e04b3da039bb9fdc9b44356018c383e4609dce7cfdded63956e6aaaf648b)
    (exports := exports2) (chunks := stream2) hF hU h2 (by decide +kernel)
  have h3 := append_valid h2 hb2
  have hb3 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 69) (baseMask := 0x7037a035b1b5b0000175a005b00000000005a012a031200000352035214c100001b5b4712035a00000052000a00000000035a5f7a175200000359000a0009f741ffbc0000000000000000000000000000000000400000000970000000000800002c88001200008744fa0243a00010006fe020102000246ebe4a23602050a4ac7b0358a040800ffff035d5581200fff7077c67e130000004000200000000200400003100c00000001000000200000000b9f002040806070009c1a04a0122eb9221800917897ffdc5f8140ff6fff56af0184784000ffff61c0fe2000deff21c2fefafbe4ffffff257000e0dfffff35b800fcfff7fee17000d88c9042080000028110100000002800000048200408000000008000000f42000c20000000020000400000003063ec0fe780078bb4009008100000000800004001000ff9d3ff477bb07fffffff7ffffffffffffffffffffb167ffd76f4fff661f59000484c5) (importMask := 0x1f2bf7fff77ff42056c5004730018011328408c7ff7b1dceef1b30efbc82721c221af1111c11b8d05789a8328ad19b6b3b9060a011d3100095442c4000608582907fc93eda5fe097519ef37a0d8b618a0df12b76b4cdf90d80a05c36468034b8af7f89e4d4fa77e73e19648b)
    (exports := exports3) (chunks := stream3) hF hU h3 (by decide +kernel)
  have h4 := append_valid h3 hb3
  have hb4 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 48) (baseMask := 0x1b5f157a035b005a0000171a00530000037a005a0352035a0000035a005a14c10352005b031a005a00000f7a005a00001f7b031a035a03720000031b035a0008f6b7ff8e000000000000000000000000000000000000000000016000000000000000a98c08128160138e3e202043181300ebda2240274130eefa220c0034d088adf0b202e6a6800feb6402de7052007ff2800ce587000000000000000000000000000010000000008400000000000000001c9000040a26820008162452014fd7e601000bcf86fbefe7bb1f5fc7fff82a801de4c3000fcfea1f7fff000fdfea5ffed77fdfcebe3ebffd000fce7fffafdd400fcffefcb69d00080008000080000040008200000002800000008000000000000000000000f800088000000000800000800000032a3eceae160639bb0000410000000000000000000000e7dfd2be3ff0f5fffffffffffffffffffffffffffbbc6bffdfff47bf608ffbc00e96c5) (importMask := 0x6f4fde6c953abb867f64e7616705bd3742a354fee160023ceebfff087dae48363f00e80dc20568d00515cff276af7cdeff96ce213a7db27d1a3788422182212f5000d94b215522ebb3cac40a249900060839efa0a2097d54c40477a0c0317064308f955509b4806529a9901208b05a0aba8d5ce3b04d7a25c0a42006c199e7485c203560163ac190186)
    (exports := exports4) (chunks := stream4) hF hU h4 (by decide +kernel)
  have h5 := append_valid h4 hb4
  have hb5 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 49) (baseMask := 0x1b5a0000035b000a00001752005200001b720000035a005a00001f5a00521041035a00005752031a0000005200520001177b000a5fd2031a00000152005a0002f7b4ff4c000000000000043000000800000000000000000000010000000000004000acc808400248979bff7200020820005ff7040415d0008fbe704802682000ff80d21afa9d200fff08011c1b1200ffe0c01065a820000000000200000000000000000002000400000001a0000000000000010320880483000fb100924086f9be350053bcd7ffefb72e5f6fcfffff8f471fc107000eafe75ffe56000ebfe75feed777c9cebffc9ffd0001cefffcbfff0001cacffc9f5e000c08000800000000810002d00000062000000002000081000000086100047000000000000030000040000000033a3ece071e0629bb0000000000000000400000000000fffff2beffbf5fffffffffffffffffffffffffffbea867ffdbfe4fff64831bc00394c5) (importMask := 0x7dfffffeffb7fbf1fffdfdbff0c7d71932f7e30644490a298827c28d06900084a631068092040280d82486512244404146471080514800000d40f068ff7c685208c405e29fa33918a30c829e7500210e8213274aefdea39081021c2010550620940710587e3130a84863401045f4d796462020194c488e0632450b350640a8527d109f520e564aaf58e00a05812fa8d54e7214d50058186a48355ce674a5400457d1cda5210191)
    (exports := exports5) (chunks := stream5) hF hU h5 (by decide +kernel)
  have h6 := append_valid h5 hb5
  have hb6 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 55) (baseMask := 0x1a5a035a035b035200001f52000200001b5200520352035200001f5a00521041035203530052031a0000005203120000177b1b5a015203520000035303520008f7a5ff0e0000000000000a000000000000000000000000000009800000000000000001020802005884c53f5e14004310007bd0b0200080000ebf3628006e3000adf02201c1190007ff020016413600fff00404c5032000000000000000000000000000100000080000108000000000000090005000002681000430c51a0102fd4e3400c705867dffb50c4f6df6fff1ba821982a0000fffff5fefc6000fffef1fbec1568506effcbfff000f066ffdbedf00014afbbc965f000e000800010000009000000000000000000000000000000000000000840078000a0000000000000442000000038a2acaf59c0649bb0000000000000000040000008001babf33175d73f6ffffffffffffffffffffffffffc6a967ffc6cfcfff669f7bc00c14c5) (importMask := 0x3ffef17c6f7fffcff4534fdf77ff2bbfc7e7d889893090237051240c1034079d40a6dc0dce81613c04f00363c8a6c28fff180bd6f661fd41a0200800588c1457900541c37e43930c61ee940002142800016b60004880000eb0444110a102040c000020200012004a033033908232082010d100019010b270283133ec48326110c060129092002000464a4006720500100640885891d0975004429aa90000a905800f30a444100c40225e02438804899ef5a00e430351c52c0d0084)
    (exports := exports6) (chunks := stream6) hF hU h6 (by decide +kernel)
  have h7 := append_valid h6 hb6
  have hb7 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 52) (baseMask := 0x1b7a03530353000b00540357031300000056035e005a00540054075e17121041005603df005e035e02940b5e0001000017970bfe03de03f602d403df02d60800f7e2ffee0000000000000000080000000000000010000000000340000000000000004220010004000c3cbf8028c0120400c6d3334030e7006ebe3a00601a5000de7f4b592459108ffbee309f7c7200fffec3adefff30800000000200000200400000001000000000000010000000000000250002842a0202000bc213000000cf5cc081869110fffdbce41ec3c2fffc3f811987b6000fbffd0e7ff7000fffff1d7fde898fdefffdff7d17fffffffff7ff07dffeffffffff000724310040001000011018000000079c0080000100000800008000000004700006a400000000000004002000033e3efebfde0059bb0001000000000000000000000000fffff7767fb5fcfffffffffffffffffffffffffffefefeffef7fbdff671ffbc01f16c5) (importMask := 0x7effff214af58e4138d92b4f62ff7688c6c0434098a1cb14781208f05083925c50083dc9658a3a8020f221004610534702421e40db03e00c72e756ff97be3dff3c0ef853d28e80d701df3c820dd2992fd336e64c0169723200bf0c812140bc7941817c481a08d7fa27d13ac1131172042fc21c013ee6f1f0cb23188a108022002211551000910c901058db70ba45030b5d486053f0433c00184c4940262a4c06583600095859d092c00a120ae901f7b901242b92dcc63bccc4605823c21c049a0e34a6e1800a506dbe0108ae)
    (exports := exports7) (chunks := stream7) hF hU h7 (by decide +kernel)
  have h8 := append_valid h7 hb7
  have hb8 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 69) (baseMask := 0x1b5a1b120353005b00001b52031200001b52135a1f7a191200001b521b5a1041035a0053475a035a0000095a031a0001027b0b52575200120000035a035a000077f67f4e000000000000000041000000000000000000000000000080000000000000d0ea044004000c289fb39c281a0900a9e0ba42a1a9d02a9eb8ac40125800ffe0c0000984000adf0100d4387200adf09007e30fe000000200000000020000000000300000000000000000000000000000200000000480000e2000061004b9fca20015d000ffea9fe01fdd46fff3f7174525ab000ff73fc76ff2200ff73fc77ed60db5ccfe7c27fb000084e67c27df0005f23e642fff0001802100400000000004020000000608c000000000004800000000000006c000000000000000000000000000001a3cce6fd60669bb0000000000000000000000000000e7efb73f7fa7ffffffffffffffbfffffffffffffb7debb31ed43b15e449bfbc00e16c5) (importMask := 0x3feffe92c1cff47ffb76eb5d1ff727fcdf38f7abde7bbe55fe77f810b7fde15a06060beea7d795fa77337d8c9005a7dcdc0424003b0dbf4f8b804083083d2c85030e0042488509026f61c0044187067284f840101024a01af9850021acd21ca8e0e1100d0e301d78122b4020081000016120400428652130010528401421438400824608000418002d100c1921182042cc214010e0221344024181310800218221055040010089852080310ac40004150a0640000826820314a0840460a400612260008525190904008422a80014009018409201444198084205802020800188c348044445010e53e010a84)
    (exports := exports8) (chunks := stream8) hF hU h8 (by decide +kernel)
  have h9 := append_valid h8 hb8
  have hb9 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 52) (baseMask := 0xc7571b7b0054005b0054005f1f1b0000c75a035a0000005400000f7e077a1041031a031b000c005e0000052a000b0001077f1f7a0114177e0004157b000a820277977f4e0000000080000080000000000000000010000000000408b9000000000000fb02000000000d0ade0280c010440028800800005916da9ea8000030a071fff245840525010adf2f08de3052002da33bc4c98fa00000000000000000000000000000004008000000000000000000000000000000000000044008000000804c71b01ac7f0ef5c80605e0e84ff7a31224727ef103ff43e470fd7b92fb43c276fd7bdbdcece8e3683000ecf73deef7e015fb72fa777df008001100001000000811100000200000000000000000000005101000000000000000000000801000000000000001e3eceb07806083b0000000000000000000000000000fffffbdbbeb37df7fefff7ffffbff7fefff7fffe04debab0e563b11e679c1b001e90c5) (importMask := 0xfffcffdf6a0efddff97ffbfffff1f7ffc7fc11acdeecf1a88838c033ee7a8acfdefff8ae85ff39ef7b3efbf4e681002d0f810068e4df578ac104712fe9ca20c377f080404e0b20e8c02813a008000e8688500060070488100024f20000004070e54a430425218217612a081020024440435f0c200050afd5d751a000133482d000364004194aa5626b72147ba1080080040100206014004008029038411011400000a20c010c0221b4410538871884000004007500000ca490868a4b51e4d014fb7d802400c082288001480a42267acd171ab005085411d010500202a28401808f85a6482c054e19841421400012c810188c3584e4445810e736020082)
    (exports := exports9) (chunks := stream9) hF hU h9 (by decide +kernel)
  have h10 := append_valid h9 hb9
  have hb10 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 763) (fuel := 55) (baseMask := 0x31f033300041b5f00001553177b0000031a1f3e00541b5a0054035e1f3a1041000a035f0000175e0000052200010000053f0b7a029417f60000035f1b5e00037ed37fee000000000000000000000000000000a06000000000080004000000008200c3200420000c0ddade0e916000da000da25800010df7ca9a3a006030581472700720148d500ac77cb5880ab800adf14b55c36bb0000000000000000000040000000000000000020400000000000000460000000502520008c060430906e97810000e4d6e797c80e01e8f4efb73f324602ffeb92ff730070ff69d0ff632050ff7bdb3de8f95c9154781de95bcff3701dff73be77fb400000040000000000000000000000002220000040080100000000004000002f00008800000000120002000000003123e1ad07c04193300000000000000000000000000007f9fdfa8bff136f3f8fff7fffefff7fefff7ffffffc6bab1e563b15e679c1f001e90c5) (importMask := 0x3ffffffffffffffffffffffffffff8c134ca9fdf54f75f6826472280fcbd43ea4002cc03f4201b82accbbeb5c82804cc7d5f639bff9fefffabb90f877d808f780006800485580696005c5095c00cf10018003081020084028022000008384c8000020233680100822e210401410104408408401110247712208010102040080960c0010d0c3c2d6051eb41614878000079a0c814025e333411452a100000020000024480308c00000c0004110010000060200000c0021b04125308f1800820822107d0600146888140a4910bc0001411800401008820800114a884004390406103600085059e094500a428c8d2120a885850128144e1b2400607d00820c00188836844ac44050013e010482)
    (exports := exports10) (chunks := stream10) hF hU h10 (by decide +kernel)
  obtain ⟨_, ⟨v, hv⟩⟩ := hb10 (0, 0) (by decide +kernel)
  simpa using hv
