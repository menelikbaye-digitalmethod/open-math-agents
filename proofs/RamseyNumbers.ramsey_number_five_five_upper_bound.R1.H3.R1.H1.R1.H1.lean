import OMAReductions.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H3_R1_H1_R1

/-! Normalize the six neighbours of vertex zero by three adjacency bits.
  Each of the fourteen fixed ten-vertex graphs has its own resolution certificate. -/

-- Resolution verifier adapted from the accepted proof of
-- RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.
namespace OMA.R55Replay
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

end OMA.R55Replay

namespace R55Graph

open Finset SimpleGraph

private abbrev V := Fin 17
private def outer : Fin 1 ⊕ Fin 16 ≃ V := finSumFinEquiv
private def inner : Fin 6 ⊕ Fin 10 ≃ Fin 16 := finSumFinEquiv
private def near (i : Fin 6) : V := outer (.inr (inner (.inl i)))
private def far (j : Fin 10) : V := outer (.inr (inner (.inr j)))

private def reorder (p : Equiv.Perm (Fin 6)) : Equiv.Perm V :=
  outer.symm.trans <|
    (Equiv.sumCongr (Equiv.refl (Fin 1))
      (inner.symm.trans <| (Equiv.sumCongr p (Equiv.refl (Fin 10))).trans inner)).trans outer

@[simp] private lemma reorder_zero (p : Equiv.Perm (Fin 6)) : reorder p 0 = 0 := by
  change reorder p (outer (.inl 0)) = outer (.inl 0)
  simp [reorder]

@[simp] private lemma reorder_near (p : Equiv.Perm (Fin 6)) (i : Fin 6) :
    reorder p (near i) = near (p i) := by simp [reorder, near]

@[simp] private lemma reorder_far (p : Equiv.Perm (Fin 6)) (i : Fin 10) :
    reorder p (far i) = far i := by simp [reorder, far]

private def anchor (j : Fin 3) : V := ![far 1, far 4, far 0] j

private def score (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin 6) : Nat :=
  (decide (G.Adj (near i) (anchor 0))).toNat +
  2 * (decide (G.Adj (near i) (anchor 1))).toNat +
  4 * (decide (G.Adj (near i) (anchor 2))).toNat

private lemma reorder_score (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : Equiv.Perm (Fin 6)) (i : Fin 6) :
    score (G.comap (reorder p)) i = score G (p i) := by
  simp [score, anchor, SimpleGraph.comap_adj]
  by_cases h₀ : G.Adj (near (p i)) (far 1) <;>
    by_cases h₁ : G.Adj (near (p i)) (far 4) <;>
      by_cases h₂ : G.Adj (near (p i)) (far 0) <;> simp [h₀,h₁,h₂]

private def fixed (mask : Nat) (u v : V) : Option Bool :=
  if min u.val v.val = 0 then some (decide (max u.val v.val ≤ 6))
  else if 7 ≤ min u.val v.val then
    let j := max u.val v.val - 7
    some (!mask.testBit (j * (j - 1) / 2 + (min u.val v.val - 7)))
  else none

private lemma fixed_comm (mask : Nat) (u v : V) : fixed mask u v = fixed mask v u := by
  simp only [fixed,min_comm,max_comm]

private lemma fixed_ordered_sound (mask : Nat) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hNear : ∀ i : Fin 6, G.Adj 0 (near i))
    (hFar : ∀ i : Fin 10, ¬ G.Adj 0 (far i))
    (hMask : ∀ i j : Fin 10, i.val < j.val →
      (G.Adj (far i) (far j) ↔ mask.testBit (j.val * (j.val - 1) / 2 + i.val) = false))
    (u v : V) (hlt : u < v) (b : Bool) (hf : fixed mask u v = some b) :
    decide (G.Adj u v) = b := by
  have hv : u.val < v.val := hlt
  rw [fixed,min_eq_left hv.le,max_eq_right hv.le] at hf
  by_cases hu : u.val = 0
  · have hu' : u = 0 := Fin.ext hu
    subst u
    by_cases hsmall : v.val ≤ 6
    · let i : Fin 6 := ⟨v.val - 1, by omega⟩
      have hi : near i = v := Fin.ext (by change 1 + (v.val - 1) = v.val; omega)
      have ha := hNear i
      rw [hi] at ha
      simp [hsmall] at hf
      simp [ha, ← hf]
    · let i : Fin 10 := ⟨v.val - 7, by omega⟩
      have hi : far i = v := Fin.ext (by change 1 + (6 + (v.val - 7)) = v.val; omega)
      have ha := hFar i
      rw [hi] at ha
      simp only [if_pos hu, Option.some.injEq, decide_eq_false hsmall] at hf
      simp [ha, ← hf]
  · by_cases hlarge : 7 ≤ u.val
    · let i : Fin 10 := ⟨u.val - 7, by omega⟩
      let j : Fin 10 := ⟨v.val - 7, by omega⟩
      have hi : far i = u := Fin.ext (by change 1 + (6 + (u.val - 7)) = u.val; omega)
      have hj : far j = v := Fin.ext (by change 1 + (6 + (v.val - 7)) = v.val; omega)
      have hij : i.val < j.val := by dsimp [i,j]; omega
      have hh := hMask i j hij
      rw [hi,hj] at hh
      simp only [if_neg hu, if_pos hlarge, Option.some.injEq] at hf
      rw [← hf]
      change decide (G.Adj u v) = !mask.testBit (j.val * (j.val - 1) / 2 + i.val)
      cases ht : mask.testBit (j.val * (j.val - 1) / 2 + i.val) with
      | false => simp [hh.mpr ht]
      | true =>
        have hn : ¬ G.Adj u v := fun h => Bool.noConfusion (ht.symm.trans (hh.mp h))
        simp [hn]
    · simp [hu,hlarge] at hf
private abbrev Lit := V × V × Bool

private inductive Row where
  | clique (vertices : List V)
  | indep (vertices : List V)
  | maxDeg (center : V) (vertices : List V)
  | minDeg (center : V) (vertices : List V)
  | order (left right : Fin 6) (badLeft badRight : Fin 8)

private def pairs (color : Bool) (vertices : List V) : List Lit :=
  vertices.flatMap fun u => (vertices.filter fun v => decide (u < v)).map fun v => (u,v,color)

private lemma mem_pairs {color : Bool} {vs : List V} {u v : V}
    (hu : u ∈ vs) (hv : v ∈ vs) (hlt : u < v) : (u,v,color) ∈ pairs color vs :=
  List.mem_flatMap.mpr ⟨u, hu,
    List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv, decide_eq_true hlt⟩, rfl⟩⟩

private def scoreLits (i : Fin 6) (code : Fin 8) : List Lit :=
  (List.finRange 3).map fun j => (near i, anchor j, !code.val.testBit j.val)

private def Row.lits : Row → List Lit
  | .clique s => pairs false s
  | .indep s => pairs true s
  | .maxDeg v s => s.map fun w => (v,w,false)
  | .minDeg v s => s.map fun w => (v,w,true)
  | .order a b l r => scoreLits a l ++ scoreLits b r

private def Row.shape : Row → Bool
  | .clique s => decide (s.toFinset.card = 5)
  | .indep s => decide (s.toFinset.card = 4)
  | .maxDeg v s => decide (s.toFinset.card = 8 ∧ v ∉ s.toFinset)
  | .minDeg v s => decide (s.toFinset.card = 11 ∧ v ∉ s.toFinset)
  | .order a b l r => decide (a ≤ b ∧ r < l)

private def SatLit (G : SimpleGraph V) [DecidableRel G.Adj] (l : Lit) : Prop :=
  decide (G.Adj l.1 l.2.1) = l.2.2

private theorem codeBits : ∀ code : Fin 8,
    (code.val.testBit 0).toNat + 2 * (code.val.testBit 1).toNat +
      4 * (code.val.testBit 2).toNat = code.val := by decide +kernel

private lemma score_of_no_lit (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin 6) (c : Fin 8) (none : ∀ l ∈ scoreLits i c, ¬ SatLit G l) : score G i = c.val := by
  have bit_eq (j : Fin 3) : decide (G.Adj (near i) (anchor j)) = c.val.testBit j.val := by
    have h := none (near i, anchor j, !c.val.testBit j.val) (by
      exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    unfold SatLit at h
    cases h₁ : decide (G.Adj (near i) (anchor j)) <;>
      cases h₂ : c.val.testBit j.val <;> simp_all
  unfold score
  rw [bit_eq 0, bit_eq 1, bit_eq 2]
  exact codeBits c

private theorem Row.witness (G : SimpleGraph V) [DecidableRel G.Adj]
    (h5 : G.CliqueFree 5) (h4 : Gᶜ.CliqueFree 4)
    (degrees : ∀ v, 6 ≤ G.degree v ∧ G.degree v ≤ 7)
    (sorted : Monotone (score G)) (row : Row) (hshape : row.shape = true) :
    ∃ l ∈ row.lits, SatLit G l := by
  by_contra h
  have bad (l : Lit) (hl : l ∈ row.lits) : ¬ SatLit G l := fun hs => h ⟨l, hl, hs⟩
  cases row with
  | clique s =>
    have hs : s.toFinset.card = 5 := of_decide_eq_true hshape
    apply h5 s.toFinset
    refine ⟨?_, hs⟩
    intro u hu v hv hne
    have hu' : u ∈ s := List.mem_toFinset.mp hu
    have hv' : v ∈ s := List.mem_toFinset.mp hv
    rcases lt_or_gt_of_ne hne with huv | hvu
    · simpa [SatLit] using bad (u,v,false) (mem_pairs hu' hv' huv)
    · have hadj : G.Adj v u := by simpa [SatLit] using bad (v,u,false) (mem_pairs hv' hu' hvu)
      exact hadj.symm
  | indep s =>
    have hs : s.toFinset.card = 4 := of_decide_eq_true hshape
    apply h4 s.toFinset
    refine ⟨?_, hs⟩
    intro u hu v hv hne
    have hu' : u ∈ s := List.mem_toFinset.mp hu
    have hv' : v ∈ s := List.mem_toFinset.mp hv
    rw [compl_adj]
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne hne with huv | hvu
    · simpa [SatLit] using bad (u,v,true) (mem_pairs hu' hv' huv)
    · intro hadj
      have hno : ¬ G.Adj v u := by simpa [SatLit] using bad (v,u,true) (mem_pairs hv' hu' hvu)
      exact hno hadj.symm
  | maxDeg v s =>
    have hs : s.toFinset.card = 8 ∧ v ∉ s.toFinset := of_decide_eq_true hshape
    have sub : s.toFinset ⊆ G.neighborFinset v := by
      intro w hw
      rw [mem_neighborFinset]
      simpa [SatLit] using bad (v,w,false) (List.mem_map.mpr ⟨w, List.mem_toFinset.mp hw, rfl⟩)
    have bound := Finset.card_le_card sub
    rw [hs.1, card_neighborFinset_eq_degree] at bound
    have upper := (degrees v).2
    omega
  | minDeg v s =>
    have hs : s.toFinset.card = 11 ∧ v ∉ s.toFinset := of_decide_eq_true hshape
    have sub : s.toFinset ⊆ Gᶜ.neighborFinset v := by
      intro w hw
      rw [mem_neighborFinset, compl_adj]
      refine ⟨fun h => hs.2 (h ▸ hw), ?_⟩
      simpa [SatLit] using bad (v,w,true) (List.mem_map.mpr ⟨w, List.mem_toFinset.mp hw, rfl⟩)
    have bound := Finset.card_le_card sub
    rw [hs.1, card_neighborFinset_eq_degree, degree_compl, Fintype.card_fin] at bound
    have lower := (degrees v).1
    omega
  | order a b l r =>
    have hlt : a ≤ b ∧ r < l := of_decide_eq_true hshape
    have ha := score_of_no_lit G a l (fun x hx => bad x (List.mem_append_left _ hx))
    have hb := score_of_no_lit G b r (fun x hx => bad x (List.mem_append_right _ hx))
    have hs := sorted hlt.1
    rw [ha,hb] at hs
    exact (not_lt_of_ge hs) hlt.2
private def edgeIndex (u v : V) : Nat :=
  let j := max u.val v.val
  j * (j - 1) / 2 + min u.val v.val

private def endpoints : List (V × V) :=
  (List.finRange 17).flatMap fun v =>
    ((List.finRange 17).filter fun u => decide (u < v)).map fun u => (u,v)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem endpoints_ok : ∀ u v : V, u ≠ v →
    endpoints[edgeIndex u v]? = some (min u v,max u v) := by decide +kernel

private def assign (G : SimpleGraph V) [DecidableRel G.Adj] (i : Nat) : Bool :=
  match endpoints[i]? with
  | none => false
  | some (u,v) => decide (G.Adj u v)

private lemma adj_bool_symm (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    decide (G.Adj u v) = decide (G.Adj v u) := by
  by_cases h : G.Adj u v
  · simp [h,h.symm]
  · have hn : ¬ G.Adj v u := fun t => h t.symm
    simp [h,hn]

private lemma assign_edge (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hne : u ≠ v) :
    assign G (edgeIndex u v) = decide (G.Adj u v) := by
  unfold assign
  rw [endpoints_ok u v hne]
  rcases le_total u v with h | h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h]
    exact adj_bool_symm G v u

private def litBit (l : Lit) : Nat := 2 ^ edgeIndex l.1 l.2.1

private def masks : List Lit → Nat × Nat
  | [] => (0,0)
  | l :: ls =>
    let (pos,neg) := masks ls
    if l.2.2 then (litBit l ||| pos,neg) else (pos,litBit l ||| neg)

private lemma bit_of_mem {l : Lit} {ls : List Lit} (hm : l ∈ ls) :
    (if l.2.2 then (masks ls).1 else (masks ls).2).testBit (edgeIndex l.1 l.2.1) = true := by
  induction ls with
  | nil => simp at hm
  | cons y ys ih =>
    rcases List.mem_cons.mp hm with h | h
    · subst y
      cases e : l.2.2 <;> simp [masks,e,litBit,Nat.testBit_two_pow_self]
    · have hb := ih h
      cases e : l.2.2 <;> cases f : y.2.2 <;>
        simp_all only [masks,Bool.false_eq_true,reduceIte,Nat.testBit_or,Bool.or_true]

private def Row.clause (r : Row) (mask : Nat) : Nat × Nat :=
  masks (r.lits.filter fun l => decide (fixed mask l.1 l.2.1 = none))

private def Row.checked (r : Row) (mask : Nat) : Bool :=
  r.shape &&
    r.lits.all (fun l => decide (l.1 ≠ l.2.1 ∧ fixed mask l.1 l.2.1 ≠ some l.2.2)) &&
    decide ((r.clause mask).1 &&& (r.clause mask).2 = 0)

private theorem Row.sound (mask : Nat) (G : SimpleGraph V) [DecidableRel G.Adj]
    (h5 : G.CliqueFree 5) (h4 : Gᶜ.CliqueFree 4)
    (degrees : ∀ v, 6 ≤ G.degree v ∧ G.degree v ≤ 7) (ordered : Monotone (score G))
    (hfix : ∀ u v : V, u ≠ v → ∀ b : Bool, fixed mask u v = some b → decide (G.Adj u v) = b)
    (r : Row) (hc : r.checked mask = true) :
    (r.clause mask).1 &&& (r.clause mask).2 = 0 ∧ ∃ i,
      ((r.clause mask).1.testBit i = true ∧ assign G i = true) ∨
      ((r.clause mask).2.testBit i = true ∧ assign G i = false) := by
  simp only [Row.checked,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hshape,hstruct⟩,hdis⟩ := hc
  obtain ⟨l,hl,hSat⟩ := Row.witness G h5 h4 degrees ordered r hshape
  have good : l.1 ≠ l.2.1 ∧ fixed mask l.1 l.2.1 ≠ some l.2.2 :=
    of_decide_eq_true (List.all_eq_true.mp hstruct l hl)
  have free : fixed mask l.1 l.2.1 = none := by
    cases e : fixed mask l.1 l.2.1 with
    | none => rfl
    | some b =>
      have h := hfix l.1 l.2.1 good.1 b e
      change decide (G.Adj l.1 l.2.1) = l.2.2 at hSat
      have hb : b = l.2.2 := h.symm.trans hSat
      exact (good.2 (e.trans (congrArg some hb))).elim
  have hmem : l ∈ r.lits.filter (fun x => decide (fixed mask x.1 x.2.1 = none)) :=
    List.mem_filter.mpr ⟨hl,decide_eq_true free⟩
  have hb := bit_of_mem hmem
  have ha : assign G (edgeIndex l.1 l.2.1) = l.2.2 := (assign_edge G good.1).trans hSat
  refine ⟨hdis,edgeIndex l.1 l.2.1,?_⟩
  cases e : l.2.2
  · exact Or.inr ⟨by simpa [Row.clause,e] using hb, ha.trans e⟩
  · exact Or.inl ⟨by simpa [Row.clause,e] using hb, ha.trans e⟩
private lemma near_eq (i : Fin 6) : near i = ⟨1+i.val, by omega⟩ := rfl
private lemma far_eq (i : Fin 10) : far i = ⟨7+i.val, by omega⟩ :=
  Fin.ext (by change 1+(6+i.val) = 7+i.val; omega)

open OMA.R55Replay in
private theorem graphImpossible (mask : Nat) (rows : List Row)
    (checked : rows.all (fun r => r.checked mask) = true)
    (refute : ∀ a : Nat → Bool, (∀ cl ∈ rows.map (fun r => r.clause mask), validCl a cl) → False)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h5 : G.CliqueFree 5) (h4 : Gᶜ.CliqueFree 4)
    (degrees : ∀ v, 6 ≤ G.degree v ∧ G.degree v ≤ 7)
    (hNear : ∀ i : Fin 6, G.Adj 0 ⟨1+i.val, by omega⟩)
    (hFar : ∀ i : Fin 10, ¬ G.Adj 0 ⟨7+i.val, by omega⟩)
    (hMask : ∀ i j : Fin 10, i.val < j.val →
      (G.Adj ⟨7+i.val, by omega⟩ ⟨7+j.val, by omega⟩ ↔
        mask.testBit (j.val * (j.val - 1) / 2 + i.val) = false)) : False := by
  let p := Tuple.sort (score G)
  let e := reorder p
  let H := G.comap e
  letI : DecidableRel H.Adj := inferInstanceAs (DecidableRel (G.comap e).Adj)
  let f : H ≃g G := SimpleGraph.Iso.comap e G
  have h5' : H.CliqueFree 5 := SimpleGraph.CliqueFree.comap f.isContained h5
  have h4' : Hᶜ.CliqueFree 4 :=
    SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.complEquiv f.toEmbedding).isContained h4
  have degrees' (v : V) : 6 ≤ H.degree v ∧ H.degree v ≤ 7 := by
    rw [← f.degree_eq v]
    exact degrees (e v)
  have hNear' (i : Fin 6) : H.Adj 0 (near i) := by
    change G.Adj (reorder p 0) (reorder p (near i))
    rw [reorder_zero,reorder_near,near_eq]
    exact hNear (p i)
  have hFar' (i : Fin 10) : ¬ H.Adj 0 (far i) := by
    change ¬G.Adj (reorder p 0) (reorder p (far i))
    rw [reorder_zero,reorder_far,far_eq]
    exact hFar i
  have hMask' (i j : Fin 10) (hij : i.val < j.val) :
      H.Adj (far i) (far j) ↔ mask.testBit (j.val * (j.val - 1) / 2 + i.val) = false := by
    change G.Adj (reorder p (far i)) (reorder p (far j)) ↔ _
    rw [reorder_far,reorder_far,far_eq,far_eq]
    exact hMask i j hij
  have ordered : Monotone (score H) := by
    intro i j hij
    change score (G.comap (reorder p)) i ≤ score (G.comap (reorder p)) j
    rw [reorder_score,reorder_score]
    exact Tuple.monotone_sort (score G) hij
  have hfix (u v : V) (hne : u ≠ v) (b : Bool) (hb : fixed mask u v = some b) :
      decide (H.Adj u v) = b := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact fixed_ordered_sound mask H hNear' hFar' hMask' u v hlt b hb
    · rw [adj_bool_symm H u v]
      exact fixed_ordered_sound mask H hNear' hFar' hMask' v u hgt b ((fixed_comm mask v u).trans hb)
  have hF : ∀ cl ∈ rows.map (fun r => r.clause mask), validCl (assign H) cl := by
    intro cl hcl
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hcl
    exact Row.sound mask H h5' h4' degrees' ordered hfix r (List.all_eq_true.mp checked r hr)
  exact refute (assign H) hF

private def g0rows0 : List Row := [
  .maxDeg 10 [1, 2, 7, 8, 9, 11, 12, 13],
  .maxDeg 10 [1, 3, 7, 8, 9, 11, 12, 13],
  .maxDeg 10 [1, 4, 7, 8, 9, 11, 12, 13],
  .maxDeg 10 [1, 5, 7, 8, 9, 11, 12, 13],
  .maxDeg 10 [1, 6, 7, 8, 9, 11, 12, 13],
  .maxDeg 10 [2, 3, 7, 8, 9, 11, 12, 13],
  .maxDeg 10 [2, 4, 7, 8, 9, 11, 12, 13],
  .maxDeg 10 [2, 5, 7, 8, 9, 11, 12, 13],
  .maxDeg 10 [2, 6, 7, 8, 9, 11, 12, 13],
  .maxDeg 10 [3, 4, 7, 8, 9, 11, 12, 13],
  .maxDeg 10 [3, 5, 7, 8, 9, 11, 12, 13],
  .maxDeg 10 [3, 6, 7, 8, 9, 11, 12, 13],
  .maxDeg 10 [4, 5, 7, 8, 9, 11, 12, 13],
  .maxDeg 10 [4, 6, 7, 8, 9, 11, 12, 13],
  .maxDeg 10 [5, 6, 7, 8, 9, 11, 12, 13],
  .maxDeg 11 [1, 4, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [1, 5, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [1, 6, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [2, 3, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [2, 4, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [2, 5, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [2, 6, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [3, 4, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [3, 5, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [3, 6, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [4, 5, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [4, 6, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [5, 6, 8, 9, 10, 12, 13, 14],
  .maxDeg 12 [1, 2, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [1, 3, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [1, 4, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [1, 5, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [1, 6, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [2, 3, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [2, 4, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [2, 5, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [2, 6, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [3, 4, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [3, 5, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [3, 6, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [4, 5, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [4, 6, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [5, 6, 9, 10, 11, 13, 14, 15],
  .maxDeg 13 [1, 2, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [1, 3, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [1, 4, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [1, 5, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [1, 6, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [2, 3, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [2, 4, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [2, 5, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [2, 6, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [3, 4, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [3, 5, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [3, 6, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [4, 5, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [4, 6, 10, 11, 12, 14, 15, 16],
  .maxDeg 7 [1, 2, 4, 8, 9, 10, 15, 16],
  .maxDeg 7 [1, 2, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [1, 3, 4, 8, 9, 10, 15, 16],
  .maxDeg 7 [1, 3, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [1, 4, 5, 8, 9, 10, 15, 16],
  .maxDeg 7 [1, 4, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [1, 5, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [2, 3, 4, 8, 9, 10, 15, 16],
  .maxDeg 7 [2, 3, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [2, 4, 5, 8, 9, 10, 15, 16],
  .maxDeg 7 [2, 4, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [2, 5, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [3, 4, 5, 8, 9, 10, 15, 16],
  .maxDeg 7 [3, 4, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [3, 5, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [4, 5, 6, 8, 9, 10, 15, 16],
  .maxDeg 8 [1, 2, 3, 7, 9, 10, 11, 16],
  .maxDeg 8 [1, 2, 6, 7, 9, 10, 11, 16],
  .maxDeg 8 [1, 3, 4, 7, 9, 10, 11, 16],
  .maxDeg 8 [1, 3, 6, 7, 9, 10, 11, 16],
  .maxDeg 8 [1, 4, 5, 7, 9, 10, 11, 16],
  .maxDeg 8 [1, 4, 6, 7, 9, 10, 11, 16],
  .maxDeg 8 [1, 5, 6, 7, 9, 10, 11, 16],
  .maxDeg 8 [2, 3, 4, 7, 9, 10, 11, 16],
  .maxDeg 8 [2, 3, 5, 7, 9, 10, 11, 16],
  .maxDeg 8 [2, 3, 6, 7, 9, 10, 11, 16],
  .maxDeg 8 [2, 4, 5, 7, 9, 10, 11, 16],
  .maxDeg 8 [2, 4, 6, 7, 9, 10, 11, 16],
  .maxDeg 8 [2, 5, 6, 7, 9, 10, 11, 16],
  .maxDeg 8 [3, 4, 5, 7, 9, 10, 11, 16],
  .maxDeg 8 [3, 4, 6, 7, 9, 10, 11, 16],
  .maxDeg 8 [3, 5, 6, 7, 9, 10, 11, 16],
  .maxDeg 8 [4, 5, 6, 7, 9, 10, 11, 16],
  .maxDeg 9 [1, 2, 4, 7, 8, 10, 11, 12],
  .maxDeg 9 [1, 2, 5, 7, 8, 10, 11, 12],
  .maxDeg 9 [1, 2, 6, 7, 8, 10, 11, 12],
  .maxDeg 9 [1, 3, 4, 7, 8, 10, 11, 12],
  .maxDeg 9 [1, 3, 5, 7, 8, 10, 11, 12],
  .maxDeg 9 [1, 3, 6, 7, 8, 10, 11, 12],
  .maxDeg 9 [1, 4, 5, 7, 8, 10, 11, 12],
  .maxDeg 9 [1, 4, 6, 7, 8, 10, 11, 12],
  .maxDeg 9 [1, 5, 6, 7, 8, 10, 11, 12],
  .maxDeg 9 [2, 3, 4, 7, 8, 10, 11, 12]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g0checked0 : g0rows0.all (fun r => r.checked 4131253357632) = true := by decide +kernel

private def g0rows1 : List Row := [
  .maxDeg 9 [2, 3, 5, 7, 8, 10, 11, 12],
  .maxDeg 9 [2, 3, 6, 7, 8, 10, 11, 12],
  .maxDeg 9 [2, 4, 5, 7, 8, 10, 11, 12],
  .maxDeg 9 [2, 4, 6, 7, 8, 10, 11, 12],
  .maxDeg 9 [2, 5, 6, 7, 8, 10, 11, 12],
  .maxDeg 9 [3, 4, 5, 7, 8, 10, 11, 12],
  .maxDeg 9 [3, 4, 6, 7, 8, 10, 11, 12],
  .maxDeg 9 [3, 5, 6, 7, 8, 10, 11, 12],
  .maxDeg 14 [1, 2, 3, 11, 12, 13, 15, 16],
  .maxDeg 14 [1, 2, 4, 11, 12, 13, 15, 16],
  .maxDeg 14 [1, 2, 5, 11, 12, 13, 15, 16],
  .maxDeg 14 [1, 2, 6, 11, 12, 13, 15, 16],
  .maxDeg 14 [1, 3, 4, 11, 12, 13, 15, 16],
  .maxDeg 14 [1, 3, 5, 11, 12, 13, 15, 16],
  .maxDeg 14 [1, 3, 6, 11, 12, 13, 15, 16],
  .maxDeg 14 [1, 4, 5, 11, 12, 13, 15, 16],
  .maxDeg 14 [1, 4, 6, 11, 12, 13, 15, 16],
  .maxDeg 14 [1, 5, 6, 11, 12, 13, 15, 16],
  .maxDeg 14 [2, 3, 4, 11, 12, 13, 15, 16],
  .maxDeg 14 [2, 3, 5, 11, 12, 13, 15, 16],
  .maxDeg 14 [2, 3, 6, 11, 12, 13, 15, 16],
  .maxDeg 14 [2, 4, 5, 11, 12, 13, 15, 16],
  .maxDeg 14 [2, 5, 6, 11, 12, 13, 15, 16],
  .maxDeg 14 [3, 4, 5, 11, 12, 13, 15, 16],
  .maxDeg 14 [3, 4, 6, 11, 12, 13, 15, 16],
  .maxDeg 14 [3, 5, 6, 11, 12, 13, 15, 16],
  .maxDeg 14 [4, 5, 6, 11, 12, 13, 15, 16],
  .maxDeg 15 [1, 2, 3, 7, 12, 13, 14, 16],
  .maxDeg 15 [1, 2, 4, 7, 12, 13, 14, 16],
  .maxDeg 15 [1, 2, 5, 7, 12, 13, 14, 16],
  .maxDeg 15 [1, 2, 6, 7, 12, 13, 14, 16],
  .maxDeg 15 [1, 3, 4, 7, 12, 13, 14, 16],
  .maxDeg 15 [1, 3, 5, 7, 12, 13, 14, 16],
  .maxDeg 15 [1, 3, 6, 7, 12, 13, 14, 16],
  .maxDeg 15 [1, 4, 5, 7, 12, 13, 14, 16],
  .maxDeg 15 [1, 4, 6, 7, 12, 13, 14, 16],
  .maxDeg 15 [1, 5, 6, 7, 12, 13, 14, 16],
  .maxDeg 15 [2, 3, 4, 7, 12, 13, 14, 16],
  .maxDeg 15 [2, 3, 5, 7, 12, 13, 14, 16],
  .maxDeg 15 [2, 3, 6, 7, 12, 13, 14, 16],
  .maxDeg 15 [2, 4, 5, 7, 12, 13, 14, 16],
  .maxDeg 15 [2, 4, 6, 7, 12, 13, 14, 16],
  .maxDeg 15 [2, 5, 6, 7, 12, 13, 14, 16],
  .maxDeg 15 [3, 4, 5, 7, 12, 13, 14, 16],
  .maxDeg 15 [3, 4, 6, 7, 12, 13, 14, 16],
  .maxDeg 15 [3, 5, 6, 7, 12, 13, 14, 16],
  .maxDeg 15 [4, 5, 6, 7, 12, 13, 14, 16],
  .maxDeg 16 [1, 2, 4, 7, 8, 13, 14, 15],
  .maxDeg 16 [1, 2, 5, 7, 8, 13, 14, 15],
  .maxDeg 16 [1, 2, 6, 7, 8, 13, 14, 15],
  .maxDeg 16 [1, 3, 4, 7, 8, 13, 14, 15],
  .maxDeg 16 [1, 3, 5, 7, 8, 13, 14, 15],
  .maxDeg 16 [1, 3, 6, 7, 8, 13, 14, 15],
  .maxDeg 16 [1, 4, 5, 7, 8, 13, 14, 15],
  .maxDeg 16 [1, 4, 6, 7, 8, 13, 14, 15],
  .maxDeg 16 [1, 5, 6, 7, 8, 13, 14, 15],
  .maxDeg 16 [2, 3, 4, 7, 8, 13, 14, 15],
  .maxDeg 16 [2, 3, 5, 7, 8, 13, 14, 15],
  .maxDeg 16 [2, 3, 6, 7, 8, 13, 14, 15],
  .maxDeg 16 [2, 4, 5, 7, 8, 13, 14, 15],
  .maxDeg 16 [2, 4, 6, 7, 8, 13, 14, 15],
  .maxDeg 16 [2, 5, 6, 7, 8, 13, 14, 15],
  .maxDeg 16 [3, 4, 5, 7, 8, 13, 14, 15],
  .maxDeg 16 [3, 4, 6, 7, 8, 13, 14, 15],
  .maxDeg 16 [4, 5, 6, 7, 8, 13, 14, 15],
  .clique [1, 12, 13, 14, 15],
  .clique [1, 13, 14, 15, 16],
  .clique [2, 12, 13, 14, 15],
  .clique [2, 13, 14, 15, 16],
  .clique [3, 12, 13, 14, 15],
  .clique [3, 13, 14, 15, 16],
  .clique [4, 8, 9, 10, 11],
  .clique [4, 9, 10, 11, 12],
  .clique [4, 10, 11, 12, 13],
  .clique [4, 11, 12, 13, 14],
  .clique [5, 7, 8, 9, 10],
  .clique [6, 7, 8, 9, 10],
  .indep [1, 2, 7, 11],
  .indep [1, 2, 7, 12],
  .indep [1, 2, 8, 12],
  .indep [1, 2, 12, 16],
  .indep [1, 3, 7, 11],
  .indep [1, 3, 7, 12],
  .indep [1, 3, 8, 12],
  .indep [1, 4, 7, 11],
  .indep [1, 4, 7, 12],
  .indep [1, 4, 7, 13],
  .indep [1, 4, 7, 14],
  .indep [1, 4, 8, 12],
  .indep [1, 4, 8, 13],
  .indep [1, 4, 8, 14],
  .indep [1, 4, 8, 15],
  .indep [1, 4, 9, 15],
  .indep [1, 4, 9, 16],
  .indep [1, 4, 10, 14],
  .indep [1, 4, 10, 15],
  .indep [1, 4, 10, 16],
  .indep [1, 5, 7, 12],
  .indep [1, 5, 8, 12],
  .indep [1, 5, 8, 13]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g0checked1 : g0rows1.all (fun r => r.checked 4131253357632) = true := by decide +kernel

private def g0rows2 : List Row := [
  .indep [1, 5, 8, 14],
  .indep [1, 5, 8, 15],
  .indep [1, 5, 9, 13],
  .indep [1, 5, 9, 14],
  .indep [1, 5, 10, 14],
  .indep [1, 5, 10, 15],
  .indep [1, 5, 10, 16],
  .indep [1, 5, 11, 15],
  .indep [1, 5, 11, 16],
  .indep [1, 5, 12, 16],
  .indep [1, 6, 7, 11],
  .indep [1, 6, 7, 12],
  .indep [1, 6, 8, 12],
  .indep [1, 6, 8, 13],
  .indep [1, 6, 8, 14],
  .indep [1, 6, 9, 13],
  .indep [1, 6, 9, 14],
  .indep [1, 6, 10, 14],
  .indep [1, 6, 10, 15],
  .indep [1, 6, 10, 16],
  .indep [1, 6, 11, 15],
  .indep [1, 6, 11, 16],
  .indep [1, 6, 12, 16],
  .indep [2, 3, 7, 11],
  .indep [2, 3, 7, 12],
  .indep [2, 3, 8, 12],
  .indep [2, 4, 7, 11],
  .indep [2, 4, 7, 12],
  .indep [2, 4, 7, 13],
  .indep [2, 4, 7, 14],
  .indep [2, 4, 8, 12],
  .indep [2, 4, 8, 13],
  .indep [2, 4, 8, 14],
  .indep [2, 4, 8, 15],
  .indep [2, 4, 9, 15],
  .indep [2, 4, 9, 16],
  .indep [2, 4, 10, 14],
  .indep [2, 4, 10, 15],
  .indep [2, 4, 10, 16],
  .indep [2, 5, 7, 12],
  .indep [2, 5, 8, 12],
  .indep [2, 5, 8, 13],
  .indep [2, 5, 8, 14],
  .indep [2, 5, 8, 15],
  .indep [2, 5, 9, 13],
  .indep [2, 5, 9, 14],
  .indep [2, 5, 10, 14],
  .indep [2, 5, 10, 15],
  .indep [2, 5, 10, 16],
  .indep [2, 5, 11, 15],
  .indep [2, 5, 11, 16],
  .indep [2, 5, 12, 16],
  .indep [2, 6, 7, 11],
  .indep [2, 6, 7, 12],
  .indep [2, 6, 8, 12],
  .indep [2, 6, 8, 13],
  .indep [2, 6, 8, 14],
  .indep [2, 6, 9, 13],
  .indep [2, 6, 9, 14],
  .indep [2, 6, 10, 14],
  .indep [2, 6, 10, 15],
  .indep [2, 6, 10, 16],
  .indep [2, 6, 11, 15],
  .indep [2, 6, 11, 16],
  .indep [2, 6, 12, 16],
  .indep [3, 4, 7, 11],
  .indep [3, 4, 7, 12],
  .indep [3, 4, 7, 13],
  .indep [3, 4, 7, 14],
  .indep [3, 4, 8, 12],
  .indep [3, 4, 8, 13],
  .indep [3, 4, 8, 14],
  .indep [3, 4, 8, 15],
  .indep [3, 4, 9, 15],
  .indep [3, 4, 9, 16],
  .indep [3, 4, 10, 14],
  .indep [3, 4, 10, 15],
  .indep [3, 4, 10, 16],
  .indep [3, 5, 7, 11],
  .indep [3, 5, 7, 12],
  .indep [3, 5, 7, 13],
  .indep [3, 5, 8, 12],
  .indep [3, 5, 8, 13],
  .indep [3, 5, 8, 14],
  .indep [3, 5, 9, 13],
  .indep [3, 5, 9, 14],
  .indep [3, 5, 10, 14],
  .indep [3, 5, 10, 16],
  .indep [3, 5, 11, 15],
  .indep [3, 5, 11, 16],
  .indep [3, 5, 12, 16],
  .indep [3, 6, 7, 11],
  .indep [3, 6, 7, 12],
  .indep [3, 6, 8, 12],
  .indep [3, 6, 9, 13],
  .indep [3, 6, 9, 14],
  .indep [3, 6, 10, 14],
  .indep [3, 6, 10, 16],
  .indep [3, 6, 11, 15],
  .indep [3, 6, 11, 16]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g0checked2 : g0rows2.all (fun r => r.checked 4131253357632) = true := by decide +kernel

private def g0rows3 : List Row := [
  .indep [3, 6, 12, 16],
  .indep [4, 5, 7, 11],
  .indep [4, 5, 7, 12],
  .indep [4, 5, 7, 14],
  .indep [4, 5, 8, 12],
  .indep [4, 5, 8, 13],
  .indep [4, 5, 8, 14],
  .indep [4, 5, 8, 15],
  .indep [4, 5, 9, 13],
  .indep [4, 5, 9, 14],
  .indep [4, 5, 9, 15],
  .indep [4, 5, 9, 16],
  .indep [4, 5, 10, 14],
  .indep [4, 5, 10, 15],
  .indep [4, 5, 10, 16],
  .indep [4, 5, 12, 16],
  .indep [4, 6, 7, 12],
  .indep [4, 6, 7, 14],
  .indep [4, 6, 8, 12],
  .indep [4, 6, 8, 13],
  .indep [4, 6, 8, 14],
  .indep [4, 6, 8, 15],
  .indep [4, 6, 9, 13],
  .indep [4, 6, 9, 14],
  .indep [4, 6, 9, 15],
  .indep [4, 6, 9, 16],
  .indep [4, 6, 10, 14],
  .indep [4, 6, 10, 15],
  .indep [4, 6, 10, 16],
  .indep [4, 6, 11, 15],
  .indep [4, 6, 12, 16],
  .indep [5, 6, 7, 12],
  .indep [5, 6, 8, 12],
  .indep [5, 6, 8, 13],
  .indep [5, 6, 9, 13],
  .indep [5, 6, 10, 14],
  .indep [5, 6, 10, 15],
  .indep [5, 6, 11, 15],
  .indep [5, 6, 11, 16],
  .indep [5, 6, 12, 16],
  .clique [0, 1, 2, 3, 4],
  .clique [0, 1, 2, 3, 5],
  .clique [0, 1, 2, 3, 6],
  .clique [0, 1, 2, 4, 5],
  .clique [0, 1, 2, 4, 6],
  .clique [0, 1, 2, 5, 6],
  .clique [0, 1, 3, 4, 5],
  .clique [0, 1, 3, 4, 6],
  .clique [0, 1, 3, 5, 6],
  .clique [0, 1, 4, 5, 6],
  .clique [0, 2, 3, 4, 5],
  .clique [0, 2, 3, 4, 6],
  .clique [0, 2, 3, 5, 6],
  .clique [0, 2, 4, 5, 6],
  .clique [0, 3, 4, 5, 6],
  .indep [1, 4, 5, 10],
  .indep [1, 4, 5, 12],
  .indep [1, 4, 6, 8],
  .indep [1, 4, 6, 9],
  .indep [1, 4, 6, 10],
  .indep [1, 4, 6, 12],
  .indep [1, 4, 6, 13],
  .indep [1, 4, 6, 15],
  .indep [1, 5, 6, 11],
  .indep [1, 5, 6, 12],
  .indep [2, 4, 5, 10],
  .indep [2, 4, 5, 12],
  .indep [2, 4, 6, 10],
  .indep [2, 5, 6, 11],
  .indep [2, 5, 6, 12],
  .indep [3, 4, 5, 6],
  .indep [3, 4, 5, 10],
  .indep [3, 4, 6, 9],
  .indep [3, 4, 6, 10],
  .indep [3, 4, 6, 12],
  .indep [3, 5, 6, 10],
  .indep [3, 5, 6, 11],
  .indep [3, 5, 6, 12],
  .indep [3, 5, 6, 13],
  .indep [4, 5, 6, 10],
  .indep [4, 5, 6, 11],
  .indep [4, 5, 6, 12],
  .indep [4, 5, 6, 13],
  .indep [4, 5, 6, 14],
  .minDeg 8 [0, 1, 2, 3, 4, 5, 6, 12, 13, 14, 15],
  .order 0 1 1 0,
  .order 0 1 2 0,
  .order 0 1 3 0,
  .order 0 1 4 0,
  .order 0 1 4 1,
  .order 0 1 5 0,
  .order 0 1 5 1,
  .order 0 1 6 0,
  .order 0 1 6 1,
  .order 0 1 7 0,
  .order 1 2 1 0,
  .order 1 2 2 0,
  .order 1 2 2 1,
  .order 1 2 3 0,
  .order 1 2 4 0
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g0checked3 : g0rows3.all (fun r => r.checked 4131253357632) = true := by decide +kernel

private def g0rows4 : List Row := [
  .order 1 2 4 1,
  .order 1 2 5 0,
  .order 1 2 5 1,
  .order 1 2 6 0,
  .order 1 2 6 1,
  .order 1 2 7 0,
  .order 1 2 7 1,
  .order 2 3 1 0,
  .order 2 3 2 0,
  .order 2 3 2 1,
  .order 2 3 3 0,
  .order 2 3 3 1,
  .order 2 3 4 0,
  .order 2 3 4 1,
  .order 2 3 4 2,
  .order 2 3 4 3,
  .order 2 3 5 0,
  .order 2 3 5 1,
  .order 2 3 5 2,
  .order 2 3 5 3,
  .order 2 3 5 4,
  .order 2 3 6 0,
  .order 2 3 6 1,
  .order 2 3 7 0,
  .order 2 3 7 1,
  .order 3 4 1 0,
  .order 3 4 2 0,
  .order 3 4 2 1,
  .order 3 4 3 0,
  .order 3 4 3 1,
  .order 3 4 4 0,
  .order 3 4 4 1,
  .order 3 4 4 2,
  .order 3 4 4 3,
  .order 3 4 5 0,
  .order 3 4 5 1,
  .order 3 4 5 2,
  .order 3 4 5 3,
  .order 3 4 6 0,
  .order 3 4 6 1,
  .order 3 4 6 5,
  .order 3 4 7 0,
  .order 3 4 7 1,
  .order 4 5 4 0,
  .order 4 5 4 1,
  .order 4 5 4 2,
  .order 4 5 4 3,
  .order 4 5 5 0,
  .order 4 5 5 1,
  .order 4 5 5 2,
  .order 4 5 5 3,
  .order 4 5 5 4,
  .order 4 5 6 1,
  .order 4 5 7 0,
  .order 4 5 7 1,
  .order 4 5 7 4,
  .clique [1, 2, 14, 15, 16],
  .clique [1, 3, 14, 15, 16],
  .clique [2, 3, 14, 15, 16],
  .clique [5, 6, 7, 8, 9],
  .clique [5, 6, 7, 8, 16],
  .clique [5, 6, 7, 15, 16],
  .maxDeg 1 [0, 2, 3, 4, 6, 9, 10, 16],
  .maxDeg 1 [0, 2, 3, 4, 6, 9, 14, 16],
  .maxDeg 1 [0, 2, 3, 4, 6, 13, 14, 16],
  .maxDeg 1 [0, 2, 3, 4, 9, 14, 15, 16],
  .maxDeg 1 [0, 2, 3, 4, 13, 14, 15, 16],
  .maxDeg 1 [0, 2, 3, 5, 6, 12, 13, 14],
  .maxDeg 1 [0, 2, 3, 5, 6, 12, 13, 15],
  .maxDeg 1 [0, 2, 3, 5, 6, 14, 15, 16],
  .maxDeg 1 [0, 2, 3, 5, 9, 10, 12, 13],
  .maxDeg 1 [0, 2, 3, 5, 9, 12, 13, 14],
  .maxDeg 1 [0, 2, 3, 5, 9, 12, 13, 15],
  .maxDeg 1 [0, 2, 3, 5, 9, 12, 14, 15],
  .maxDeg 1 [0, 2, 3, 5, 9, 13, 14, 15],
  .maxDeg 1 [0, 2, 3, 5, 9, 13, 15, 16],
  .maxDeg 1 [0, 2, 3, 5, 9, 14, 15, 16],
  .maxDeg 1 [0, 2, 3, 5, 10, 12, 13, 14],
  .maxDeg 1 [0, 2, 3, 5, 10, 12, 13, 15],
  .maxDeg 1 [0, 2, 3, 5, 10, 13, 14, 15],
  .maxDeg 1 [0, 2, 3, 5, 12, 13, 14, 15],
  .maxDeg 1 [0, 2, 3, 5, 12, 13, 15, 16],
  .maxDeg 1 [0, 2, 3, 5, 12, 14, 15, 16],
  .maxDeg 1 [0, 2, 3, 5, 13, 14, 15, 16],
  .maxDeg 1 [0, 2, 3, 6, 8, 12, 13, 15],
  .maxDeg 1 [0, 2, 3, 6, 9, 10, 12, 13],
  .maxDeg 1 [0, 2, 3, 6, 9, 12, 13, 14],
  .maxDeg 1 [0, 2, 3, 6, 9, 12, 13, 15],
  .maxDeg 1 [0, 2, 3, 6, 9, 12, 14, 15],
  .maxDeg 1 [0, 2, 3, 6, 9, 12, 15, 16],
  .maxDeg 1 [0, 2, 3, 6, 9, 13, 14, 15],
  .maxDeg 1 [0, 2, 3, 6, 10, 12, 13, 14],
  .maxDeg 1 [0, 2, 3, 6, 10, 12, 13, 15],
  .maxDeg 1 [0, 2, 3, 6, 12, 13, 15, 16],
  .maxDeg 1 [0, 2, 3, 6, 12, 14, 15, 16],
  .maxDeg 1 [0, 2, 3, 6, 13, 14, 15, 16],
  .maxDeg 1 [0, 2, 3, 9, 12, 13, 14, 16],
  .maxDeg 1 [0, 2, 3, 9, 12, 13, 15, 16],
  .maxDeg 1 [0, 2, 3, 9, 12, 14, 15, 16],
  .maxDeg 1 [0, 2, 3, 10, 12, 13, 14, 16]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g0checked4 : g0rows4.all (fun r => r.checked 4131253357632) = true := by decide +kernel

private def g0rows5 : List Row := [
  .maxDeg 2 [0, 1, 3, 4, 5, 9, 14, 16],
  .maxDeg 2 [0, 1, 3, 4, 6, 9, 10, 16],
  .maxDeg 2 [0, 1, 3, 4, 6, 9, 14, 16],
  .maxDeg 2 [0, 1, 3, 4, 9, 14, 15, 16],
  .maxDeg 2 [0, 1, 3, 4, 13, 14, 15, 16],
  .maxDeg 2 [0, 1, 3, 5, 8, 9, 10, 14],
  .maxDeg 2 [0, 1, 3, 5, 9, 10, 12, 13],
  .maxDeg 2 [0, 1, 3, 5, 9, 12, 13, 14],
  .maxDeg 2 [0, 1, 3, 5, 9, 12, 13, 15],
  .maxDeg 2 [0, 1, 3, 5, 9, 12, 13, 16],
  .maxDeg 2 [0, 1, 3, 5, 9, 12, 14, 15],
  .maxDeg 2 [0, 1, 3, 5, 9, 13, 14, 15],
  .maxDeg 2 [0, 1, 3, 5, 9, 13, 15, 16],
  .maxDeg 2 [0, 1, 3, 5, 9, 14, 15, 16],
  .maxDeg 2 [0, 1, 3, 5, 10, 12, 13, 14],
  .maxDeg 2 [0, 1, 3, 5, 10, 12, 13, 15],
  .maxDeg 2 [0, 1, 3, 5, 10, 12, 13, 16],
  .maxDeg 2 [0, 1, 3, 5, 10, 13, 14, 15],
  .maxDeg 2 [0, 1, 3, 5, 12, 13, 14, 15],
  .maxDeg 2 [0, 1, 3, 5, 12, 13, 15, 16],
  .maxDeg 2 [0, 1, 3, 5, 12, 14, 15, 16],
  .maxDeg 2 [0, 1, 3, 5, 13, 14, 15, 16],
  .maxDeg 2 [0, 1, 3, 6, 8, 9, 10, 14],
  .maxDeg 2 [0, 1, 3, 6, 9, 10, 12, 13],
  .maxDeg 2 [0, 1, 3, 6, 9, 12, 13, 14],
  .maxDeg 2 [0, 1, 3, 6, 9, 12, 13, 15],
  .maxDeg 2 [0, 1, 3, 6, 9, 12, 14, 15],
  .maxDeg 2 [0, 1, 3, 6, 9, 13, 14, 15],
  .maxDeg 2 [0, 1, 3, 6, 10, 12, 13, 14],
  .maxDeg 2 [0, 1, 3, 6, 10, 12, 13, 15],
  .maxDeg 2 [0, 1, 3, 6, 10, 12, 13, 16],
  .maxDeg 2 [0, 1, 3, 6, 12, 13, 14, 15],
  .maxDeg 2 [0, 1, 3, 6, 12, 13, 14, 16],
  .maxDeg 2 [0, 1, 3, 6, 12, 13, 15, 16],
  .maxDeg 2 [0, 1, 3, 6, 12, 14, 15, 16],
  .maxDeg 2 [0, 1, 3, 8, 9, 10, 14, 16],
  .maxDeg 2 [0, 1, 3, 9, 10, 12, 13, 15],
  .maxDeg 2 [0, 1, 3, 9, 12, 13, 14, 16],
  .maxDeg 2 [0, 1, 3, 9, 12, 13, 15, 16],
  .maxDeg 2 [0, 1, 3, 9, 12, 14, 15, 16],
  .maxDeg 2 [0, 1, 3, 10, 12, 13, 14, 16],
  .maxDeg 2 [0, 1, 3, 10, 12, 13, 15, 16],
  .maxDeg 2 [0, 3, 5, 6, 12, 13, 14, 15],
  .maxDeg 3 [0, 1, 2, 4, 6, 8, 9, 16],
  .maxDeg 3 [0, 1, 2, 4, 6, 8, 14, 16],
  .maxDeg 3 [0, 1, 2, 4, 8, 9, 10, 16],
  .maxDeg 3 [0, 1, 2, 4, 8, 9, 14, 15],
  .maxDeg 3 [0, 1, 2, 4, 8, 9, 14, 16],
  .maxDeg 3 [0, 1, 2, 4, 8, 9, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 8, 13, 14, 15],
  .maxDeg 3 [0, 1, 2, 4, 8, 13, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 8, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 9, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 13, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 5, 6, 9, 14, 15],
  .maxDeg 3 [0, 1, 2, 5, 6, 10, 13, 14],
  .maxDeg 3 [0, 1, 2, 5, 6, 10, 13, 15],
  .maxDeg 3 [0, 1, 2, 5, 6, 13, 14, 15],
  .maxDeg 3 [0, 1, 2, 5, 6, 13, 14, 16],
  .maxDeg 3 [0, 1, 2, 5, 6, 13, 15, 16],
  .maxDeg 3 [0, 1, 2, 5, 6, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 5, 8, 9, 10, 14],
  .maxDeg 3 [0, 1, 2, 5, 9, 10, 13, 14],
  .maxDeg 3 [0, 1, 2, 5, 9, 10, 13, 15],
  .maxDeg 3 [0, 1, 2, 5, 9, 10, 14, 15],
  .maxDeg 3 [0, 1, 2, 5, 9, 12, 13, 15],
  .maxDeg 3 [0, 1, 2, 5, 9, 12, 14, 15],
  .maxDeg 3 [0, 1, 2, 5, 9, 12, 15, 16],
  .maxDeg 3 [0, 1, 2, 5, 9, 13, 14, 15],
  .maxDeg 3 [0, 1, 2, 5, 9, 13, 15, 16],
  .maxDeg 3 [0, 1, 2, 5, 9, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 5, 10, 13, 14, 15],
  .maxDeg 3 [0, 1, 2, 5, 10, 13, 14, 16],
  .maxDeg 3 [0, 1, 2, 5, 10, 13, 15, 16],
  .maxDeg 3 [0, 1, 2, 5, 10, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 5, 12, 13, 14, 15],
  .maxDeg 3 [0, 1, 2, 5, 12, 13, 15, 16],
  .maxDeg 3 [0, 1, 2, 5, 12, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 5, 13, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 6, 8, 9, 10, 14],
  .maxDeg 3 [0, 1, 2, 6, 9, 10, 14, 15],
  .maxDeg 3 [0, 1, 2, 6, 9, 12, 13, 14],
  .maxDeg 3 [0, 1, 2, 6, 9, 12, 14, 15],
  .maxDeg 3 [0, 1, 2, 6, 9, 12, 15, 16],
  .maxDeg 3 [0, 1, 2, 6, 9, 13, 14, 15],
  .maxDeg 3 [0, 1, 2, 6, 9, 13, 15, 16],
  .maxDeg 3 [0, 1, 2, 6, 9, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 6, 10, 12, 13, 14],
  .maxDeg 3 [0, 1, 2, 6, 10, 13, 14, 15],
  .maxDeg 3 [0, 1, 2, 6, 11, 13, 14, 15],
  .maxDeg 3 [0, 1, 2, 6, 12, 13, 14, 15],
  .maxDeg 3 [0, 1, 2, 6, 12, 13, 14, 16],
  .maxDeg 3 [0, 1, 2, 6, 12, 13, 15, 16],
  .maxDeg 3 [0, 1, 2, 6, 12, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 6, 13, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 8, 9, 10, 14, 16],
  .maxDeg 3 [0, 1, 2, 9, 12, 13, 14, 16],
  .maxDeg 3 [0, 1, 2, 10, 12, 13, 14, 16],
  .maxDeg 3 [0, 1, 2, 12, 13, 14, 15, 16],
  .maxDeg 4 [0, 1, 2, 3, 5, 10, 11, 14]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g0checked5 : g0rows5.all (fun r => r.checked 4131253357632) = true := by decide +kernel

private def g0rows6 : List Row := [
  .maxDeg 4 [0, 1, 2, 5, 6, 10, 11, 12],
  .maxDeg 4 [0, 1, 2, 5, 6, 11, 12, 13],
  .maxDeg 4 [0, 1, 2, 5, 6, 11, 12, 14],
  .maxDeg 4 [0, 1, 2, 5, 6, 11, 12, 16],
  .maxDeg 4 [0, 1, 2, 5, 9, 10, 11, 13],
  .maxDeg 4 [0, 1, 2, 5, 9, 10, 11, 14],
  .maxDeg 4 [0, 1, 2, 5, 9, 11, 12, 13],
  .maxDeg 4 [0, 1, 2, 5, 9, 11, 12, 14],
  .maxDeg 4 [0, 1, 2, 5, 9, 11, 12, 15],
  .maxDeg 4 [0, 1, 2, 5, 9, 11, 12, 16],
  .maxDeg 4 [0, 1, 2, 5, 9, 11, 13, 16],
  .maxDeg 4 [0, 1, 2, 5, 9, 11, 14, 16],
  .maxDeg 4 [0, 1, 2, 5, 10, 11, 12, 13],
  .maxDeg 4 [0, 1, 2, 5, 10, 11, 12, 14],
  .maxDeg 4 [0, 1, 2, 5, 10, 11, 12, 15],
  .maxDeg 4 [0, 1, 2, 5, 10, 11, 12, 16],
  .maxDeg 4 [0, 1, 2, 5, 10, 11, 13, 16],
  .maxDeg 4 [0, 1, 2, 5, 10, 11, 14, 16],
  .maxDeg 4 [0, 1, 2, 5, 11, 12, 13, 15],
  .maxDeg 4 [0, 1, 2, 5, 11, 12, 13, 16],
  .maxDeg 4 [0, 1, 2, 5, 11, 12, 14, 15],
  .maxDeg 4 [0, 1, 2, 5, 11, 12, 14, 16],
  .maxDeg 4 [0, 1, 2, 5, 11, 12, 15, 16],
  .maxDeg 4 [0, 1, 2, 6, 8, 10, 11, 14],
  .maxDeg 4 [0, 1, 2, 6, 9, 10, 11, 13],
  .maxDeg 4 [0, 1, 2, 6, 9, 10, 11, 14],
  .maxDeg 4 [0, 1, 2, 6, 9, 11, 12, 13],
  .maxDeg 4 [0, 1, 2, 6, 9, 11, 12, 14],
  .maxDeg 4 [0, 1, 2, 6, 9, 11, 12, 16],
  .maxDeg 4 [0, 1, 2, 6, 9, 11, 14, 16],
  .maxDeg 4 [0, 1, 2, 6, 10, 11, 12, 14],
  .maxDeg 4 [0, 1, 2, 6, 10, 11, 12, 16],
  .maxDeg 4 [0, 1, 2, 6, 10, 11, 13, 14],
  .maxDeg 4 [0, 1, 2, 6, 10, 11, 13, 16],
  .maxDeg 4 [0, 1, 2, 6, 10, 11, 14, 16],
  .maxDeg 4 [0, 1, 2, 6, 11, 12, 13, 16],
  .maxDeg 4 [0, 1, 2, 9, 11, 12, 13, 14],
  .maxDeg 4 [0, 1, 3, 5, 8, 9, 11, 14],
  .maxDeg 4 [0, 1, 3, 5, 8, 10, 11, 14],
  .maxDeg 4 [0, 1, 3, 5, 9, 10, 11, 12],
  .maxDeg 4 [0, 1, 3, 5, 9, 10, 11, 13],
  .maxDeg 4 [0, 1, 3, 5, 9, 10, 11, 14],
  .maxDeg 4 [0, 1, 3, 5, 9, 11, 12, 13],
  .maxDeg 4 [0, 1, 3, 5, 9, 11, 12, 14],
  .maxDeg 4 [0, 1, 3, 5, 9, 11, 12, 16],
  .maxDeg 4 [0, 1, 3, 5, 9, 11, 13, 14],
  .maxDeg 4 [0, 1, 3, 5, 9, 11, 13, 16],
  .maxDeg 4 [0, 1, 3, 5, 9, 11, 14, 16],
  .maxDeg 4 [0, 1, 3, 5, 10, 11, 12, 13],
  .maxDeg 4 [0, 1, 3, 5, 10, 11, 12, 14],
  .maxDeg 4 [0, 1, 3, 5, 10, 11, 12, 16],
  .maxDeg 4 [0, 1, 3, 5, 10, 11, 13, 14],
  .maxDeg 4 [0, 1, 3, 5, 10, 11, 13, 16],
  .maxDeg 4 [0, 1, 3, 5, 10, 11, 14, 16],
  .maxDeg 4 [0, 1, 3, 5, 11, 12, 13, 14],
  .maxDeg 4 [0, 1, 3, 6, 8, 9, 10, 11],
  .maxDeg 4 [0, 1, 3, 6, 8, 9, 11, 14],
  .maxDeg 4 [0, 1, 3, 6, 8, 10, 11, 12],
  .maxDeg 4 [0, 1, 3, 6, 8, 10, 11, 14],
  .maxDeg 4 [0, 1, 3, 6, 8, 11, 14, 16],
  .maxDeg 4 [0, 1, 3, 6, 9, 10, 11, 12],
  .maxDeg 4 [0, 1, 3, 6, 9, 10, 11, 13],
  .maxDeg 4 [0, 1, 3, 6, 9, 10, 11, 14],
  .maxDeg 4 [0, 1, 3, 6, 9, 11, 12, 13],
  .maxDeg 4 [0, 1, 3, 6, 9, 11, 12, 14],
  .maxDeg 4 [0, 1, 3, 6, 9, 11, 12, 16],
  .maxDeg 4 [0, 1, 3, 6, 9, 11, 13, 16],
  .maxDeg 4 [0, 1, 3, 6, 9, 11, 14, 16],
  .maxDeg 4 [0, 1, 3, 6, 10, 11, 12, 13],
  .maxDeg 4 [0, 1, 3, 6, 10, 11, 12, 14],
  .maxDeg 4 [0, 1, 3, 6, 10, 11, 12, 16],
  .maxDeg 4 [0, 1, 3, 6, 10, 11, 13, 14],
  .maxDeg 4 [0, 1, 3, 6, 10, 11, 13, 16],
  .maxDeg 4 [0, 1, 3, 6, 10, 11, 14, 16],
  .maxDeg 4 [0, 1, 3, 6, 11, 12, 13, 15],
  .maxDeg 4 [0, 1, 3, 6, 11, 12, 13, 16],
  .maxDeg 4 [0, 1, 3, 8, 9, 11, 14, 15],
  .maxDeg 4 [0, 1, 3, 8, 9, 11, 14, 16],
  .maxDeg 4 [0, 1, 3, 8, 10, 11, 14, 16],
  .maxDeg 4 [0, 1, 3, 8, 11, 14, 15, 16],
  .maxDeg 4 [0, 1, 5, 6, 9, 11, 12, 13],
  .maxDeg 4 [0, 1, 5, 6, 11, 12, 13, 16],
  .maxDeg 4 [0, 1, 5, 9, 11, 12, 13, 16],
  .maxDeg 4 [0, 1, 6, 9, 11, 12, 13, 16],
  .maxDeg 4 [0, 2, 3, 5, 6, 11, 12, 15],
  .maxDeg 4 [0, 2, 3, 5, 6, 11, 13, 15],
  .maxDeg 4 [0, 2, 3, 5, 6, 11, 14, 15],
  .maxDeg 4 [0, 2, 3, 5, 8, 9, 11, 14],
  .maxDeg 4 [0, 2, 3, 5, 8, 9, 11, 16],
  .maxDeg 4 [0, 2, 3, 5, 8, 10, 11, 14],
  .maxDeg 4 [0, 2, 3, 5, 8, 11, 14, 16],
  .maxDeg 4 [0, 2, 3, 5, 9, 10, 11, 12],
  .maxDeg 4 [0, 2, 3, 5, 9, 10, 11, 13],
  .maxDeg 4 [0, 2, 3, 5, 9, 10, 11, 14],
  .maxDeg 4 [0, 2, 3, 5, 9, 11, 12, 13],
  .maxDeg 4 [0, 2, 3, 5, 9, 11, 12, 14],
  .maxDeg 4 [0, 2, 3, 5, 9, 11, 12, 16],
  .maxDeg 4 [0, 2, 3, 5, 9, 11, 13, 14],
  .maxDeg 4 [0, 2, 3, 5, 9, 11, 13, 16],
  .maxDeg 4 [0, 2, 3, 5, 9, 11, 14, 16]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g0checked6 : g0rows6.all (fun r => r.checked 4131253357632) = true := by decide +kernel

private def g0rows7 : List Row := [
  .maxDeg 4 [0, 2, 3, 5, 10, 11, 12, 13],
  .maxDeg 4 [0, 2, 3, 5, 10, 11, 12, 14],
  .maxDeg 4 [0, 2, 3, 5, 10, 11, 12, 16],
  .maxDeg 4 [0, 2, 3, 5, 10, 11, 13, 14],
  .maxDeg 4 [0, 2, 3, 5, 10, 11, 13, 16],
  .maxDeg 4 [0, 2, 3, 5, 10, 11, 14, 16],
  .maxDeg 4 [0, 2, 3, 5, 11, 12, 13, 15],
  .maxDeg 4 [0, 2, 3, 5, 11, 13, 14, 16],
  .maxDeg 4 [0, 2, 3, 6, 8, 10, 11, 14],
  .maxDeg 4 [0, 2, 3, 6, 8, 11, 14, 16],
  .maxDeg 4 [0, 2, 3, 6, 9, 10, 11, 12],
  .maxDeg 4 [0, 2, 3, 6, 9, 10, 11, 13],
  .maxDeg 4 [0, 2, 3, 6, 9, 10, 11, 14],
  .maxDeg 4 [0, 2, 3, 6, 9, 11, 12, 13],
  .maxDeg 4 [0, 2, 3, 6, 9, 11, 12, 14],
  .maxDeg 4 [0, 2, 3, 6, 9, 11, 12, 16],
  .maxDeg 4 [0, 2, 3, 6, 9, 11, 13, 16],
  .maxDeg 4 [0, 2, 3, 6, 9, 11, 14, 16],
  .maxDeg 4 [0, 2, 3, 6, 10, 11, 12, 13],
  .maxDeg 4 [0, 2, 3, 6, 10, 11, 12, 14],
  .maxDeg 4 [0, 2, 3, 6, 10, 11, 12, 16],
  .maxDeg 4 [0, 2, 3, 6, 10, 11, 13, 14],
  .maxDeg 4 [0, 2, 3, 6, 10, 11, 13, 16],
  .maxDeg 4 [0, 2, 3, 6, 10, 11, 14, 16],
  .maxDeg 4 [0, 2, 3, 6, 11, 12, 13, 15],
  .maxDeg 4 [0, 2, 3, 6, 11, 12, 13, 16],
  .maxDeg 4 [0, 2, 3, 8, 9, 11, 14, 16],
  .maxDeg 4 [0, 2, 3, 8, 9, 11, 15, 16],
  .maxDeg 4 [0, 2, 3, 8, 10, 11, 14, 16],
  .maxDeg 4 [0, 2, 3, 8, 10, 11, 15, 16],
  .maxDeg 4 [0, 2, 3, 9, 10, 11, 13, 16],
  .maxDeg 4 [0, 2, 3, 9, 10, 11, 14, 16],
  .maxDeg 4 [0, 2, 3, 10, 11, 13, 14, 16],
  .maxDeg 4 [0, 2, 5, 9, 11, 12, 13, 16],
  .maxDeg 4 [0, 2, 6, 9, 11, 12, 13, 16],
  .maxDeg 4 [0, 3, 5, 9, 11, 12, 13, 16],
  .maxDeg 4 [0, 3, 6, 9, 11, 12, 13, 16],
  .maxDeg 5 [0, 1, 2, 3, 6, 7, 8, 10],
  .maxDeg 5 [0, 1, 2, 3, 6, 7, 8, 15],
  .maxDeg 5 [0, 1, 2, 3, 7, 8, 10, 16],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 8, 9],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 8, 14],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 8, 15],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 9, 14],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 9, 15],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 9, 16],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 10, 15],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 14, 15],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 14, 16],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 15, 16],
  .maxDeg 5 [0, 1, 2, 4, 7, 8, 9, 15],
  .maxDeg 5 [0, 1, 2, 6, 7, 8, 9, 10],
  .maxDeg 5 [0, 1, 2, 6, 7, 8, 9, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 8, 10, 14],
  .maxDeg 5 [0, 1, 2, 6, 7, 8, 10, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 8, 15, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 9, 14, 15],
  .maxDeg 5 [0, 1, 2, 6, 7, 9, 15, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 10, 14, 15],
  .maxDeg 5 [0, 1, 2, 6, 7, 10, 15, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 12, 14, 15],
  .maxDeg 5 [0, 1, 2, 6, 7, 14, 15, 16],
  .maxDeg 5 [0, 1, 2, 7, 8, 9, 14, 16],
  .maxDeg 5 [0, 1, 3, 4, 6, 7, 8, 9],
  .maxDeg 5 [0, 1, 3, 4, 6, 7, 8, 14],
  .maxDeg 5 [0, 1, 3, 4, 6, 7, 8, 15],
  .maxDeg 5 [0, 1, 3, 4, 6, 7, 8, 16],
  .maxDeg 5 [0, 1, 3, 4, 7, 8, 9, 15],
  .maxDeg 5 [0, 1, 3, 4, 7, 8, 10, 15],
  .maxDeg 5 [0, 1, 3, 4, 7, 8, 13, 15],
  .maxDeg 5 [0, 1, 3, 4, 7, 8, 14, 15],
  .maxDeg 5 [0, 1, 3, 4, 7, 8, 15, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 8, 9, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 8, 10, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 8, 14, 15],
  .maxDeg 5 [0, 1, 3, 6, 7, 8, 14, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 8, 15, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 9, 14, 15],
  .maxDeg 5 [0, 1, 3, 6, 7, 9, 15, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 10, 14, 15],
  .maxDeg 5 [0, 1, 3, 6, 7, 10, 14, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 10, 15, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 14, 15, 16],
  .maxDeg 5 [0, 1, 3, 7, 9, 10, 14, 16],
  .maxDeg 5 [0, 1, 3, 7, 9, 14, 15, 16],
  .maxDeg 5 [0, 1, 6, 7, 8, 9, 14, 16],
  .maxDeg 5 [0, 1, 6, 7, 8, 10, 14, 16],
  .maxDeg 5 [0, 2, 3, 4, 6, 7, 8, 9],
  .maxDeg 5 [0, 2, 3, 4, 6, 7, 8, 14],
  .maxDeg 5 [0, 2, 3, 4, 6, 7, 8, 15],
  .maxDeg 5 [0, 2, 3, 4, 6, 7, 8, 16],
  .maxDeg 5 [0, 2, 3, 4, 7, 8, 9, 15],
  .maxDeg 5 [0, 2, 3, 4, 7, 8, 10, 15],
  .maxDeg 5 [0, 2, 3, 4, 7, 8, 13, 15],
  .maxDeg 5 [0, 2, 3, 4, 7, 8, 14, 15],
  .maxDeg 5 [0, 2, 3, 4, 7, 8, 15, 16],
  .maxDeg 5 [0, 2, 3, 6, 7, 8, 9, 14],
  .maxDeg 5 [0, 2, 3, 6, 7, 8, 9, 15],
  .maxDeg 5 [0, 2, 3, 6, 7, 8, 9, 16],
  .maxDeg 5 [0, 2, 3, 6, 7, 8, 10, 16]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g0checked7 : g0rows7.all (fun r => r.checked 4131253357632) = true := by decide +kernel

private def g0rows8 : List Row := [
  .maxDeg 5 [0, 2, 3, 6, 7, 8, 14, 15],
  .maxDeg 5 [0, 2, 3, 6, 7, 8, 14, 16],
  .maxDeg 5 [0, 2, 3, 6, 7, 8, 15, 16],
  .maxDeg 5 [0, 2, 3, 6, 7, 9, 10, 15],
  .maxDeg 5 [0, 2, 3, 6, 7, 9, 14, 16],
  .maxDeg 5 [0, 2, 3, 6, 7, 9, 15, 16],
  .maxDeg 5 [0, 2, 3, 6, 7, 10, 14, 15],
  .maxDeg 5 [0, 2, 3, 6, 7, 10, 15, 16],
  .maxDeg 5 [0, 2, 3, 6, 7, 14, 15, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 8, 9, 14],
  .maxDeg 5 [0, 2, 4, 6, 7, 8, 9, 16],
  .maxDeg 5 [0, 2, 6, 7, 8, 9, 14, 16],
  .maxDeg 5 [0, 2, 6, 7, 8, 10, 14, 16],
  .maxDeg 5 [0, 2, 6, 7, 9, 10, 14, 16],
  .maxDeg 5 [0, 3, 4, 6, 7, 8, 9, 15],
  .maxDeg 5 [0, 3, 4, 6, 7, 8, 14, 15],
  .maxDeg 5 [0, 3, 4, 6, 7, 8, 15, 16],
  .maxDeg 5 [0, 3, 4, 7, 8, 9, 15, 16],
  .maxDeg 5 [0, 3, 4, 7, 8, 13, 15, 16],
  .maxDeg 6 [0, 1, 2, 3, 5, 7, 8, 10],
  .maxDeg 6 [0, 1, 2, 3, 5, 7, 8, 15],
  .maxDeg 6 [0, 1, 2, 3, 5, 8, 9, 16],
  .maxDeg 6 [0, 1, 2, 4, 5, 7, 8, 9],
  .maxDeg 6 [0, 1, 2, 4, 5, 7, 8, 10],
  .maxDeg 6 [0, 1, 2, 4, 5, 7, 8, 13],
  .maxDeg 6 [0, 1, 2, 4, 5, 7, 8, 14],
  .maxDeg 6 [0, 1, 2, 5, 7, 8, 9, 16],
  .maxDeg 6 [0, 1, 2, 5, 7, 8, 10, 14],
  .maxDeg 6 [0, 1, 2, 5, 7, 8, 10, 16],
  .maxDeg 6 [0, 1, 2, 5, 7, 8, 15, 16],
  .maxDeg 6 [0, 1, 2, 5, 7, 9, 10, 16],
  .maxDeg 6 [0, 1, 3, 4, 5, 7, 8, 9],
  .maxDeg 6 [0, 1, 3, 4, 5, 7, 8, 13],
  .maxDeg 6 [0, 1, 3, 4, 5, 7, 8, 14],
  .maxDeg 6 [0, 1, 3, 4, 5, 7, 8, 15],
  .maxDeg 6 [0, 1, 3, 4, 5, 7, 8, 16],
  .maxDeg 6 [0, 1, 3, 4, 5, 7, 14, 16],
  .maxDeg 6 [0, 1, 3, 4, 7, 8, 9, 15],
  .maxDeg 6 [0, 1, 3, 5, 7, 8, 10, 13],
  .maxDeg 6 [0, 1, 3, 5, 7, 8, 10, 14],
  .maxDeg 6 [0, 1, 3, 5, 7, 8, 10, 16],
  .maxDeg 6 [0, 1, 3, 5, 7, 8, 15, 16],
  .maxDeg 6 [0, 1, 3, 5, 7, 10, 14, 16],
  .maxDeg 6 [0, 1, 3, 5, 7, 14, 15, 16],
  .maxDeg 6 [0, 1, 3, 7, 8, 9, 10, 16],
  .maxDeg 6 [0, 1, 3, 7, 8, 9, 14, 16],
  .maxDeg 6 [0, 1, 3, 7, 8, 9, 15, 16],
  .maxDeg 6 [0, 1, 3, 7, 8, 14, 15, 16],
  .maxDeg 6 [0, 1, 4, 5, 7, 8, 9, 15],
  .maxDeg 6 [0, 1, 4, 5, 7, 8, 14, 15],
  .maxDeg 6 [0, 1, 4, 5, 7, 8, 15, 16],
  .maxDeg 6 [0, 1, 4, 7, 8, 9, 15, 16],
  .maxDeg 6 [0, 1, 5, 7, 8, 9, 15, 16],
  .maxDeg 6 [0, 1, 5, 7, 8, 10, 14, 16],
  .maxDeg 6 [0, 1, 5, 7, 8, 14, 15, 16],
  .maxDeg 6 [0, 2, 3, 4, 5, 7, 8, 9],
  .maxDeg 6 [0, 2, 3, 4, 5, 7, 8, 13],
  .maxDeg 6 [0, 2, 3, 4, 5, 7, 8, 14],
  .maxDeg 6 [0, 2, 3, 4, 7, 8, 9, 15],
  .maxDeg 6 [0, 2, 3, 5, 7, 8, 9, 14],
  .maxDeg 6 [0, 2, 3, 5, 7, 8, 9, 16],
  .maxDeg 6 [0, 2, 3, 5, 7, 8, 10, 13],
  .maxDeg 6 [0, 2, 3, 5, 7, 8, 10, 14],
  .maxDeg 6 [0, 2, 3, 5, 7, 8, 10, 16],
  .maxDeg 6 [0, 2, 3, 5, 7, 8, 15, 16],
  .maxDeg 6 [0, 2, 3, 7, 8, 9, 10, 16],
  .maxDeg 6 [0, 2, 3, 7, 8, 9, 14, 16],
  .maxDeg 6 [0, 2, 3, 7, 8, 9, 15, 16],
  .maxDeg 6 [0, 2, 3, 7, 8, 10, 14, 16],
  .maxDeg 6 [0, 2, 3, 7, 8, 14, 15, 16],
  .maxDeg 6 [0, 2, 5, 7, 8, 14, 15, 16],
  .maxDeg 6 [0, 3, 4, 7, 8, 9, 15, 16]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g0checked8 : g0rows8.all (fun r => r.checked 4131253357632) = true := by decide +kernel

private def g0rows : List Row := List.flatten [g0rows0, g0rows1, g0rows2, g0rows3, g0rows4, g0rows5, g0rows6, g0rows7, g0rows8]
private theorem g0checked : g0rows.all (fun r => r.checked 4131253357632) = true := by
  simp only [g0rows,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,g0checked0,g0checked1,g0checked2,g0checked3,g0checked4,g0checked5,g0checked6,g0checked7,g0checked8,Bool.and_self]

private def g0stream0 : List Nat := [
  0x1833797a2e4e22d94dc3400100452d8df388b95357e0030d5f9695bc200a70f4d9200f041118b26a938484576a1af5a400069af6bc006999a381792df10169a8069af6a8006a1aa6a000394bc5371000056155a4069ac69800691a669000160596681a6b19a0003d614de5fd384845713051c3d7a2cce22e4b65370f000494501a6ab0f0018537c3b12cb261d815e588534e5388494501a5fd7f000bc2e4494501a5fd8800058134532f0e55358700042621866140061d851080011c48108e20f5384859965c3d0003b4a03d38055649940f400169aa5fc0005c180657206400c417a5ed7f12c000f4422cb0f5343d0003b2d847120424a0b712d790ec000ef105e8b714c3b0004b6017cc400004c150596e5f8005e5775e4005f97a5e8000f4472e70f000591630f681284a0000601a65b0f0002609d73c3800088245bf0d,
  0xed6d0ec000501505972058000ec4b2c81261c1a0b8320e0392b4ae1a98962c536043b000445e58b0005a140566858939d4d2f8754c8af4bd481a0623d0ca539890006f1e9322bd2f52068188f332d4e6240061ce3534ba0bc305d187000330d17461c003854d2e011049720480061528628535d400420ee2b4ae1a90b1f53202c0f5b16d0010a0d8375d0ee000350e0392b5402c13d489481a86a000721c575314002e90a0b44d000c63bd4e11000124440fcc53b8df2d8b25383f0016d5cc20091990f5201204d4a0df389866084b0ecb92c94d0f40061181618006158b625280004d14d862cf0d134000fc44124b637cb26998760979c430f168480003d118410f0b26a814054165c83d001994d8480f5280519264c3d00138484571444c2cd99c3d20119af6a19900197c35866640065d9965c00125af6a30f0018a61986,
  0x1645a4313d001380e8b62c920c3c52138fd34d4f0e800189150003a4a1811443a0001f08c29049850fcdf5143e2d8b2480120003f125150fc00348fc4814f4800069da54dc00069ae6b43b0003b51985458524a0de420b62c812048005e97c6012800052604520001a06d166d1b84580068da1458004a1856318a188005d4df12cee0ecb62c862420120ec000681b4598b169a14a46261c2e0c8380e4ad2b98931462001154a46261d162b916001b56c929001870b8320d4380e4ad458f431537458005b5322bd484bd1a1ad160007a1d4e42ed4d3d00014d813b800500b04f548184673590053cc5000ee420350e0392b4ae42cc5459711f4784c929188af62c5360462001484bc68188f432d4e188005d1400c8b04f54819c61400d753d7100169459405c47d5b4af4bd1a5206b4580045d2c1616d0000c03d6a5a4005a520,
  0x51820090294d909044451017e2c81100011069a20440067c1105418614de384484a17d5ec110013807c230a546458130fd85378e114908634fd4a1212c8b65e54f5355d2d8006418e0fc0004d8d45586608130003c0f93807c230a43f519453481c6e83e0003e10c493481c6e83e001b66d0d2000436a5ab10c00069b010c005c70f5183e10c20090b637cb24803e0003a1683c5c43c0003a0f1a4069ac0e8001243c6c9b90f000071b30f0000ed371243a6d5bb0e8006dc1c0e80007c23480190030e058190e83c0f441661940580065d95104000f5926583d0019764c3d00047118410f145080240a4d22c8fc0f50c4e17113857380b753c3c001a86bd7100057150e038000669aa4313d6a1af43000454125ccde0f4200903a424e21212812d814e0510e8002d8b22e54d120000e84b2d8b2480491213dc3da4069ac0e800,
  0x2aa254312744d4e280a43e50c002438e50a4f0b05b21f89911574008f63b43d0a2aa233810d000ae9063c4290f0dd0d3f0005a150590b65b8fc43d0c8f23b42d0a8a623380b60010c428374350b8a6255b1132c23a4f10c002428e13c2c16c882274450d000ae42c6a1c87d4316c0080b3310c0000503ccc430009063d8e63f42d0a0dd3c2c16c5000202c721f4cc3f0002d8b24390c3f10a0b8320e0398fe408ecc51c87d4340503ccc2d80050941be90d0011c43c8c24905430002aa2c8c22f0691d3811327ca441cfc000ac8f911380002ba4190a388f10a0dd3c2c142506f92d8003810e2d8b28f50d43e1b2c8002ba4190a3c4350f8761a44ce0000b24361b8721943d1390cb6002378fe4043e1e861112c8006381345508378e15e9782c4b82d54d054002d811458541385763d1542182378e14a1782c4b82d54d04400,
  0x13d5b1255c80044d3d29d6c39d4a5ac8c5ac002088e470ce54d6c0014a204db53d677b5f47e164926553a96b001413b4b093d3c590002288b5293d000e84310e2189236d0553d130014a4708754cce4380023c905290c000e01a8ba3982c1a8000b8320e0392b8ad2f8e41bc6a3146a000e22e41d380004f41f08c291c87d2d82e0c8380e4ae2b50b390781a8c51f400428e60c4b60004d0b8320e0392b8ad42cbe1c86a314720010c2d8b253d1358d501f50e2ba4190a388f10a0dd3c2c142507091f400381644287d1f4004710f2189236d13002338be2c8c0100681b3811d44c99290dc380000b8320d4380e4ad8de408fcc543c781f56b8b51a2bcf5025425070b1f400445138a96b000ae906428f10a43caa8bd135900005c1b5b8fc42d0d4310a8de408fd0f576288916c5acb043000445138855d000350dc145750f,
  0x1585a140150401405c1a06da1108de4a44b2c4b54307d1a94d5acbf4394a204844152553d6358042000824390e0010c2348c5290c0001d08cbc5ac005acba0c1802f8a6295d37396061541310b09e93c58000a0275305850017c0401405cb52c541014b04f27d9e4c4581d5600008da8300c0e9fe774f160510a5c20d85f0005d02e0c8380e4bb5ad13aa941520b05ac009ecaea16815113e507075d0002f913504c50240f1d46f3d56b00276a0a7e121cd758c144c00220853e11c55d0e0010c21d0e4950c00087248f8470ce53887001055294f218db438001a90e44d3d5b14a2048c36d4f59d72398345ace25ce4b9453e504b01a8000c834391fa7c1f65cd413b4b09313c5cc002b2523a973001720c83939d7338a4a9413e504b05c8007e5ef41900be2f750248950ea5cc00936534f9412c172001723a10c439252490e,
  0x17060421f5380e8180003e1f4420003c51843348490f8000f8111086a1f575420b6634136184b05579044001604f155825e978378e12e0b12d54d2d8000fd8f6447d00010050170681b5d4de12cb13b8b55e50c1f54a1a858581091c8e23801d090c645d531a800534b9074203bd1755c72001a04a46a4241f08c291c8c63bd503a0b64f4ad449410306a0006a534bf5ac81211054954f58d87c4113504052c13e5d0bd0c8380e67b9f0c55130a1a800295d52ecc49f574001132e8305f1d42f9130017444cbe44c0061541014b04fa789e67a2f4be310a661c002b6809fe752f4be299ce305850007d6145858109534b9074203bd1755c7d00180681094a41f08c291c8c63bd50614005350e2fd800007d16160389093801d090c645d531f40007c230a44445d60001a03a1294f4822386a3391c4254e08c293bc7d00059,
  0xf400060460703b4dda4060000683b6b03b0017110c1c0001c0f4176799c06000058110601c0f4176799c0580065c4164c3d0001c05d9d66c1c0003d65198070000f04611d450a53810d71060000441e0882609c181a115070e20f8571504e169824a0b345978378b52e5085341100062518e21605513d824a0b32e4150f8000f83c0681c519ab6f1ba07000189380f0e204c100501a06cee3784b2c5792d4b94331005449165a143d3d109505a0f82109136d4f5bab7aeab9ae2bb52cf9278a01a10a0c8f37a1e73d468000310de223cd48444681a00058c971a891109055b94f10800528ce21497000f81a96853d6eb8ee232897428320e4f35205d1a8000c4373cd48174970009726d261f400530cf3e8951a8000b42e42849002ceb36cfb32d033c3a32ccc70842001c3710ca0e8003bcc6540150018d04d864a0155e413,
  0x33ce10014f49492438972ee739c4c3301d82e0000608423c912282e0c01f0841406d3604562414972ee749c6735113c506eb24400765dd300c32ac97000c9470a520c85320bb1fa749c673355444f141bac680002f0e0ba1880007c233f4d3318ef54855000180802409c295f85400018084250a02a5f8250001812108188541a1824a0de385795e0b82d4b1534480001813051314554a0de385782e0b52c54d150000609763c48000183144138868120544a041000181251f0001804d150001844d11000184350d000180fc3f000181210f000184810a0001814909000c531400060536045300018134df000181a1811a00006062314000617f2d800061882cc000619125c000618d1a800061841a000061831540006182150000618113c000611f138000610b11c000610a118000610910c00060df10400060de0f800060b5,
  0x588004b8e919469489500000100c045954b0008422125210002087f4951c554e1000832191c354000cc3838cb8000e23f4ef534b9188683854e54891354a5749d5730bb2e0dc304a428d1d1a00036d0852cbb3547c1f94c30c020111b354000280d46d4c001d172cc052c002409247108000c3300ab3000031c2d0b830384ce514db42092521e5788c3300ab3840033cdc705480014f23d2025cab2ecc830c7e1ec0201523514004b8c017c63489200008f2492523c00294bb3210877dde768cf2e12e306e1a615c38400a58ab310b80015a55c68548910b4e12e11caa6a7a9aa44751a8460f46c68000a5749d52ee739d0c43840036c902e0bb72dd1300c32acb8002739c4c3301ca2e000350ba0e491000c70b42e0c068244b8420a536c9238468000c82ecd51f90800088384c04f0631811a384002ae729c4c3510bb705e5,
  0x4a0b12d5a26c4330d8373fc4951cfe3c0d431d520cc000dc3911837000360e0460d8000c432118ff0014e5496e1a00015025518551a01d2e4d33194d2e1740ccf03c8a75a1fd8020453cf91f0ed3a8ab0cc00288a44987c00152539750c8340cdf87d1f7418e43fc7c1f94c3b4a428d1d0cc00415080ccec021f37ad33390e991433000310ccab3a5ee7b106390ffbda4654033001625d574539782308e7e1f722906390ff4947c1faf0bd54c5057400105249783b0ab3a5ee7b106391c191a6c4d578001f57cdeb418e43a5c19166b4d578000fe38c395d4003c16829d052497182a073b0e92ad74001063e5c15c4003c4e43fc7e5a0005494f3c08f0c4320d1624948a5a1502acec025ff504e49616200168559413b0095a0002ae463a4e47f1680008e589503a5fc7ece43b246588002ac2508cec7fe01390f99626b70544,
  0x1600095e5a088e9391fc088000a0583e1621cdff80d653e6c50a0003c4e41cec31f965360091cc0029e04801653c4f9b105800014068ab4b8223e2c1b08f13e6030a000809fd810e43aa6c0880007822098b93894d07800060fe3fc3647cf031c4c07822098270a14e2cce2460150d4580596e431104650b350731fa44544a909c008ba318ad12440ab44000060584650b350731f9522a403038d8160005a4d8008045a8a9000a94705851c8f495128d51d499c1160008ba325a91dac547000ab1612e23eaf4411d8d058000184650b1f87915d693510235000580433f800018085a8d40000a034ab4baafab91d46e321600001c0e40857001e6402fcbed265109c144006c44c1502551851154fd3bce2534b907917485591300007422318d345d2155451000360dcff47d473f8f031cd45484c0005a45838000181445815c4c,
  0x25c6300003034cd4d5e2a64c01b400a1a985113c4d49b18cc118c000054d2e0e2074c654d4e3c1670c86d390a7414f8249713b20a004001b4733c4a7414925c4ec8286d002c6b0ec14d12e9ac73000f229cf11f8284cd659b66a81a0b3a86d000b938062074723bd4e004c72eca53386d58d0c25c010006d4c804b62dc30d2f4d6971b400b6edd570cf7946d00073320741b4285700101502004001f8790a15c00405408730000803d020a00008872534622e41d3bd4e31c2d0b8300a0ab4b8730590c56286480bb2942200073564a53392023c73000c82eed9a61351cc000a1591cca53388f514c336de552028000bb3207e1ec025700b03d231cc000080548c020000403cd816000059630a14533828000a577dde308c4a1c28000e2380b8074c654d4e3c14b0c8280590c088583c4e496e584d52eb22c74cc22001ff29cec,
  0x1b52b3f4690d4392b96d1c8165c15408800aceb04d11d270a3418720006853c6d000483a12d2048e36c6a000624ac352b92c2f8f41b8e418c281a46a430bf2208141463002b3abab207c230982a4d11e46896270a3834b4375071a06a0011c4b490225051a400060630a8125bd5818c00548482fd2d212b3ab91d46a0d18c003550836c48000180cc381204408024c3444000480756b3195312000388ef55c4800072394e00742454cc61100009c220e00007c230a4440cc000606a60d2a378104a020090b5c4027001605d92a4a45408800060480401405c1a06c38315a20f833605285e4b12d44c4a427150250796045c22004ab18c72388e0075533180100063534e22e01d3194e3c1670c8344b869390a7414f8249713a60718c0096a6c5113c4d4a11a4ea1a400380622e41d3bd4e31c2e0c12e18cbb294ce1b6da58d0c,
  0x5b12555141059722c2f138d3c5ce4b3000022d3d55941024b04fa4a9324b38ced390a82d0001b54f3c0ef812003e4ed1f0ab000d5248e826c00120e8248db22d6c25c001fc8147092000725ac74120ef1b491000bf3a0811fd1c1c8000614d2f16b0a8193bc7b1d0bf600724151c1fc190006d0982934c482fd8061d585696f1ec000741f394ef534731d0bf600724151c1fc7900108414892311c1d0007202f0bc001b462120d12fd800bcba244350e4635615a5c073000180401405c01504c52c0ee5dcd64f9cd9ecbe18c00755d2310dc290a34742f000c60741f084ef3954d188c70b8300bc631c8bf4208c4142100081439051c800470c91fc85414630002d0bc7218c165c1580bc00569364e06318c002fcce1208f53c720010e354a5504c82ec052c07e4f27d311e377cd718c000883807c230a42a318ef18d4d1a8b8,
  0x2fc88205050080006421074c634d4e54d550888f3e08923525064000741f3881d000bf3801f318d353955210f8384220015753422084262e6849b8ba4e4300840007c104e15b9c26f23cbb2e8f8295c7234db09800081804ed5b088003181f4e15b0808f3e0c920021001802fd252107f3e0200012a07cc634d55008b84acae3912c1e86e4e8be9a65e9a12db06c64c4190014d07c260a42a04014068c568121188114ac4a2b8c62f8d34b0751c53a00a95a50c430dc9008004a1790784408811080240ac54428110002145c79064912e097044742ac6d53cf223c11000e8344ab3ec25044f03bd670c83429d564e4f1391411f8092c101592080440030023044110016c22cd1000114f55650538024b03453e0c8399364e400e43b6090440038c3429df839164344000611c49554504110300fa9ea946d1d83811000e53f4b4,
  0x980075dd035829000f847133ab2ab2140403d30504262cd350be8d2f4260028aa328b2e8c42edd70980026c722e01d3a01936c110994f551410240fbc8b0bcef15953e41829405f119c5b398ca0b811001fa7c9000a4000454f551410240fbcd3359506ab51d4d09c098002388b4701900125229330200b03caf50530044e498a5f4d4ed7009d49011000180184b2d810378b129ce30d4399851a3b4641ae054001100260978ed38ca801800061a0045813b84a6c57b094545181900806121081d0d553c8f494ce224683e00200006535802fd3b2490556958080060001d34cc6098e02fc923b006020292b8ba38c2c01800390bb1b86c46c29001564e13b344ec0180808a5638d390d026000e44e87a1e11b088004a81f34c022e12b2b8e44b0771e86e4e8be552680892d3b08e22925008000180948c220014d0094f1d069,
  0x2c2f34f8480d40c00156504092c02f4f835121c04749e28ced0bc005110627c9c474480024a9324b38ced390a80d400ba54f1a014499252d1442889c3e42f000722fc62438924142f120204955a504050300f2c05e4f8350e4b32945b2f9df9f4c403000b7ede3351d3311b6f85e000350b4a5468be3305e1f8d716c000e67a310390014f561412c3054f8dc0e5442649647448002799e0bb2e8a60e4000602f080731ed880bc0053d5861d412cf030bc635842f00108354481d14f23d25338891a0f80a800044165bc26535543a09b064db044001c8bf5602924905098000454d2fc620a492099050a941560844ccf8010af4c0350ac2d2cd1a2945e2f8cba3ae04d411000ca2f45e0d51a0d400a2a8ca2cba310c22982b0000503d5c0a800220854702900026414622114f56141c10b0c17034f8dc0a4d71786173d1a2e835,
  0x50170140903cc5595330fad553ad7b48cc3343a0f8000607f20881529254cc040200f2bd414c154018615fa61988e3390a7184004d4ed70094368610000697ceb018002fc113805b3a0ae204e42f9331bc040200f2bd404c29e310ed0ac11000e32e82c16c00299bd2f4e42b82b0001116850114620596b0782852933208042bcf84c14e0ad6343c61311df76cca044000bc880a0000445a1404516d6b07888209333e0040200b2bd4eb513033c280ad0f4d4610440057c28b92ea4914225828000285090424c28002fdbd02848d401d8280001816850114105056b2c4b50bc1e4cc04020af4c02b43c613113516c7d5605b0028ea34bb2e8a51840031135700944105b00081211055602f000050240f57133a7ec0210f74d15524ca0370110002a0440c0596e0994d25d54030000314d25ce826c190bcce2292553d5450409,
  0x780c0110c014902348700800014db018892312533955014004154f23cce3e14e018002188320125414f856405000040154d54c1d3a0085b1250195456d63010002287f33808000181685614059050172dd41058de024b04f835c400693e4e390e629c060003c115443b4e2075c02542434006000bf018e03a05b1fc81208ae4954a2f95b50405024b04fa9d3b4c40ac0500157438200195856d67018000605a1585011410050175056b0583d378b10140903cb04f839c40069f27d2e8c22940600144311c0254f70180006011534b8074e81840b0f88e4ccce0100803caf539300197e160ed4d4a1276bd2512659cda53c0400261988e3390a71600036d544953d22933338082bd4eaf5303e4064d49c281260f8000583e23933338040200b03d4eaf5663e4585089c24d263694f02c00c1b0cba94048c581c058000db50d41,
  0x488ea1942b0000a0380b030111214f495241f008270683e41b001c028d1d04400414e8534625acbf044035615a0800300003494200901b2cd44a0a832e8be29403001c00511da82a1532162a91a09000616759fe809f8141793f2f8ba0b4a6468c11801b0014f00cb344414510da2649647403001c033d1d260140027e9fe7500c0e2e8bb4f8a6c08da00c0004407034f647014560170691e4d4a3258da3346d044001f5c036926b9ee5b992385e164881a0028fa4690168502b0624b8ba2f9bf0b430299223045f05c0002cb30300f4f9306fc140002f2100b2cd4f0300f4f9bfc0b014b8da3602e791d6328110029ba68ba2eca503c00511357000c000ac2b53e4b9bf02c004a17b5f409000040fd1531406000180401405cb5315286057b12804000180083f314130080006010050170681b3140268516149b51404b09454,
  0x1c96b3f4ef5681f001b21502545c0a0596f09954534971a80a0001f26cb8074e81c8d90acc655831394350291c496a7aa54c4760e0280001c0e3c0a7390f1926551f93e51102ba035002509442338cef5cc3100018534071896b2fc2b3bc9240d5a07d7e0c55231ca577dda2fa77a0cc107c000603144c0a494310000131ca52f8c83607e0c4000c40a0351da96a846e138411a0280084a148551a532a30c40061c1f3181f000384acad0ac00459b50945400c165bc265514d36c9b00c000a4192fce85342400003248d92fd4d2e02b09031551564940800c000c45a1594438a54954e339ca70c400700144749e3e424a891c090009424794652168564f8e339dbf0c4a8468ea198310005a1580d06d544942d2291d0ad35388112726699cf7418e639e0c0ac007001a49d042742d00264972639945a158e74c0e66fc310d0a8,
  0x281270800007d5553c20340932690607c0027ca4418200000d5654e069c0268d007c003750624c1a0000d371c0280f70340024c993dc0d0000a5ac6201c165250c0bcbf01c00158052fc0755c200695b03544c4283a08bb2e8a501c007001a3deb4adab53e0f57a9e93cc1a001c0334fa2541a002809fa7f9d4ba2ed3e0b0a66fcc13cc5d0340016ce02b40a0005a1400a0bc172f007035250b535a4e922ecba2940700158bbaedbbeec41d0515dea7a5000340001d4e035594941a4d4cd26896490070001f4d4cd2689341c0d000180f05a114402c4b53e0021fc07035255601f4d4f72809336807001c0369072501f00288a4291a3c174c0bb2e9586fc2c0c0a6400c1170170000702c0c2e40f4f9bf4c12e204840b832a7103564f34bc5daf8ca028000602a4502400c0a6c53b13054095461542707d4d25c1d558c600c00,
  0x74e83448e2080e33841538233e535270a007d27038009940e0380006180534bf5ac88208175f8f8538204d693a48bb2f4a505c00b5ad345850168cc4c0a5a24bd0800003c0a074e834482238203380c5381f1f0f7270a049c0f00056168ad2b0b83992e0d1bf4f0200014d5ac0f03c002349021c1000180158102fc88208203e3100314e03d306fed3b44cf331e07915e03c001405a2b4ac2f5300c1bf4f02000007534b80742005949430e82053d36d2555007000053a0200900e0993554d5b021250800009dc0550263690425026001250b42700154bff00bf8da36cd8719c535826002bfaf2c03d53029e5d38c2300259972641505608e63038e738ca83a9fe7c1043e9c00380002d5309144700cd254f9b26cab2ccc339c6714ca090009464794a50390e34f82c2a1bf328ea174240000b0300b0001f1f1250214e3dc9c,
  0xa4688a3e902e8bb785dc3040f0000f05c0a
]

private def g0exports0 : List (Nat × (Nat × Nat)) := [
  (781, 0x1000000000000184000, 0x200000000000000000),
  (376, 0x200000040c00000, 0x20000000),
  (74, 0x200000000800000, 0x400400000),
  (419, 0x800000304000000, 0x2000000),
  (76, 0x400000000000003400280, 0x0),
  (394, 0x980200000240c00000, 0x2034),
  (360, 0x2000000006200, 0x8000000000000),
  (364, 0x1800000a00000000200006000, 0x400000000),
  (237, 0x600000001800000, 0x440000000),
  (296, 0x3000000008000000, 0x404000000),
  (277, 0x402000000, 0x800000200000000),
  (310, 0x800000104000000, 0x202000000),
  (17, 0x1200600000001184000, 0x400000000000000000),
  (59, 0x0, 0x402000000),
  (209, 0x1000000408000000, 0x204000000),
  (177, 0x180000200, 0x4008000000000461b0),
  (251, 0x1830c0200, 0x8000004008000004080061b0),
  (348, 0x18000000000000000002010000000200, 0x1000400000000000000000002030),
  (316, 0x3000000000100000, 0x1800000000000000000000000000),
  (267, 0x3700000000100000, 0x2000000000000000000000000034),
  (383, 0x2000000000001600000120000000, 0x8000000000000000000000004334),
  (18, 0xc00000103800000, 0x0),
  (20, 0x980000000260000000, 0x4184),
  (57, 0x800000000020000000800, 0x2000000100000000000000000010094),
  (72, 0x3000200, 0x80000000000000000000),
  (65, 0x800000081903700000003100a00, 0x10000000000000000002040040b4),
  (21, 0x1000000000000180000, 0x0),
  (27, 0x4000000, 0x102000000),
  (58, 0x104000000, 0x800000002000000),
  (23, 0x0, 0x1000000),
  (60, 0x500000000400010, 0x0),
  (66, 0x600000000002000200, 0x0),
  (69, 0x600000000000002000200, 0x0),
  (70, 0xc00000000000000002000200, 0x0),
  (77, 0x2400000008040000, 0x0),
  (78, 0x600000080800000, 0x40000000),
  (222, 0x400000000000002400280, 0x0),
  (82, 0x600000000800000, 0x440000000),
  (196, 0x400000000000000, 0x800000),
  (264, 0x600000000800000, 0x240000000),
  (62, 0x800000102000000, 0x400000000000000),
  (268, 0x182000200, 0x4000004008020000000061b0),
  (36, 0x2000000, 0x100000000000c000204),
  (83, 0x2000000, 0x80000000000c000204),
  (331, 0x1400000000000000000002000, 0x2000000000000),
  (183, 0x2800100, 0x800000000000000000000),
  (123, 0x2400000000040000, 0x30000000000000000000000000000000),
  (103, 0x3400000000040000, 0x31834),
  (254, 0x2000200, 0x100000000000000000000),
  (53, 0x2000200, 0x800000000000000000000),
  (54, 0x2000200, 0x1000000000000000000000),
  (80, 0x1101402400000000060000, 0x4008000200000000000000408111124),
  (168, 0x2100000000002000000016200, 0x0),
  (29, 0x2c00000, 0x200000000000000234),
  (0, 0x2000000, 0x100000000),
  (50, 0x260000000, 0x400000000000002034),
  (67, 0x203400000362c00000, 0x4002234),
  (145, 0x1400000000002000, 0xc00000000000000000000000000),
  (208, 0x1500000000000000, 0x8800000000000000000000004290),
  (32, 0x1803600000722400000, 0x800000000106334),
  (28, 0x2800100, 0x80000000000000000),
  (33, 0x800000000005000502882100, 0x0),
  (24, 0x1400000000002000, 0x8800000000000000000000000000),
  (40, 0x1400000000002000, 0x8400000000000000000000000000),
  (41, 0x3700000000002000, 0x2000000000000000000000000034),
  (71, 0x400000000000014036000000000a2000, 0x0),
  (39, 0x2600000000000000, 0x4400000000000000000000080320),
  (7, 0x1100000000000800, 0x1800000000000000000000000000),
  (4, 0x8000000000003700000000000000, 0x2000000000000000000000102034),
  (1, 0x2000102000000, 0x234),
  (3, 0x10, 0x800000000000000),
  (5, 0x102000010, 0x0),
  (8, 0x300000000800000, 0x400000),
  (11, 0x10000000000001c00000000000084000, 0x60c100000),
  (19, 0x1500000000002800, 0x4000000000000000000000060c100000),
  (16, 0x1400000000002000, 0x5000000000000000000000060c100000),
  (26, 0xa000000801803700000000086000, 0x80000000000080200060c110034),
  (2, 0x20370dc00162c02000, 0x802000000000234),
  (9, 0x2c00180, 0x802000000000000),
  (12, 0x2104800000011000, 0x1000000000000000000000060c100000),
  (25, 0x40000000000001082200000000030000, 0x10000000000000000000000000000000),
  (30, 0x1882304800000000000, 0x1000000000000000000000060c142034),
  (10, 0x1000a000000801800000000000084000, 0x80200060c100000),
  (6, 0x8000000001a0370dc00162c00000, 0x80200060c002234),
  (15, 0x1700000000000000, 0xa000000000000000000000000034),
  (13, 0x2000000001a03704c001e2c00000, 0x800000000000080200060c102234),
  (14, 0x2400080, 0x400000000400802000000090314)
]

private def g0stream1 : List Nat := [
  0x219188a5a412dd629930171753b3326dc654006a33003038281a0e2592c0164c30b45a00c012ed78a6fe371cbf2a950c4c5c867cc84b0012f604b00602d78a6fe371c6f33b3552aa2c990018031ec74a6225daf14df566371d9e310033887d868b148f5633cc400c01518b90cf988976bc537f1b8e5a19cb2cb551500180d85af14dfd0635685a942a8c4002a6c4a800dbe8f4e5500600c65425daf14b7bb91d58540060361a2b5adca8006f374a600cddb4636cc6e3b6db7dc5f4a7b13f674884b36b19a8556998a63303e9e8a84b00188f4547a3c4f68095988012a979ede4f540188012996cba587a3dbccaa802a8018b773191c88ac43b7adac6b63471db96818a733a2f980a653003af325f29ba9d8e9311926e62004e26c6076bacc8eb,
  0x58b34a800c01706663232ded85449178383300601044a5bdb310543e2483c5c0060070b7b61731054490703c21110cefa3300130944658a1cdac81c000c5795d0ccc88f45e986e38640d539a42b572c0a2198028d4444a15dc35000c862713ae4c66341aa119065d6a717c568aa546600a6d30d46c741940159aa2f94d158a613070a3200152b1b4eb09245da23ceb59533e5fca1310003a1f11890a854005db6fa3d3954017d2aa68a8623d208b4492561102b15b8fcb8b99a26d06e42a003006204daf14b73393094b143320c400c0193356d18970deb1315c9717332c6b097431000924526080488f3ab1eb1595399706fb80288de001296943847e19400050483daa62bcdb4b8bad09308c8635b20c80089c4a229b4ce0cae6200600cb67,
  0x54aa751a29a8d97a1a8034c430d1d590330715b07185f3994089288cc00070503b1f8421102331051a317cbaaa8380035a1a1066000d0cf56bc0799cc646d11108e9643b18d0e21883c01800786b560b33b59344625130da876332158e22d8c55e414a092df41a0280b857832701e004ee120b27c19700022b1d05410383a7082001c2692c060783c007a17968f7845d8fc6600c11e43c2f000303a1f1183d6b6d2d1a16d841f90560856403c0180b28c45e09106a4f0aab416ad5845d9041e00c0248381e10889683104aa41800188bef20900014120c0703d343332170c60500614dc8a6399c00452310d62c343a3d04cf32000b882255d4a85c000e0c45c2a1c11ec92e001877522a3ceac931000a88fab1d48ab143b3cb800219274c75,
  0x1c0019ac9d323c9846368cc000f1c004c4642a1d51ec90080012a918db44800049c2dac03433412001c188a88f649cc8a8758b3c1e000780c0e0a06838185f2c97b041c06000f42f2c838000e4b0303a1f11960b2975c2d47409568300180070743e2312160b37dc1ae16b6b19aa95ae507002f2098bc58340a06e1318574fa61cd04530cc018006609b61c0f08444b4be83894462621cdac8632a759ae22690e8ca070001ca9da8cd1e4020eb8887463e4b226c070009c4d5011000ce63644d84d27a908200d90d58e400010f4c48b80b8642b3caf0c6735eb140e0d2065327821a8cd8daf198018eccd26b88000c8a24a052520d4001abc8cd1e0e43b20d635d6afa3119c1e10ac0e0052cca691a8008a100d1d46a0e2b60e310f5f2eaae0e,
  0xcaa692c0b182c554252d4764d844bac9ef0184b654aa6738b8016d188c0000102020162e17930923746b245c00562bcb62f004763d1fc1e113657170030182178703c211118448db4b0040808058cd525b710b98375310809887100006001315c040215457eb6462666588d836aa67c20000dc42af6930c72c66c2720f62b0a6f6630000d46e1c0403470af438b8da69230d8688d186b538772b3a3089dcb9085c00a7b3b52a159bf64184180030141635c06430170c4562959de1b8dad71103476170009845398dc00c9040d51e4cad57aba8748a332c35001274c13578d67b4159a835c50480d40035420dd3856c2276414a598d400cca40d56635006006779ba98af84c6421c6600198e074462621cdac8198011a73679150e3a001288673,
  0xc00ac5382168703c211109004db19808000a54b88057503188098323130ac6bc231a4b1c4f2cd5f42010004a2613c6e4923c2019b2f87fa600c0081421300600008ad839246d66e6031274c3857d2592e59fa39168577008000f0201c0c37263251a06002c55e0772d3aa13f359ab448d649d0e2e803000140dc2496392359ab40404d351e929e010010e37263251e040053aa18f01000401d0f88c02632f96b08601e8f0767b012680c0b463096085678040045219190ec347b3d6004058be789b3338c0400c0004f45a3da4c7c3f1d8213402059c8d4c258334020004cca6608610b8fe823f3d9e0ef442411e8773820004a2a0b8000805a0d36827202000ab58628b608059f95d354da0dc809000ba1b0e8602709834b15c029b05804002e,
  0x10180afc01000045428160100a062ee0406030005c316cb8b7c0c000884ad9716f81400140adb2e2df0200300033c00c0001015bacc020000459703386dc2e00180300010804c2c1ad4e27565d3c19c597fbf0080180ccea8038bc4de00200c004026160c868a789d58b4ba782599cab94bde57260506004060705034080e01258600685965540100608381e108900c000985b3387c49645b8230870080001162165990c895583c2388ae98823e94ca06bb980400
]

private def g0exports1 : List (Nat × (Nat × Nat)) := [
  (0, 0x0, 0x0)
]

open OMA.R55Replay in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem g0refute (a : Nat → Bool)
    (hF : ∀ cl ∈ g0rows.map (fun r => r.clause 4131253357632), validCl a cl) : False := by
  have hU : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl := by simp
  have h0 := hU
  have hb0 := block_sound (depth := 10) (bits := 10) (mask := 1023) (perChunkM1 := 255) (steps := 600) (fuel := 49) (baseMask := 0x7ffbd1ffdbf75637ffffb9ffffbbfcfff59ffdfefffffff0ff7fbfffffe000fcf3c0b4fd347d3dffffff7fbbfffdfffeeffffffbffdfffffffffffffffff7fbfefffff7fffffffbf7f5ff7ffffffffffffffffdffffffffffffffffffffffff7ffffffffffffffffffffffffff) (importMask := 0x0)
    (exports := g0exports0) (chunks := g0stream0) hF hU h0 (by decide +kernel)
  have h1 := append_valid h0 hb0
  have hb1 := block_sound (depth := 9) (bits := 9) (mask := 511) (perChunkM1 := 255) (steps := 137) (fuel := 35) (baseMask := 0x80042e01241ca9c800c05e00307c07000a600e018000000f03f07002001fff0baeff4b07cf87c2000000e0e4000280619000023e0a28000c000000180405a9581337faf6dfcf7f5fc2f03fb5fa1ed07f78feb4f4dade03f7a156424f34e3861c4b27248314a19003e66ffbffff) (importMask := 0x7fffffffffffffffffffff)
    (exports := g0exports1) (chunks := g0stream1) hF hU h1 (by decide +kernel)
  obtain ⟨_, ⟨v, hv⟩⟩ := hb1 (0, 0) (by decide +kernel)
  simpa using hv

private def g1rows0 : List Row := [
  .maxDeg 8 [1, 2, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [1, 3, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [1, 4, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [1, 5, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [1, 6, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [2, 3, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [2, 4, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [2, 5, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [2, 6, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [3, 4, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [3, 5, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [3, 6, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [4, 5, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [4, 6, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [5, 6, 7, 9, 10, 11, 15, 16],
  .maxDeg 13 [1, 2, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [1, 3, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [1, 4, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [1, 5, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [1, 6, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [2, 3, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [2, 4, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [2, 5, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [2, 6, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [3, 4, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [3, 5, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [3, 6, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [4, 5, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [4, 6, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [5, 6, 10, 11, 12, 14, 15, 16],
  .indep [1, 2, 8, 13],
  .indep [1, 3, 8, 13],
  .indep [1, 4, 8, 13],
  .indep [1, 5, 8, 13],
  .indep [1, 6, 8, 13],
  .indep [2, 3, 8, 13],
  .indep [2, 4, 8, 13],
  .indep [2, 5, 8, 13],
  .indep [2, 6, 8, 13],
  .indep [3, 4, 8, 13],
  .indep [3, 5, 8, 13],
  .indep [3, 6, 8, 13],
  .indep [4, 5, 8, 13],
  .indep [4, 6, 8, 13],
  .indep [5, 6, 8, 13],
  .clique [0, 1, 2, 3, 4],
  .clique [0, 1, 2, 3, 5],
  .clique [0, 1, 2, 3, 6],
  .clique [0, 1, 2, 4, 5],
  .clique [0, 1, 2, 4, 6],
  .clique [0, 1, 2, 5, 6],
  .clique [0, 1, 3, 4, 5],
  .clique [0, 1, 3, 4, 6],
  .clique [0, 1, 3, 5, 6],
  .clique [0, 1, 4, 5, 6],
  .clique [0, 2, 3, 4, 5],
  .clique [0, 2, 3, 4, 6],
  .clique [0, 2, 3, 5, 6],
  .clique [0, 2, 4, 5, 6],
  .clique [0, 3, 4, 5, 6],
  .indep [2, 4, 5, 6],
  .indep [2, 4, 5, 13],
  .indep [2, 4, 6, 13],
  .indep [2, 5, 6, 8],
  .indep [2, 5, 6, 13],
  .indep [4, 5, 6, 8],
  .indep [4, 5, 6, 13]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g1checked0 : g1rows0.all (fun r => r.checked 4139306421312) = true := by decide +kernel

private def g1rows : List Row := List.flatten [g1rows0]
private theorem g1checked : g1rows.all (fun r => r.checked 4139306421312) = true := by
  simp only [g1rows,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,g1checked0,Bool.and_self]

private def g1stream0 : List Nat := [
  0x7d0e3c459150a8127d2ae8a0038e3e913c08800185590c0112a64d1b7eb02891e851264a7d8c2003472d7e0050c58f8048970a23d7c4cb9c3d1d21f7f00721509573d009df8e42a173f00f90432c7521f823d3c07c02198487e08d4aa234300894af820091486f803e265ce1e8e7d23d80392a842b9e8046a984000f602842b9e807c8091486f803e950e0967c001840b0a1007d0c91695280183af92261b1943e001c409852c01f48987aa46c250002113490064d1b8720047400e3803075f3e004ce1e40b02c7010ca18427d746005ce1e48b04c5001c68e810000a1632144,
  0x648142e12a91b5640030c3e953a364c8003151103f0118895326e03f432d5ad5a0040f3e953a3652c0225a253253ec56808c50c1d90be52870810ae10a51348c001af40bc028561042042ba500142e42b900203f8d2848f8f055c600a96888448b20469cfa46128028844102146d61004a913b984002055b0003d8516014307643840bd0a85c2112968f401f489572e001c6a23ea52265ebc00106124a452a12b87000106142cfa54299131900233f80102ad80023ad58209164e80fa481000091ea60a88e4102242d238048953388e00916487d026830400b18b6300265ce1e,
  0x4c9cfb502009a954088234482002004d3244ee8100261808208144a9542cb49489dd01004e1ab50f45805a4ca99930d3a556ec4805a4cb892048e1a0ca944210ad4bc0c016930c2d5a54c9dd86004cf16128c606169939f44cc48026a900c10a513618015234e90fb01800989183e0890084e1a467840b84a8f005a4d5a26e78013183e3ab38009ac7c3e3ab34009912a6509758247a64a7d5a2625c02d272d5a26e8c4a64a7d897004cb9a387a2bf64041054e9522854e49806d0002d66cc02d78f402d74e802d6cd802d66d403d5a4cb9a3879fb202082a74a9142a72b4021,
  0x2604a18367642f5129c2140b842944d0080260418714347022255123
]

private def g1exports0 : List (Nat × (Nat × Nat)) := [
  (0, 0x0, 0x0)
]

open OMA.R55Replay in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem g1refute (a : Nat → Bool)
    (hF : ∀ cl ∈ g1rows.map (fun r => r.clause 4139306421312), validCl a cl) : False := by
  have hU : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl := by simp
  have h0 := hU
  have hb0 := block_sound (depth := 7) (bits := 7) (mask := 127) (perChunkM1 := 255) (steps := 84) (fuel := 20) (baseMask := 0x7ffffffffffffffff) (importMask := 0x0)
    (exports := g1exports0) (chunks := g1stream0) hF hU h0 (by decide +kernel)
  obtain ⟨_, ⟨v, hv⟩⟩ := hb0 (0, 0) (by decide +kernel)
  simpa using hv

private def g2rows0 : List Row := [
  .maxDeg 7 [1, 2, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [1, 3, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [1, 4, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [1, 5, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [1, 6, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [2, 3, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [2, 4, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [2, 5, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [2, 6, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [3, 4, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [3, 5, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [3, 6, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [4, 5, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [4, 6, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [5, 6, 8, 9, 10, 14, 15, 16],
  .maxDeg 13 [1, 2, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [1, 3, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [1, 4, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [1, 5, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [1, 6, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [2, 3, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [2, 4, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [2, 5, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [2, 6, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [3, 4, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [3, 5, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [3, 6, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [4, 5, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [4, 6, 10, 11, 12, 14, 15, 16],
  .maxDeg 13 [5, 6, 10, 11, 12, 14, 15, 16],
  .indep [1, 2, 7, 13],
  .indep [1, 3, 7, 13],
  .indep [1, 4, 7, 13],
  .indep [1, 5, 7, 13],
  .indep [1, 6, 7, 13],
  .indep [2, 3, 7, 13],
  .indep [2, 4, 7, 13],
  .indep [2, 5, 7, 13],
  .indep [2, 6, 7, 13],
  .indep [3, 4, 7, 13],
  .indep [3, 5, 7, 13],
  .indep [3, 6, 7, 13],
  .indep [4, 5, 7, 13],
  .indep [4, 6, 7, 13],
  .indep [5, 6, 7, 13],
  .clique [0, 1, 2, 3, 4],
  .clique [0, 1, 2, 3, 5],
  .clique [0, 1, 2, 3, 6],
  .clique [0, 1, 2, 4, 5],
  .clique [0, 1, 2, 4, 6],
  .clique [0, 1, 2, 5, 6],
  .clique [0, 1, 3, 4, 5],
  .clique [0, 1, 3, 4, 6],
  .clique [0, 1, 3, 5, 6],
  .clique [0, 1, 4, 5, 6],
  .clique [0, 2, 3, 4, 5],
  .clique [0, 2, 3, 4, 6],
  .clique [0, 2, 3, 5, 6],
  .clique [0, 2, 4, 5, 6],
  .clique [0, 3, 4, 5, 6],
  .indep [1, 4, 5, 13],
  .indep [1, 5, 6, 7],
  .indep [3, 4, 5, 6],
  .indep [3, 4, 6, 7],
  .indep [3, 5, 6, 7],
  .indep [4, 5, 6, 7],
  .indep [4, 5, 6, 13]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g2checked0 : g2rows0.all (fun r => r.checked 4131284814912) = true := by decide +kernel

private def g2rows : List Row := List.flatten [g2rows0]
private theorem g2checked : g2rows.all (fun r => r.checked 4131284814912) = true := by
  simp only [g2rows,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,g2checked0,Bool.and_self]

private def g2stream0 : List Nat := [
  0x585921f4ec28809d0818a410cc1e487d4a65f0802d465d39f48c2180244ca437c01f0416367c740f4b1858f40243f40e9e4af542e7a013a3614001228b27809d0818a80f924f244ca437c00fa044c0f279e00817450003f973278416366ac8f00a18428121f4ab9f809d0818a5450c1e448121f4cbe780346d6ce0064eaa9a003888530005123070f9124fca327122044997cb00ad2a134910285d280162eae480244d5c80044a9f8201fc10a2460e1f163444a8559f349102e7e02084102c6c75450c1d407d22542ba080326d6470064e298c0089353140152ea62008308541,
  0x50a9a8b0095388047d1a1642002450a9c88001040b1af58183674fa440b820046c0a9654814216ac001f4ec0ca14ac980048815306000811245122550a93b97a01ebe84b68cc9d0d61e620432144a102968e00254ce0122427d8b100a122970e00030e28fa4410cf2252997c3010d5430070ead5a009945b4401730b6600082058d8f3dfa03e9171d9b421002c6163f001448c1c3df3f2a5a04440a10b47c00fc232690a54c898bf004089227152284a99c3e00fdf3d0a2460e1f2e4c63f29e80488171c8c9912f84014214ab970098f610416363a0a260ea43ea10a55cf4023,
  0x8ae87800a3c18714b1022312a4aa46347800a7d2223d40722001113e7abd1000a10a9a37051097a9e12c00163b2583ce1d56f460212e4fc31e016a4560020f3cad88f001421c3ac23277ab5d2d00142010c8161c3ac232246356000a110a858791297ed160008c58800902500092240009124808508042860214200d5e380015b381a3400566e06c200115bf00114be001133d001113900146b5002c5800a2c5800afd9000b3580070b800584102000ab07800aa87000a9c6000a8c4800a2460e1efa4cb907e34a0a0025199396c316795b102190a240a14b41a004010c851a0,
  0x41e400b5061c52c4088c448024736020080202185890a20881001081b3a7903f42a1ca9682c005083c809102d52039186b90a002841e40c9a9ce5fa16e20005083c80c22d49084e715a604e519f66080103a79fb1240028f2c5cc3f220953e50e08800a1079099291a16e44005083ca99346e7257a31fbb18002841e4089226528a490b433d1895d90001420f274553e50f16800a128871491e8c1d15d24001422e1e40893293c38a48f460e
]

private def g2exports0 : List (Nat × (Nat × Nat)) := [
  (0, 0x0, 0x0)
]

open OMA.R55Replay in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem g2refute (a : Nat → Bool)
    (hF : ∀ cl ∈ g2rows.map (fun r => r.clause 4131284814912), validCl a cl) : False := by
  have hU : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl := by simp
  have h0 := hU
  have hb0 := block_sound (depth := 7) (bits := 7) (mask := 127) (perChunkM1 := 255) (steps := 104) (fuel := 19) (baseMask := 0x7ffffffffffffffff) (importMask := 0x0)
    (exports := g2exports0) (chunks := g2stream0) hF hU h0 (by decide +kernel)
  obtain ⟨_, ⟨v, hv⟩⟩ := hb0 (0, 0) (by decide +kernel)
  simpa using hv

private def g3rows0 : List Row := [
  .maxDeg 11 [1, 4, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [1, 5, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [1, 6, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [2, 4, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [2, 5, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [2, 6, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [3, 4, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [3, 5, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [3, 6, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [4, 5, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [4, 6, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [5, 6, 8, 9, 10, 12, 13, 14],
  .maxDeg 12 [1, 2, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [1, 3, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [1, 4, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [1, 5, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [1, 6, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [2, 3, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [2, 4, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [2, 5, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [2, 6, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [3, 4, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [3, 5, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [3, 6, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [4, 5, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [4, 6, 9, 10, 11, 13, 14, 15],
  .maxDeg 7 [1, 4, 5, 8, 9, 10, 15, 16],
  .maxDeg 7 [1, 5, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [2, 4, 5, 8, 9, 10, 15, 16],
  .maxDeg 7 [2, 5, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [3, 4, 5, 8, 9, 10, 15, 16],
  .maxDeg 7 [3, 5, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [4, 5, 6, 8, 9, 10, 15, 16],
  .maxDeg 8 [1, 2, 3, 7, 9, 10, 11, 16],
  .maxDeg 8 [1, 2, 4, 7, 9, 10, 11, 16],
  .maxDeg 8 [1, 3, 4, 7, 9, 10, 11, 16],
  .maxDeg 8 [1, 3, 6, 7, 9, 10, 11, 16],
  .maxDeg 8 [1, 4, 6, 7, 9, 10, 11, 16],
  .maxDeg 8 [1, 5, 6, 7, 9, 10, 11, 16],
  .maxDeg 8 [2, 3, 4, 7, 9, 10, 11, 16],
  .maxDeg 8 [2, 3, 5, 7, 9, 10, 11, 16],
  .maxDeg 8 [2, 3, 6, 7, 9, 10, 11, 16],
  .maxDeg 8 [2, 4, 5, 7, 9, 10, 11, 16],
  .maxDeg 8 [2, 4, 6, 7, 9, 10, 11, 16],
  .maxDeg 8 [2, 5, 6, 7, 9, 10, 11, 16],
  .maxDeg 8 [3, 4, 5, 7, 9, 10, 11, 16],
  .maxDeg 8 [3, 4, 6, 7, 9, 10, 11, 16],
  .maxDeg 8 [3, 5, 6, 7, 9, 10, 11, 16],
  .maxDeg 8 [4, 5, 6, 7, 9, 10, 11, 16],
  .maxDeg 9 [1, 2, 5, 7, 8, 10, 11, 12],
  .maxDeg 9 [1, 5, 6, 7, 8, 10, 11, 12],
  .maxDeg 9 [2, 3, 5, 7, 8, 10, 11, 12],
  .maxDeg 9 [2, 3, 6, 7, 8, 10, 11, 12],
  .maxDeg 9 [2, 5, 6, 7, 8, 10, 11, 12],
  .maxDeg 9 [3, 4, 6, 7, 8, 10, 11, 12],
  .maxDeg 9 [3, 5, 6, 7, 8, 10, 11, 12],
  .maxDeg 10 [1, 2, 5, 7, 8, 9, 11, 12],
  .maxDeg 10 [1, 3, 5, 7, 8, 9, 11, 12],
  .maxDeg 10 [1, 5, 6, 7, 8, 9, 11, 12],
  .maxDeg 10 [2, 3, 5, 7, 8, 9, 11, 12],
  .maxDeg 10 [2, 3, 6, 7, 8, 9, 11, 12],
  .maxDeg 10 [2, 4, 6, 7, 8, 9, 11, 12],
  .maxDeg 10 [2, 5, 6, 7, 8, 9, 11, 12],
  .maxDeg 10 [3, 5, 6, 7, 8, 9, 11, 12],
  .maxDeg 13 [1, 2, 5, 11, 12, 14, 15, 16],
  .maxDeg 13 [1, 3, 4, 11, 12, 14, 15, 16],
  .maxDeg 13 [1, 3, 5, 11, 12, 14, 15, 16],
  .maxDeg 13 [1, 4, 5, 11, 12, 14, 15, 16],
  .maxDeg 13 [1, 5, 6, 11, 12, 14, 15, 16],
  .maxDeg 13 [2, 3, 4, 11, 12, 14, 15, 16],
  .maxDeg 13 [2, 3, 5, 11, 12, 14, 15, 16],
  .maxDeg 13 [2, 3, 6, 11, 12, 14, 15, 16],
  .maxDeg 13 [2, 5, 6, 11, 12, 14, 15, 16],
  .maxDeg 13 [3, 4, 5, 11, 12, 14, 15, 16],
  .maxDeg 13 [3, 5, 6, 11, 12, 14, 15, 16],
  .maxDeg 13 [4, 5, 6, 11, 12, 14, 15, 16],
  .maxDeg 14 [1, 2, 4, 11, 12, 13, 15, 16],
  .maxDeg 14 [1, 3, 4, 11, 12, 13, 15, 16],
  .maxDeg 14 [1, 3, 5, 11, 12, 13, 15, 16],
  .maxDeg 14 [1, 4, 5, 11, 12, 13, 15, 16],
  .maxDeg 14 [1, 5, 6, 11, 12, 13, 15, 16],
  .maxDeg 14 [2, 3, 4, 11, 12, 13, 15, 16],
  .maxDeg 14 [2, 3, 5, 11, 12, 13, 15, 16],
  .maxDeg 14 [2, 3, 6, 11, 12, 13, 15, 16],
  .maxDeg 14 [2, 5, 6, 11, 12, 13, 15, 16],
  .maxDeg 14 [3, 4, 5, 11, 12, 13, 15, 16],
  .maxDeg 14 [3, 4, 6, 11, 12, 13, 15, 16],
  .maxDeg 14 [3, 5, 6, 11, 12, 13, 15, 16],
  .maxDeg 14 [4, 5, 6, 11, 12, 13, 15, 16],
  .maxDeg 15 [1, 2, 3, 7, 12, 13, 14, 16],
  .maxDeg 15 [1, 2, 4, 7, 12, 13, 14, 16],
  .maxDeg 15 [1, 2, 5, 7, 12, 13, 14, 16],
  .maxDeg 15 [1, 2, 6, 7, 12, 13, 14, 16],
  .maxDeg 15 [1, 3, 4, 7, 12, 13, 14, 16],
  .maxDeg 15 [1, 3, 5, 7, 12, 13, 14, 16],
  .maxDeg 15 [1, 3, 6, 7, 12, 13, 14, 16],
  .maxDeg 15 [1, 4, 5, 7, 12, 13, 14, 16],
  .maxDeg 15 [1, 4, 6, 7, 12, 13, 14, 16],
  .maxDeg 15 [1, 5, 6, 7, 12, 13, 14, 16],
  .maxDeg 15 [2, 3, 4, 7, 12, 13, 14, 16]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g3checked0 : g3rows0.all (fun r => r.checked 4131253619776) = true := by decide +kernel

private def g3rows1 : List Row := [
  .maxDeg 15 [2, 3, 5, 7, 12, 13, 14, 16],
  .maxDeg 15 [2, 3, 6, 7, 12, 13, 14, 16],
  .maxDeg 15 [2, 4, 5, 7, 12, 13, 14, 16],
  .maxDeg 15 [2, 4, 6, 7, 12, 13, 14, 16],
  .maxDeg 15 [2, 5, 6, 7, 12, 13, 14, 16],
  .maxDeg 15 [3, 4, 5, 7, 12, 13, 14, 16],
  .maxDeg 15 [3, 4, 6, 7, 12, 13, 14, 16],
  .maxDeg 15 [3, 5, 6, 7, 12, 13, 14, 16],
  .maxDeg 15 [4, 5, 6, 7, 12, 13, 14, 16],
  .maxDeg 16 [1, 2, 3, 7, 8, 13, 14, 15],
  .maxDeg 16 [1, 2, 4, 7, 8, 13, 14, 15],
  .maxDeg 16 [1, 2, 5, 7, 8, 13, 14, 15],
  .maxDeg 16 [1, 2, 6, 7, 8, 13, 14, 15],
  .maxDeg 16 [1, 3, 4, 7, 8, 13, 14, 15],
  .maxDeg 16 [1, 3, 5, 7, 8, 13, 14, 15],
  .maxDeg 16 [1, 3, 6, 7, 8, 13, 14, 15],
  .maxDeg 16 [1, 4, 5, 7, 8, 13, 14, 15],
  .maxDeg 16 [1, 4, 6, 7, 8, 13, 14, 15],
  .maxDeg 16 [1, 5, 6, 7, 8, 13, 14, 15],
  .maxDeg 16 [2, 3, 4, 7, 8, 13, 14, 15],
  .maxDeg 16 [2, 3, 5, 7, 8, 13, 14, 15],
  .maxDeg 16 [2, 3, 6, 7, 8, 13, 14, 15],
  .maxDeg 16 [2, 4, 5, 7, 8, 13, 14, 15],
  .maxDeg 16 [2, 4, 6, 7, 8, 13, 14, 15],
  .maxDeg 16 [2, 5, 6, 7, 8, 13, 14, 15],
  .maxDeg 16 [3, 4, 5, 7, 8, 13, 14, 15],
  .maxDeg 16 [3, 4, 6, 7, 8, 13, 14, 15],
  .maxDeg 16 [3, 5, 6, 7, 8, 13, 14, 15],
  .maxDeg 16 [4, 5, 6, 7, 8, 13, 14, 15],
  .clique [1, 12, 13, 14, 15],
  .clique [1, 13, 14, 15, 16],
  .clique [2, 12, 13, 14, 15],
  .clique [2, 13, 14, 15, 16],
  .clique [3, 12, 13, 14, 15],
  .clique [3, 13, 14, 15, 16],
  .clique [4, 8, 9, 10, 11],
  .clique [4, 9, 10, 11, 12],
  .clique [4, 11, 12, 13, 14],
  .clique [5, 7, 8, 9, 10],
  .clique [5, 13, 14, 15, 16],
  .clique [6, 7, 8, 9, 10],
  .clique [6, 13, 14, 15, 16],
  .indep [1, 2, 7, 11],
  .indep [1, 2, 7, 12],
  .indep [1, 2, 8, 12],
  .indep [1, 3, 7, 11],
  .indep [1, 3, 7, 12],
  .indep [1, 3, 11, 16],
  .indep [1, 4, 7, 11],
  .indep [1, 4, 7, 12],
  .indep [1, 4, 7, 13],
  .indep [1, 4, 7, 14],
  .indep [1, 4, 8, 12],
  .indep [1, 4, 8, 13],
  .indep [1, 4, 8, 14],
  .indep [1, 4, 8, 15],
  .indep [1, 4, 9, 15],
  .indep [1, 4, 9, 16],
  .indep [1, 4, 10, 15],
  .indep [1, 4, 10, 16],
  .indep [1, 4, 12, 16],
  .indep [1, 5, 8, 12],
  .indep [1, 5, 8, 13],
  .indep [1, 5, 8, 14],
  .indep [1, 5, 8, 15],
  .indep [1, 5, 9, 13],
  .indep [1, 5, 9, 14],
  .indep [1, 5, 10, 13],
  .indep [1, 5, 10, 14],
  .indep [1, 5, 11, 15],
  .indep [1, 5, 11, 16],
  .indep [1, 5, 12, 16],
  .indep [1, 6, 7, 11],
  .indep [1, 6, 8, 12],
  .indep [1, 6, 8, 13],
  .indep [1, 6, 8, 14],
  .indep [1, 6, 8, 15],
  .indep [1, 6, 9, 13],
  .indep [1, 6, 9, 14],
  .indep [1, 6, 10, 13],
  .indep [1, 6, 10, 14],
  .indep [1, 6, 11, 15],
  .indep [1, 6, 11, 16],
  .indep [1, 6, 12, 16],
  .indep [2, 3, 7, 11],
  .indep [2, 3, 7, 12],
  .indep [2, 4, 7, 11],
  .indep [2, 4, 7, 12],
  .indep [2, 4, 7, 13],
  .indep [2, 4, 7, 14],
  .indep [2, 4, 8, 12],
  .indep [2, 4, 8, 13],
  .indep [2, 4, 8, 14],
  .indep [2, 4, 8, 15],
  .indep [2, 4, 9, 15],
  .indep [2, 4, 9, 16],
  .indep [2, 4, 10, 15],
  .indep [2, 4, 10, 16],
  .indep [2, 5, 7, 11],
  .indep [2, 5, 8, 12]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g3checked1 : g3rows1.all (fun r => r.checked 4131253619776) = true := by decide +kernel

private def g3rows2 : List Row := [
  .indep [2, 5, 8, 13],
  .indep [2, 5, 8, 14],
  .indep [2, 5, 8, 15],
  .indep [2, 5, 9, 13],
  .indep [2, 5, 9, 14],
  .indep [2, 5, 10, 13],
  .indep [2, 5, 10, 14],
  .indep [2, 5, 11, 15],
  .indep [2, 5, 11, 16],
  .indep [2, 5, 12, 16],
  .indep [2, 6, 7, 11],
  .indep [2, 6, 8, 12],
  .indep [2, 6, 8, 13],
  .indep [2, 6, 8, 14],
  .indep [2, 6, 8, 15],
  .indep [2, 6, 9, 13],
  .indep [2, 6, 9, 14],
  .indep [2, 6, 10, 13],
  .indep [2, 6, 10, 14],
  .indep [2, 6, 11, 15],
  .indep [2, 6, 11, 16],
  .indep [2, 6, 12, 16],
  .indep [3, 4, 7, 11],
  .indep [3, 4, 7, 12],
  .indep [3, 4, 7, 13],
  .indep [3, 4, 7, 14],
  .indep [3, 4, 8, 12],
  .indep [3, 4, 8, 13],
  .indep [3, 4, 8, 14],
  .indep [3, 4, 8, 15],
  .indep [3, 4, 9, 15],
  .indep [3, 4, 9, 16],
  .indep [3, 4, 10, 15],
  .indep [3, 4, 10, 16],
  .indep [3, 5, 7, 11],
  .indep [3, 5, 8, 12],
  .indep [3, 5, 8, 13],
  .indep [3, 5, 8, 14],
  .indep [3, 5, 9, 13],
  .indep [3, 5, 9, 14],
  .indep [3, 5, 10, 13],
  .indep [3, 5, 10, 14],
  .indep [3, 5, 11, 15],
  .indep [3, 5, 11, 16],
  .indep [3, 5, 12, 16],
  .indep [3, 6, 7, 11],
  .indep [3, 6, 8, 12],
  .indep [3, 6, 9, 13],
  .indep [3, 6, 9, 14],
  .indep [3, 6, 10, 13],
  .indep [3, 6, 10, 14],
  .indep [3, 6, 11, 15],
  .indep [3, 6, 11, 16],
  .indep [3, 6, 12, 16],
  .indep [4, 5, 7, 11],
  .indep [4, 5, 8, 12],
  .indep [4, 5, 8, 13],
  .indep [4, 5, 8, 14],
  .indep [4, 5, 8, 15],
  .indep [4, 5, 9, 13],
  .indep [4, 5, 9, 14],
  .indep [4, 5, 9, 15],
  .indep [4, 5, 9, 16],
  .indep [4, 5, 10, 13],
  .indep [4, 5, 10, 14],
  .indep [4, 5, 10, 15],
  .indep [4, 5, 10, 16],
  .indep [4, 5, 12, 16],
  .indep [4, 6, 7, 11],
  .indep [4, 6, 8, 12],
  .indep [4, 6, 8, 13],
  .indep [4, 6, 8, 14],
  .indep [4, 6, 8, 15],
  .indep [4, 6, 9, 13],
  .indep [4, 6, 9, 14],
  .indep [4, 6, 9, 15],
  .indep [4, 6, 9, 16],
  .indep [4, 6, 10, 13],
  .indep [4, 6, 10, 14],
  .indep [4, 6, 10, 15],
  .indep [4, 6, 10, 16],
  .indep [4, 6, 11, 15],
  .indep [4, 6, 11, 16],
  .indep [4, 6, 12, 16],
  .indep [5, 6, 7, 11],
  .indep [5, 6, 8, 12],
  .indep [5, 6, 9, 13],
  .indep [5, 6, 9, 14],
  .indep [5, 6, 10, 13],
  .indep [5, 6, 10, 14],
  .indep [5, 6, 11, 15],
  .indep [5, 6, 11, 16],
  .indep [5, 6, 12, 16],
  .clique [0, 1, 2, 3, 4],
  .clique [0, 1, 2, 3, 5],
  .clique [0, 1, 2, 3, 6],
  .clique [0, 1, 2, 4, 5],
  .clique [0, 1, 2, 4, 6],
  .clique [0, 1, 2, 5, 6],
  .clique [0, 1, 3, 4, 5]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g3checked2 : g3rows2.all (fun r => r.checked 4131253619776) = true := by decide +kernel

private def g3rows3 : List Row := [
  .clique [0, 1, 3, 4, 6],
  .clique [0, 1, 3, 5, 6],
  .clique [0, 1, 4, 5, 6],
  .clique [0, 2, 3, 4, 5],
  .clique [0, 2, 3, 4, 6],
  .clique [0, 2, 3, 5, 6],
  .clique [0, 2, 4, 5, 6],
  .clique [0, 3, 4, 5, 6],
  .indep [1, 4, 5, 8],
  .indep [1, 4, 5, 9],
  .indep [1, 4, 5, 10],
  .indep [1, 4, 5, 11],
  .indep [1, 4, 5, 12],
  .indep [1, 4, 5, 16],
  .indep [1, 4, 6, 8],
  .indep [1, 4, 6, 9],
  .indep [1, 4, 6, 10],
  .indep [1, 4, 6, 12],
  .indep [1, 4, 6, 14],
  .indep [1, 4, 6, 15],
  .indep [1, 5, 6, 11],
  .indep [1, 5, 6, 12],
  .indep [2, 4, 5, 8],
  .indep [2, 4, 5, 9],
  .indep [2, 4, 5, 10],
  .indep [2, 4, 6, 9],
  .indep [2, 4, 6, 10],
  .indep [2, 4, 6, 15],
  .indep [2, 4, 6, 16],
  .indep [2, 5, 6, 11],
  .indep [2, 5, 6, 12],
  .indep [3, 4, 5, 9],
  .indep [3, 4, 5, 10],
  .indep [3, 4, 6, 9],
  .indep [3, 4, 6, 10],
  .indep [3, 4, 6, 16],
  .indep [3, 5, 6, 11],
  .indep [3, 5, 6, 12],
  .indep [4, 5, 6, 9],
  .indep [4, 5, 6, 10],
  .indep [4, 5, 6, 12],
  .indep [4, 5, 6, 13],
  .indep [4, 5, 6, 14],
  .order 0 1 1 0,
  .order 0 1 2 0,
  .order 0 1 2 1,
  .order 0 1 3 0,
  .order 0 1 3 1,
  .order 0 1 4 0,
  .order 0 1 5 0,
  .order 1 2 1 0,
  .order 1 2 2 0,
  .order 1 2 2 1,
  .order 1 2 3 0,
  .order 1 2 3 1,
  .order 1 2 4 0,
  .order 1 2 4 1,
  .order 1 2 5 0,
  .order 1 2 5 1,
  .order 1 2 6 0,
  .order 1 2 7 0,
  .order 2 3 1 0,
  .order 2 3 2 0,
  .order 2 3 2 1,
  .order 2 3 3 0,
  .order 2 3 3 1,
  .order 2 3 4 0,
  .order 2 3 4 1,
  .order 2 3 4 3,
  .order 2 3 5 0,
  .order 2 3 5 1,
  .order 2 3 6 0,
  .order 2 3 6 1,
  .order 2 3 7 0,
  .order 3 4 1 0,
  .order 3 4 2 0,
  .order 3 4 2 1,
  .order 3 4 3 0,
  .order 3 4 3 1,
  .order 3 4 4 0,
  .order 3 4 4 1,
  .order 3 4 4 2,
  .order 3 4 4 3,
  .order 3 4 5 0,
  .order 3 4 5 1,
  .order 3 4 5 2,
  .order 3 4 5 3,
  .order 3 4 6 0,
  .order 3 4 6 1,
  .order 3 4 6 4,
  .order 3 4 6 5,
  .order 3 4 7 0,
  .order 3 4 7 1,
  .order 3 4 7 4,
  .order 4 5 1 0,
  .order 4 5 2 0,
  .order 4 5 2 1,
  .order 4 5 3 0,
  .order 4 5 3 1,
  .order 4 5 4 0
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g3checked3 : g3rows3.all (fun r => r.checked 4131253619776) = true := by decide +kernel

private def g3rows4 : List Row := [
  .order 4 5 4 1,
  .order 4 5 4 2,
  .order 4 5 4 3,
  .order 4 5 5 0,
  .order 4 5 5 1,
  .order 4 5 5 2,
  .order 4 5 5 3,
  .order 4 5 5 4,
  .order 4 5 6 0,
  .order 4 5 6 1,
  .order 4 5 7 0,
  .order 4 5 7 1,
  .clique [1, 2, 13, 15, 16],
  .clique [1, 2, 14, 15, 16],
  .clique [1, 3, 13, 15, 16],
  .clique [1, 3, 14, 15, 16],
  .clique [1, 5, 7, 15, 16],
  .clique [1, 5, 13, 14, 15],
  .clique [1, 5, 13, 15, 16],
  .clique [1, 5, 14, 15, 16],
  .clique [1, 6, 13, 15, 16],
  .clique [1, 6, 14, 15, 16],
  .clique [2, 3, 13, 15, 16],
  .clique [2, 3, 14, 15, 16],
  .clique [2, 5, 7, 15, 16],
  .clique [2, 5, 13, 15, 16],
  .clique [2, 5, 14, 15, 16],
  .clique [2, 6, 7, 15, 16],
  .clique [2, 6, 13, 14, 15],
  .clique [2, 6, 13, 15, 16],
  .clique [2, 6, 14, 15, 16],
  .clique [3, 5, 7, 15, 16],
  .clique [3, 5, 13, 15, 16],
  .clique [3, 5, 14, 15, 16],
  .clique [3, 6, 7, 15, 16],
  .clique [3, 6, 13, 15, 16],
  .clique [3, 6, 14, 15, 16],
  .clique [5, 6, 7, 8, 9],
  .clique [5, 6, 7, 8, 10],
  .clique [5, 6, 7, 8, 16],
  .clique [5, 6, 7, 15, 16],
  .maxDeg 1 [0, 2, 3, 4, 5, 10, 15, 16],
  .maxDeg 1 [0, 2, 3, 4, 5, 14, 15, 16],
  .maxDeg 1 [0, 2, 3, 4, 9, 10, 15, 16],
  .maxDeg 1 [0, 2, 3, 5, 7, 12, 14, 15],
  .maxDeg 1 [0, 2, 3, 5, 9, 12, 13, 14],
  .maxDeg 1 [0, 2, 3, 5, 9, 12, 13, 15],
  .maxDeg 1 [0, 2, 3, 5, 9, 12, 14, 16],
  .maxDeg 1 [0, 2, 3, 5, 9, 13, 14, 15],
  .maxDeg 1 [0, 2, 3, 5, 10, 13, 14, 15],
  .maxDeg 1 [0, 2, 3, 5, 12, 13, 14, 15],
  .maxDeg 1 [0, 2, 3, 5, 13, 14, 15, 16],
  .maxDeg 1 [0, 2, 3, 6, 9, 10, 12, 13],
  .maxDeg 1 [0, 2, 3, 6, 9, 10, 12, 14],
  .maxDeg 1 [0, 2, 3, 6, 9, 10, 13, 15],
  .maxDeg 1 [0, 2, 3, 6, 9, 10, 14, 15],
  .maxDeg 1 [0, 2, 3, 6, 9, 10, 15, 16],
  .maxDeg 1 [0, 2, 3, 6, 9, 12, 13, 14],
  .maxDeg 1 [0, 2, 3, 6, 9, 12, 14, 15],
  .maxDeg 1 [0, 2, 3, 6, 9, 13, 14, 15],
  .maxDeg 1 [0, 2, 3, 6, 9, 13, 15, 16],
  .maxDeg 1 [0, 2, 3, 6, 9, 14, 15, 16],
  .maxDeg 1 [0, 2, 3, 6, 10, 12, 13, 14],
  .maxDeg 1 [0, 2, 3, 6, 10, 13, 14, 15],
  .maxDeg 1 [0, 2, 3, 6, 10, 13, 15, 16],
  .maxDeg 1 [0, 2, 3, 6, 10, 14, 15, 16],
  .maxDeg 1 [0, 2, 3, 6, 13, 14, 15, 16],
  .maxDeg 1 [0, 2, 3, 9, 10, 12, 14, 16],
  .maxDeg 1 [0, 2, 3, 9, 10, 13, 15, 16],
  .maxDeg 1 [0, 2, 3, 9, 10, 14, 15, 16],
  .maxDeg 1 [0, 2, 3, 9, 12, 13, 14, 16],
  .maxDeg 1 [0, 2, 3, 9, 13, 14, 15, 16],
  .maxDeg 1 [0, 2, 3, 10, 12, 13, 14, 15],
  .maxDeg 1 [0, 2, 3, 10, 12, 13, 14, 16],
  .maxDeg 1 [0, 2, 3, 10, 12, 13, 15, 16],
  .maxDeg 1 [0, 2, 3, 10, 13, 14, 15, 16],
  .maxDeg 2 [0, 1, 3, 4, 5, 8, 15, 16],
  .maxDeg 2 [0, 1, 3, 4, 8, 9, 10, 15],
  .maxDeg 2 [0, 1, 3, 4, 8, 9, 10, 16],
  .maxDeg 2 [0, 1, 3, 4, 8, 9, 13, 16],
  .maxDeg 2 [0, 1, 3, 4, 8, 9, 14, 16],
  .maxDeg 2 [0, 1, 3, 4, 8, 9, 15, 16],
  .maxDeg 2 [0, 1, 3, 4, 8, 10, 11, 16],
  .maxDeg 2 [0, 1, 3, 4, 8, 10, 13, 15],
  .maxDeg 2 [0, 1, 3, 4, 8, 10, 13, 16],
  .maxDeg 2 [0, 1, 3, 4, 8, 10, 15, 16],
  .maxDeg 2 [0, 1, 3, 4, 8, 11, 13, 16],
  .maxDeg 2 [0, 1, 3, 4, 8, 13, 14, 15],
  .maxDeg 2 [0, 1, 3, 4, 8, 13, 14, 16],
  .maxDeg 2 [0, 1, 3, 4, 8, 13, 15, 16],
  .maxDeg 2 [0, 1, 3, 4, 8, 14, 15, 16],
  .maxDeg 2 [0, 1, 3, 4, 9, 10, 15, 16],
  .maxDeg 2 [0, 1, 3, 5, 6, 8, 13, 14],
  .maxDeg 2 [0, 1, 3, 5, 8, 9, 10, 13],
  .maxDeg 2 [0, 1, 3, 5, 9, 10, 13, 15],
  .maxDeg 2 [0, 1, 3, 5, 9, 10, 14, 15],
  .maxDeg 2 [0, 1, 3, 5, 9, 12, 13, 14],
  .maxDeg 2 [0, 1, 3, 5, 9, 12, 13, 15],
  .maxDeg 2 [0, 1, 3, 5, 9, 12, 13, 16],
  .maxDeg 2 [0, 1, 3, 5, 9, 13, 14, 15]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g3checked4 : g3rows4.all (fun r => r.checked 4131253619776) = true := by decide +kernel

private def g3rows5 : List Row := [
  .maxDeg 2 [0, 1, 3, 5, 10, 13, 14, 15],
  .maxDeg 2 [0, 1, 3, 5, 12, 13, 15, 16],
  .maxDeg 2 [0, 1, 3, 5, 13, 14, 15, 16],
  .maxDeg 2 [0, 1, 3, 6, 8, 9, 10, 13],
  .maxDeg 2 [0, 1, 3, 6, 8, 9, 10, 14],
  .maxDeg 2 [0, 1, 3, 6, 9, 10, 12, 13],
  .maxDeg 2 [0, 1, 3, 6, 9, 10, 12, 15],
  .maxDeg 2 [0, 1, 3, 6, 9, 12, 13, 14],
  .maxDeg 2 [0, 1, 3, 6, 9, 12, 13, 15],
  .maxDeg 2 [0, 1, 3, 6, 9, 13, 14, 15],
  .maxDeg 2 [0, 1, 3, 6, 10, 12, 13, 14],
  .maxDeg 2 [0, 1, 3, 6, 10, 13, 14, 15],
  .maxDeg 2 [0, 1, 3, 6, 12, 13, 14, 15],
  .maxDeg 2 [0, 1, 3, 6, 13, 14, 15, 16],
  .maxDeg 2 [0, 1, 3, 8, 9, 10, 13, 16],
  .maxDeg 2 [0, 1, 3, 8, 9, 10, 14, 16],
  .maxDeg 2 [0, 1, 3, 8, 9, 13, 14, 16],
  .maxDeg 2 [0, 1, 3, 8, 10, 13, 14, 16],
  .maxDeg 2 [0, 1, 3, 9, 10, 13, 14, 15],
  .maxDeg 2 [0, 1, 3, 9, 10, 13, 15, 16],
  .maxDeg 2 [0, 1, 3, 9, 10, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 5, 8, 9, 15],
  .maxDeg 3 [0, 1, 2, 4, 5, 8, 14, 15],
  .maxDeg 3 [0, 1, 2, 4, 5, 8, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 5, 9, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 5, 10, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 5, 13, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 5, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 6, 8, 9, 10],
  .maxDeg 3 [0, 1, 2, 4, 6, 8, 9, 15],
  .maxDeg 3 [0, 1, 2, 4, 6, 8, 9, 16],
  .maxDeg 3 [0, 1, 2, 4, 6, 8, 10, 15],
  .maxDeg 3 [0, 1, 2, 4, 6, 8, 10, 16],
  .maxDeg 3 [0, 1, 2, 4, 6, 8, 13, 15],
  .maxDeg 3 [0, 1, 2, 4, 6, 8, 13, 16],
  .maxDeg 3 [0, 1, 2, 4, 6, 8, 14, 15],
  .maxDeg 3 [0, 1, 2, 4, 6, 8, 14, 16],
  .maxDeg 3 [0, 1, 2, 4, 6, 8, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 8, 9, 10, 15],
  .maxDeg 3 [0, 1, 2, 4, 8, 9, 10, 16],
  .maxDeg 3 [0, 1, 2, 4, 8, 9, 12, 15],
  .maxDeg 3 [0, 1, 2, 4, 8, 9, 13, 15],
  .maxDeg 3 [0, 1, 2, 4, 8, 9, 13, 16],
  .maxDeg 3 [0, 1, 2, 4, 8, 9, 14, 15],
  .maxDeg 3 [0, 1, 2, 4, 8, 9, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 8, 10, 13, 15],
  .maxDeg 3 [0, 1, 2, 4, 8, 10, 13, 16],
  .maxDeg 3 [0, 1, 2, 4, 8, 10, 14, 15],
  .maxDeg 3 [0, 1, 2, 4, 8, 10, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 8, 13, 14, 15],
  .maxDeg 3 [0, 1, 2, 4, 8, 13, 14, 16],
  .maxDeg 3 [0, 1, 2, 4, 8, 13, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 8, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 9, 10, 15, 16],
  .maxDeg 3 [0, 1, 2, 4, 9, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 5, 8, 9, 10, 13],
  .maxDeg 3 [0, 1, 2, 5, 8, 9, 10, 14],
  .maxDeg 3 [0, 1, 2, 5, 8, 9, 13, 14],
  .maxDeg 3 [0, 1, 2, 5, 8, 10, 13, 14],
  .maxDeg 3 [0, 1, 2, 6, 7, 8, 14, 16],
  .maxDeg 3 [0, 1, 2, 6, 8, 9, 10, 13],
  .maxDeg 3 [0, 1, 2, 6, 8, 9, 10, 14],
  .maxDeg 3 [0, 1, 2, 6, 8, 9, 10, 15],
  .maxDeg 3 [0, 1, 2, 6, 8, 9, 10, 16],
  .maxDeg 3 [0, 1, 2, 6, 8, 9, 12, 16],
  .maxDeg 3 [0, 1, 2, 6, 8, 9, 13, 14],
  .maxDeg 3 [0, 1, 2, 6, 8, 9, 13, 16],
  .maxDeg 3 [0, 1, 2, 6, 8, 9, 14, 16],
  .maxDeg 3 [0, 1, 2, 6, 8, 9, 15, 16],
  .maxDeg 3 [0, 1, 2, 6, 8, 10, 12, 16],
  .maxDeg 3 [0, 1, 2, 6, 8, 10, 13, 14],
  .maxDeg 3 [0, 1, 2, 6, 8, 10, 13, 16],
  .maxDeg 3 [0, 1, 2, 6, 8, 10, 14, 15],
  .maxDeg 3 [0, 1, 2, 6, 8, 10, 14, 16],
  .maxDeg 3 [0, 1, 2, 6, 8, 10, 15, 16],
  .maxDeg 3 [0, 1, 2, 6, 8, 12, 13, 16],
  .maxDeg 3 [0, 1, 2, 6, 8, 12, 14, 16],
  .maxDeg 3 [0, 1, 2, 6, 8, 13, 14, 15],
  .maxDeg 3 [0, 1, 2, 6, 8, 13, 14, 16],
  .maxDeg 3 [0, 1, 2, 6, 8, 13, 15, 16],
  .maxDeg 3 [0, 1, 2, 6, 8, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 6, 9, 10, 12, 13],
  .maxDeg 3 [0, 1, 2, 6, 9, 10, 12, 14],
  .maxDeg 3 [0, 1, 2, 6, 9, 12, 13, 14],
  .maxDeg 3 [0, 1, 2, 6, 9, 12, 15, 16],
  .maxDeg 3 [0, 1, 2, 6, 9, 13, 14, 15],
  .maxDeg 3 [0, 1, 2, 6, 9, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 6, 10, 12, 13, 14],
  .maxDeg 3 [0, 1, 2, 6, 10, 12, 15, 16],
  .maxDeg 3 [0, 1, 2, 6, 10, 13, 14, 15],
  .maxDeg 3 [0, 1, 2, 6, 10, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 6, 12, 13, 15, 16],
  .maxDeg 3 [0, 1, 2, 6, 12, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 8, 9, 10, 12, 15],
  .maxDeg 3 [0, 1, 2, 8, 9, 10, 13, 15],
  .maxDeg 3 [0, 1, 2, 8, 9, 10, 13, 16],
  .maxDeg 3 [0, 1, 2, 8, 9, 10, 14, 15],
  .maxDeg 3 [0, 1, 2, 8, 9, 10, 14, 16],
  .maxDeg 3 [0, 1, 2, 8, 9, 10, 15, 16],
  .maxDeg 3 [0, 1, 2, 8, 9, 12, 15, 16]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g3checked5 : g3rows5.all (fun r => r.checked 4131253619776) = true := by decide +kernel

private def g3rows6 : List Row := [
  .maxDeg 3 [0, 1, 2, 8, 9, 13, 14, 15],
  .maxDeg 3 [0, 1, 2, 8, 9, 13, 14, 16],
  .maxDeg 3 [0, 1, 2, 8, 9, 13, 15, 16],
  .maxDeg 3 [0, 1, 2, 8, 9, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 8, 10, 12, 15, 16],
  .maxDeg 3 [0, 1, 2, 8, 10, 13, 14, 15],
  .maxDeg 3 [0, 1, 2, 8, 10, 13, 14, 16],
  .maxDeg 3 [0, 1, 2, 8, 10, 13, 15, 16],
  .maxDeg 3 [0, 1, 2, 8, 10, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 8, 12, 13, 14, 15],
  .maxDeg 3 [0, 1, 2, 8, 13, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 9, 10, 12, 13, 14],
  .maxDeg 3 [0, 1, 2, 9, 10, 13, 15, 16],
  .maxDeg 3 [0, 1, 2, 9, 10, 14, 15, 16],
  .maxDeg 3 [0, 1, 2, 9, 12, 13, 14, 16],
  .maxDeg 4 [0, 1, 2, 3, 5, 6, 11, 12],
  .maxDeg 4 [0, 1, 2, 5, 9, 11, 12, 13],
  .maxDeg 4 [0, 1, 2, 5, 9, 11, 12, 14],
  .maxDeg 4 [0, 1, 2, 5, 10, 11, 12, 13],
  .maxDeg 4 [0, 1, 2, 5, 10, 11, 12, 14],
  .maxDeg 4 [0, 1, 2, 5, 11, 12, 13, 14],
  .maxDeg 4 [0, 1, 2, 5, 11, 12, 13, 16],
  .maxDeg 4 [0, 1, 2, 5, 11, 12, 14, 16],
  .maxDeg 4 [0, 1, 2, 6, 7, 8, 9, 11],
  .maxDeg 4 [0, 1, 2, 6, 7, 9, 11, 12],
  .maxDeg 4 [0, 1, 2, 6, 7, 10, 11, 12],
  .maxDeg 4 [0, 1, 2, 6, 7, 11, 12, 14],
  .maxDeg 4 [0, 1, 2, 6, 8, 9, 10, 11],
  .maxDeg 4 [0, 1, 2, 6, 8, 9, 11, 12],
  .maxDeg 4 [0, 1, 2, 6, 8, 9, 11, 13],
  .maxDeg 4 [0, 1, 2, 6, 8, 9, 11, 14],
  .maxDeg 4 [0, 1, 2, 6, 8, 10, 11, 13],
  .maxDeg 4 [0, 1, 2, 6, 8, 10, 11, 14],
  .maxDeg 4 [0, 1, 2, 6, 9, 10, 11, 12],
  .maxDeg 4 [0, 1, 2, 6, 9, 10, 11, 13],
  .maxDeg 4 [0, 1, 2, 6, 9, 10, 11, 14],
  .maxDeg 4 [0, 1, 2, 6, 9, 11, 12, 13],
  .maxDeg 4 [0, 1, 2, 6, 9, 11, 12, 14],
  .maxDeg 4 [0, 1, 2, 6, 9, 11, 12, 16],
  .maxDeg 4 [0, 1, 2, 6, 10, 11, 12, 13],
  .maxDeg 4 [0, 1, 2, 6, 10, 11, 12, 14],
  .maxDeg 4 [0, 1, 2, 6, 10, 11, 12, 16],
  .maxDeg 4 [0, 1, 2, 6, 11, 12, 14, 16],
  .maxDeg 4 [0, 1, 2, 8, 9, 11, 13, 14],
  .maxDeg 4 [0, 1, 2, 8, 10, 11, 13, 14],
  .maxDeg 4 [0, 1, 2, 8, 11, 13, 14, 16],
  .maxDeg 4 [0, 1, 2, 9, 11, 12, 13, 14],
  .maxDeg 4 [0, 1, 2, 9, 11, 12, 13, 16],
  .maxDeg 4 [0, 1, 2, 9, 11, 12, 14, 16],
  .maxDeg 4 [0, 1, 2, 10, 11, 12, 13, 14],
  .maxDeg 4 [0, 1, 2, 10, 11, 12, 13, 16],
  .maxDeg 4 [0, 1, 2, 10, 11, 12, 14, 16],
  .maxDeg 4 [0, 1, 3, 5, 7, 8, 9, 11],
  .maxDeg 4 [0, 1, 3, 5, 7, 11, 12, 14],
  .maxDeg 4 [0, 1, 3, 5, 8, 9, 11, 13],
  .maxDeg 4 [0, 1, 3, 5, 8, 9, 11, 14],
  .maxDeg 4 [0, 1, 3, 5, 8, 10, 11, 13],
  .maxDeg 4 [0, 1, 3, 5, 8, 10, 11, 14],
  .maxDeg 4 [0, 1, 3, 5, 9, 11, 12, 13],
  .maxDeg 4 [0, 1, 3, 5, 9, 11, 12, 14],
  .maxDeg 4 [0, 1, 3, 5, 9, 11, 12, 15],
  .maxDeg 4 [0, 1, 3, 5, 10, 11, 12, 13],
  .maxDeg 4 [0, 1, 3, 5, 10, 11, 12, 14],
  .maxDeg 4 [0, 1, 3, 5, 11, 12, 13, 14],
  .maxDeg 4 [0, 1, 3, 5, 11, 12, 13, 15],
  .maxDeg 4 [0, 1, 3, 5, 11, 12, 14, 15],
  .maxDeg 4 [0, 1, 3, 5, 11, 12, 14, 16],
  .maxDeg 4 [0, 1, 3, 5, 11, 12, 15, 16],
  .maxDeg 4 [0, 1, 3, 6, 7, 8, 9, 11],
  .maxDeg 4 [0, 1, 3, 6, 7, 11, 12, 14],
  .maxDeg 4 [0, 1, 3, 6, 7, 11, 12, 15],
  .maxDeg 4 [0, 1, 3, 6, 8, 9, 11, 13],
  .maxDeg 4 [0, 1, 3, 6, 8, 9, 11, 14],
  .maxDeg 4 [0, 1, 3, 6, 8, 9, 11, 15],
  .maxDeg 4 [0, 1, 3, 6, 8, 10, 11, 13],
  .maxDeg 4 [0, 1, 3, 6, 8, 10, 11, 14],
  .maxDeg 4 [0, 1, 3, 6, 8, 11, 13, 14],
  .maxDeg 4 [0, 1, 3, 6, 9, 11, 12, 13],
  .maxDeg 4 [0, 1, 3, 6, 9, 11, 12, 14],
  .maxDeg 4 [0, 1, 3, 6, 9, 11, 12, 16],
  .maxDeg 4 [0, 1, 3, 6, 10, 11, 12, 13],
  .maxDeg 4 [0, 1, 3, 6, 10, 11, 12, 14],
  .maxDeg 4 [0, 1, 3, 6, 10, 11, 12, 16],
  .maxDeg 4 [0, 1, 3, 6, 11, 12, 13, 14],
  .maxDeg 4 [0, 1, 3, 6, 11, 12, 13, 15],
  .maxDeg 4 [0, 1, 3, 6, 11, 12, 14, 15],
  .maxDeg 4 [0, 1, 3, 7, 8, 10, 11, 13],
  .maxDeg 4 [0, 1, 3, 8, 9, 11, 13, 14],
  .maxDeg 4 [0, 1, 3, 8, 9, 11, 13, 16],
  .maxDeg 4 [0, 1, 3, 8, 9, 11, 14, 16],
  .maxDeg 4 [0, 1, 3, 8, 10, 11, 13, 14],
  .maxDeg 4 [0, 1, 3, 8, 10, 11, 13, 16],
  .maxDeg 4 [0, 1, 3, 8, 10, 11, 14, 16],
  .maxDeg 4 [0, 1, 3, 8, 11, 13, 14, 16],
  .maxDeg 4 [0, 1, 3, 9, 11, 12, 13, 14],
  .maxDeg 4 [0, 1, 3, 9, 11, 12, 13, 16],
  .maxDeg 4 [0, 1, 3, 9, 11, 12, 14, 16],
  .maxDeg 4 [0, 1, 3, 10, 11, 12, 13, 14],
  .maxDeg 4 [0, 1, 3, 10, 11, 12, 13, 16],
  .maxDeg 4 [0, 1, 3, 10, 11, 12, 14, 16]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g3checked6 : g3rows6.all (fun r => r.checked 4131253619776) = true := by decide +kernel

private def g3rows7 : List Row := [
  .maxDeg 4 [0, 1, 5, 9, 10, 11, 12, 14],
  .maxDeg 4 [0, 1, 6, 9, 11, 12, 13, 16],
  .maxDeg 4 [0, 1, 6, 9, 11, 12, 14, 16],
  .maxDeg 4 [0, 1, 6, 10, 11, 12, 13, 16],
  .maxDeg 4 [0, 1, 6, 10, 11, 12, 14, 16],
  .maxDeg 4 [0, 2, 3, 5, 6, 11, 12, 15],
  .maxDeg 4 [0, 2, 3, 5, 7, 8, 9, 11],
  .maxDeg 4 [0, 2, 3, 5, 8, 9, 11, 13],
  .maxDeg 4 [0, 2, 3, 5, 8, 9, 11, 14],
  .maxDeg 4 [0, 2, 3, 5, 8, 10, 11, 13],
  .maxDeg 4 [0, 2, 3, 5, 8, 10, 11, 14],
  .maxDeg 4 [0, 2, 3, 5, 8, 11, 13, 16],
  .maxDeg 4 [0, 2, 3, 5, 9, 10, 11, 16],
  .maxDeg 4 [0, 2, 3, 5, 9, 11, 12, 13],
  .maxDeg 4 [0, 2, 3, 5, 9, 11, 12, 14],
  .maxDeg 4 [0, 2, 3, 5, 10, 11, 12, 13],
  .maxDeg 4 [0, 2, 3, 5, 10, 11, 12, 14],
  .maxDeg 4 [0, 2, 3, 6, 7, 8, 9, 11],
  .maxDeg 4 [0, 2, 3, 6, 8, 9, 11, 13],
  .maxDeg 4 [0, 2, 3, 6, 8, 9, 11, 14],
  .maxDeg 4 [0, 2, 3, 6, 8, 10, 11, 13],
  .maxDeg 4 [0, 2, 3, 6, 8, 10, 11, 14],
  .maxDeg 4 [0, 2, 3, 6, 8, 11, 13, 14],
  .maxDeg 4 [0, 2, 3, 6, 8, 11, 13, 16],
  .maxDeg 4 [0, 2, 3, 6, 9, 11, 12, 13],
  .maxDeg 4 [0, 2, 3, 6, 9, 11, 12, 14],
  .maxDeg 4 [0, 2, 3, 6, 10, 11, 12, 13],
  .maxDeg 4 [0, 2, 3, 6, 10, 11, 12, 14],
  .maxDeg 4 [0, 2, 3, 7, 8, 9, 11, 13],
  .maxDeg 4 [0, 2, 3, 8, 9, 11, 13, 14],
  .maxDeg 4 [0, 2, 3, 8, 9, 11, 13, 16],
  .maxDeg 4 [0, 2, 3, 8, 9, 11, 14, 16],
  .maxDeg 4 [0, 2, 3, 8, 10, 11, 13, 14],
  .maxDeg 4 [0, 2, 3, 8, 10, 11, 13, 16],
  .maxDeg 4 [0, 2, 3, 8, 10, 11, 14, 16],
  .maxDeg 4 [0, 2, 3, 8, 11, 13, 14, 16],
  .maxDeg 4 [0, 2, 3, 9, 10, 11, 12, 13],
  .maxDeg 4 [0, 2, 3, 9, 11, 12, 13, 16],
  .maxDeg 4 [0, 2, 3, 10, 11, 12, 13, 14],
  .maxDeg 4 [0, 2, 3, 10, 11, 12, 13, 16],
  .maxDeg 4 [0, 2, 5, 9, 10, 11, 12, 14],
  .maxDeg 4 [0, 2, 6, 9, 11, 12, 13, 14],
  .maxDeg 5 [0, 1, 2, 3, 4, 6, 7, 8],
  .maxDeg 5 [0, 1, 2, 3, 6, 7, 8, 15],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 8, 9],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 8, 10],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 8, 13],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 8, 14],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 8, 15],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 8, 16],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 9, 10],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 9, 13],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 9, 14],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 9, 15],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 9, 16],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 10, 13],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 10, 14],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 10, 15],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 10, 16],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 13, 14],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 13, 15],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 13, 16],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 14, 15],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 14, 16],
  .maxDeg 5 [0, 1, 2, 4, 6, 7, 15, 16],
  .maxDeg 5 [0, 1, 2, 4, 7, 8, 9, 15],
  .maxDeg 5 [0, 1, 2, 4, 7, 8, 10, 15],
  .maxDeg 5 [0, 1, 2, 4, 7, 8, 13, 15],
  .maxDeg 5 [0, 1, 2, 4, 7, 8, 14, 15],
  .maxDeg 5 [0, 1, 2, 4, 7, 8, 15, 16],
  .maxDeg 5 [0, 1, 2, 4, 7, 9, 10, 15],
  .maxDeg 5 [0, 1, 2, 4, 7, 9, 13, 15],
  .maxDeg 5 [0, 1, 2, 4, 7, 9, 14, 15],
  .maxDeg 5 [0, 1, 2, 4, 7, 9, 15, 16],
  .maxDeg 5 [0, 1, 2, 4, 7, 10, 14, 15],
  .maxDeg 5 [0, 1, 2, 4, 7, 10, 15, 16],
  .maxDeg 5 [0, 1, 2, 4, 7, 13, 14, 15],
  .maxDeg 5 [0, 1, 2, 4, 7, 13, 15, 16],
  .maxDeg 5 [0, 1, 2, 4, 7, 14, 15, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 8, 9, 10],
  .maxDeg 5 [0, 1, 2, 6, 7, 8, 9, 13],
  .maxDeg 5 [0, 1, 2, 6, 7, 8, 9, 14],
  .maxDeg 5 [0, 1, 2, 6, 7, 8, 9, 15],
  .maxDeg 5 [0, 1, 2, 6, 7, 8, 9, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 8, 10, 13],
  .maxDeg 5 [0, 1, 2, 6, 7, 8, 10, 14],
  .maxDeg 5 [0, 1, 2, 6, 7, 8, 10, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 8, 13, 14],
  .maxDeg 5 [0, 1, 2, 6, 7, 8, 13, 15],
  .maxDeg 5 [0, 1, 2, 6, 7, 8, 14, 15],
  .maxDeg 5 [0, 1, 2, 6, 7, 9, 10, 15],
  .maxDeg 5 [0, 1, 2, 6, 7, 9, 10, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 9, 13, 15],
  .maxDeg 5 [0, 1, 2, 6, 7, 9, 13, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 9, 14, 15],
  .maxDeg 5 [0, 1, 2, 6, 7, 9, 14, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 9, 15, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 10, 13, 15],
  .maxDeg 5 [0, 1, 2, 6, 7, 10, 13, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 10, 14, 15]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g3checked7 : g3rows7.all (fun r => r.checked 4131253619776) = true := by decide +kernel

private def g3rows8 : List Row := [
  .maxDeg 5 [0, 1, 2, 6, 7, 10, 14, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 10, 15, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 13, 14, 15],
  .maxDeg 5 [0, 1, 2, 6, 7, 13, 15, 16],
  .maxDeg 5 [0, 1, 2, 6, 7, 14, 15, 16],
  .maxDeg 5 [0, 1, 2, 7, 8, 9, 13, 14],
  .maxDeg 5 [0, 1, 2, 7, 8, 9, 13, 16],
  .maxDeg 5 [0, 1, 2, 7, 8, 9, 14, 16],
  .maxDeg 5 [0, 1, 2, 7, 8, 9, 15, 16],
  .maxDeg 5 [0, 1, 2, 7, 8, 10, 13, 14],
  .maxDeg 5 [0, 1, 2, 7, 8, 10, 13, 16],
  .maxDeg 5 [0, 1, 2, 7, 8, 10, 14, 16],
  .maxDeg 5 [0, 1, 2, 7, 8, 13, 14, 16],
  .maxDeg 5 [0, 1, 2, 7, 9, 10, 13, 15],
  .maxDeg 5 [0, 1, 2, 7, 9, 10, 13, 16],
  .maxDeg 5 [0, 1, 2, 7, 9, 10, 14, 15],
  .maxDeg 5 [0, 1, 2, 7, 9, 10, 14, 16],
  .maxDeg 5 [0, 1, 2, 7, 9, 13, 14, 15],
  .maxDeg 5 [0, 1, 2, 7, 9, 13, 15, 16],
  .maxDeg 5 [0, 1, 2, 7, 9, 14, 15, 16],
  .maxDeg 5 [0, 1, 2, 7, 10, 13, 14, 15],
  .maxDeg 5 [0, 1, 2, 7, 10, 13, 15, 16],
  .maxDeg 5 [0, 1, 2, 7, 10, 14, 15, 16],
  .maxDeg 5 [0, 1, 2, 7, 13, 14, 15, 16],
  .maxDeg 5 [0, 1, 3, 4, 6, 7, 8, 9],
  .maxDeg 5 [0, 1, 3, 4, 6, 7, 8, 10],
  .maxDeg 5 [0, 1, 3, 4, 6, 7, 8, 12],
  .maxDeg 5 [0, 1, 3, 4, 6, 7, 8, 13],
  .maxDeg 5 [0, 1, 3, 4, 6, 7, 8, 14],
  .maxDeg 5 [0, 1, 3, 4, 6, 7, 8, 15],
  .maxDeg 5 [0, 1, 3, 4, 6, 7, 8, 16],
  .maxDeg 5 [0, 1, 3, 4, 6, 7, 9, 15],
  .maxDeg 5 [0, 1, 3, 4, 6, 7, 10, 15],
  .maxDeg 5 [0, 1, 3, 4, 6, 7, 13, 15],
  .maxDeg 5 [0, 1, 3, 4, 6, 7, 14, 15],
  .maxDeg 5 [0, 1, 3, 4, 6, 7, 15, 16],
  .maxDeg 5 [0, 1, 3, 4, 7, 8, 9, 15],
  .maxDeg 5 [0, 1, 3, 4, 7, 8, 10, 15],
  .maxDeg 5 [0, 1, 3, 4, 7, 8, 13, 15],
  .maxDeg 5 [0, 1, 3, 4, 7, 8, 14, 15],
  .maxDeg 5 [0, 1, 3, 4, 7, 8, 15, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 8, 9, 14],
  .maxDeg 5 [0, 1, 3, 6, 7, 8, 9, 15],
  .maxDeg 5 [0, 1, 3, 6, 7, 8, 9, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 8, 10, 15],
  .maxDeg 5 [0, 1, 3, 6, 7, 8, 10, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 8, 13, 15],
  .maxDeg 5 [0, 1, 3, 6, 7, 8, 13, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 8, 14, 15],
  .maxDeg 5 [0, 1, 3, 6, 7, 8, 15, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 9, 13, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 9, 14, 15],
  .maxDeg 5 [0, 1, 3, 6, 7, 9, 14, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 9, 15, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 10, 13, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 10, 14, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 13, 14, 15],
  .maxDeg 5 [0, 1, 3, 6, 7, 13, 15, 16],
  .maxDeg 5 [0, 1, 3, 6, 7, 14, 15, 16],
  .maxDeg 5 [0, 1, 3, 7, 8, 9, 10, 16],
  .maxDeg 5 [0, 1, 3, 7, 8, 9, 13, 14],
  .maxDeg 5 [0, 1, 3, 7, 8, 9, 13, 16],
  .maxDeg 5 [0, 1, 3, 7, 8, 9, 14, 16],
  .maxDeg 5 [0, 1, 3, 7, 8, 9, 15, 16],
  .maxDeg 5 [0, 1, 3, 7, 8, 10, 13, 14],
  .maxDeg 5 [0, 1, 3, 7, 8, 10, 13, 16],
  .maxDeg 5 [0, 1, 3, 7, 8, 10, 14, 16],
  .maxDeg 5 [0, 1, 3, 7, 8, 10, 15, 16],
  .maxDeg 5 [0, 1, 3, 7, 8, 13, 14, 16],
  .maxDeg 5 [0, 1, 3, 7, 8, 13, 15, 16],
  .maxDeg 5 [0, 1, 3, 7, 8, 14, 15, 16],
  .maxDeg 5 [0, 1, 3, 7, 10, 13, 15, 16],
  .maxDeg 5 [0, 1, 3, 7, 13, 14, 15, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 8, 9, 15],
  .maxDeg 5 [0, 1, 4, 6, 7, 8, 9, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 8, 10, 15],
  .maxDeg 5 [0, 1, 4, 6, 7, 8, 10, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 8, 13, 15],
  .maxDeg 5 [0, 1, 4, 6, 7, 8, 13, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 8, 14, 15],
  .maxDeg 5 [0, 1, 4, 6, 7, 8, 14, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 8, 15, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 9, 10, 15],
  .maxDeg 5 [0, 1, 4, 6, 7, 9, 10, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 9, 13, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 9, 14, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 9, 15, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 10, 13, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 10, 14, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 10, 15, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 13, 14, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 13, 15, 16],
  .maxDeg 5 [0, 1, 4, 6, 7, 14, 15, 16],
  .maxDeg 5 [0, 1, 4, 7, 8, 9, 15, 16],
  .maxDeg 5 [0, 1, 4, 7, 8, 10, 15, 16],
  .maxDeg 5 [0, 1, 4, 7, 8, 13, 15, 16],
  .maxDeg 5 [0, 1, 4, 7, 8, 14, 15, 16],
  .maxDeg 5 [0, 1, 6, 7, 8, 13, 15, 16],
  .maxDeg 5 [0, 1, 6, 7, 8, 14, 15, 16],
  .maxDeg 5 [0, 1, 6, 7, 9, 10, 13, 15]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g3checked8 : g3rows8.all (fun r => r.checked 4131253619776) = true := by decide +kernel

private def g3rows9 : List Row := [
  .maxDeg 5 [0, 1, 6, 7, 9, 10, 13, 16],
  .maxDeg 5 [0, 1, 6, 7, 9, 10, 14, 16],
  .maxDeg 5 [0, 1, 6, 7, 9, 13, 14, 15],
  .maxDeg 5 [0, 1, 6, 7, 9, 13, 15, 16],
  .maxDeg 5 [0, 1, 6, 7, 9, 14, 15, 16],
  .maxDeg 5 [0, 1, 6, 7, 10, 13, 15, 16],
  .maxDeg 5 [0, 1, 6, 7, 10, 14, 15, 16],
  .maxDeg 5 [0, 1, 6, 7, 13, 14, 15, 16],
  .maxDeg 5 [0, 1, 7, 8, 9, 13, 15, 16],
  .maxDeg 5 [0, 1, 7, 8, 9, 14, 15, 16],
  .maxDeg 5 [0, 1, 7, 8, 10, 13, 15, 16],
  .maxDeg 5 [0, 1, 7, 8, 10, 14, 15, 16],
  .maxDeg 5 [0, 1, 7, 8, 13, 14, 15, 16],
  .maxDeg 5 [0, 2, 3, 4, 6, 7, 8, 9],
  .maxDeg 5 [0, 2, 3, 4, 6, 7, 8, 10],
  .maxDeg 5 [0, 2, 3, 4, 6, 7, 8, 13],
  .maxDeg 5 [0, 2, 3, 4, 6, 7, 8, 14],
  .maxDeg 5 [0, 2, 3, 4, 6, 7, 8, 15],
  .maxDeg 5 [0, 2, 3, 4, 6, 7, 8, 16],
  .maxDeg 5 [0, 2, 3, 4, 7, 8, 9, 15],
  .maxDeg 5 [0, 2, 3, 4, 7, 8, 10, 15],
  .maxDeg 5 [0, 2, 3, 4, 7, 8, 13, 15],
  .maxDeg 5 [0, 2, 3, 4, 7, 8, 14, 15],
  .maxDeg 5 [0, 2, 3, 4, 7, 8, 15, 16],
  .maxDeg 5 [0, 2, 3, 6, 7, 8, 9, 16],
  .maxDeg 5 [0, 2, 3, 6, 7, 8, 10, 16],
  .maxDeg 5 [0, 2, 3, 6, 7, 9, 13, 16],
  .maxDeg 5 [0, 2, 3, 6, 7, 9, 14, 16],
  .maxDeg 5 [0, 2, 3, 6, 7, 10, 13, 16],
  .maxDeg 5 [0, 2, 3, 6, 7, 10, 14, 16],
  .maxDeg 5 [0, 2, 3, 6, 7, 13, 15, 16],
  .maxDeg 5 [0, 2, 3, 6, 7, 14, 15, 16],
  .maxDeg 5 [0, 2, 3, 7, 8, 9, 10, 13],
  .maxDeg 5 [0, 2, 3, 7, 8, 9, 13, 14],
  .maxDeg 5 [0, 2, 3, 7, 8, 9, 13, 16],
  .maxDeg 5 [0, 2, 3, 7, 8, 9, 14, 16],
  .maxDeg 5 [0, 2, 3, 7, 8, 9, 15, 16],
  .maxDeg 5 [0, 2, 3, 7, 8, 10, 13, 14],
  .maxDeg 5 [0, 2, 3, 7, 8, 10, 13, 16],
  .maxDeg 5 [0, 2, 3, 7, 8, 10, 14, 16],
  .maxDeg 5 [0, 2, 3, 7, 8, 10, 15, 16],
  .maxDeg 5 [0, 2, 3, 7, 8, 13, 14, 16],
  .maxDeg 5 [0, 2, 3, 7, 8, 13, 15, 16],
  .maxDeg 5 [0, 2, 3, 7, 8, 14, 15, 16],
  .maxDeg 5 [0, 2, 3, 7, 9, 10, 14, 16],
  .maxDeg 5 [0, 2, 3, 7, 9, 14, 15, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 8, 9, 15],
  .maxDeg 5 [0, 2, 4, 6, 7, 8, 9, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 8, 10, 15],
  .maxDeg 5 [0, 2, 4, 6, 7, 8, 10, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 8, 13, 15],
  .maxDeg 5 [0, 2, 4, 6, 7, 8, 13, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 8, 14, 15],
  .maxDeg 5 [0, 2, 4, 6, 7, 8, 14, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 8, 15, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 9, 10, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 9, 13, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 9, 14, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 10, 13, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 10, 14, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 10, 15, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 13, 14, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 13, 15, 16],
  .maxDeg 5 [0, 2, 4, 6, 7, 14, 15, 16],
  .maxDeg 5 [0, 2, 4, 7, 8, 9, 15, 16],
  .maxDeg 5 [0, 2, 4, 7, 8, 10, 15, 16],
  .maxDeg 5 [0, 2, 4, 7, 8, 13, 15, 16],
  .maxDeg 5 [0, 2, 4, 7, 8, 14, 15, 16],
  .maxDeg 5 [0, 2, 6, 7, 8, 9, 15, 16],
  .maxDeg 5 [0, 2, 6, 7, 8, 10, 15, 16],
  .maxDeg 5 [0, 2, 6, 7, 8, 13, 15, 16],
  .maxDeg 5 [0, 2, 6, 7, 8, 14, 15, 16],
  .maxDeg 5 [0, 2, 6, 7, 9, 10, 13, 16],
  .maxDeg 5 [0, 2, 6, 7, 9, 10, 14, 16],
  .maxDeg 5 [0, 2, 6, 7, 9, 13, 15, 16],
  .maxDeg 5 [0, 2, 6, 7, 9, 14, 15, 16],
  .maxDeg 5 [0, 2, 6, 7, 10, 13, 15, 16],
  .maxDeg 5 [0, 2, 6, 7, 10, 14, 15, 16],
  .maxDeg 5 [0, 2, 6, 7, 13, 14, 15, 16],
  .maxDeg 5 [0, 2, 7, 8, 9, 13, 15, 16],
  .maxDeg 5 [0, 2, 7, 8, 9, 14, 15, 16],
  .maxDeg 5 [0, 2, 7, 8, 10, 13, 15, 16],
  .maxDeg 5 [0, 2, 7, 8, 10, 14, 15, 16],
  .maxDeg 5 [0, 3, 4, 6, 7, 8, 9, 15],
  .maxDeg 5 [0, 3, 4, 6, 7, 8, 9, 16],
  .maxDeg 5 [0, 3, 4, 6, 7, 8, 10, 15],
  .maxDeg 5 [0, 3, 4, 6, 7, 8, 10, 16],
  .maxDeg 5 [0, 3, 4, 6, 7, 8, 13, 15],
  .maxDeg 5 [0, 3, 4, 6, 7, 8, 13, 16],
  .maxDeg 5 [0, 3, 4, 6, 7, 8, 14, 16],
  .maxDeg 5 [0, 3, 4, 6, 7, 8, 15, 16],
  .maxDeg 5 [0, 3, 4, 7, 8, 9, 15, 16],
  .maxDeg 5 [0, 3, 4, 7, 8, 10, 15, 16],
  .maxDeg 5 [0, 3, 4, 7, 8, 13, 15, 16],
  .maxDeg 5 [0, 3, 4, 7, 8, 14, 15, 16],
  .maxDeg 5 [0, 3, 6, 7, 8, 9, 15, 16],
  .maxDeg 5 [0, 3, 6, 7, 8, 10, 15, 16],
  .maxDeg 5 [0, 3, 6, 7, 8, 13, 15, 16],
  .maxDeg 5 [0, 3, 6, 7, 8, 14, 15, 16],
  .maxDeg 5 [0, 3, 7, 8, 9, 13, 15, 16]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g3checked9 : g3rows9.all (fun r => r.checked 4131253619776) = true := by decide +kernel

private def g3rows10 : List Row := [
  .maxDeg 5 [0, 3, 7, 8, 9, 14, 15, 16],
  .maxDeg 5 [0, 3, 7, 8, 10, 13, 15, 16],
  .maxDeg 5 [0, 3, 7, 8, 10, 14, 15, 16],
  .maxDeg 5 [0, 4, 6, 7, 8, 9, 15, 16],
  .maxDeg 5 [0, 4, 6, 7, 8, 10, 15, 16],
  .maxDeg 5 [0, 4, 6, 7, 8, 13, 15, 16],
  .maxDeg 5 [0, 4, 6, 7, 8, 14, 15, 16],
  .maxDeg 5 [0, 6, 7, 8, 9, 14, 15, 16],
  .maxDeg 5 [0, 6, 7, 8, 10, 14, 15, 16],
  .maxDeg 6 [0, 1, 2, 3, 4, 5, 7, 8],
  .maxDeg 6 [0, 1, 2, 3, 5, 7, 9, 10],
  .maxDeg 6 [0, 1, 2, 4, 5, 7, 8, 9],
  .maxDeg 6 [0, 1, 2, 4, 5, 7, 8, 10],
  .maxDeg 6 [0, 1, 2, 4, 5, 7, 8, 13],
  .maxDeg 6 [0, 1, 2, 4, 5, 7, 8, 14],
  .maxDeg 6 [0, 1, 2, 4, 5, 7, 8, 15],
  .maxDeg 6 [0, 1, 2, 4, 5, 7, 8, 16],
  .maxDeg 6 [0, 1, 2, 4, 5, 7, 9, 15],
  .maxDeg 6 [0, 1, 2, 4, 5, 7, 9, 16],
  .maxDeg 6 [0, 1, 2, 4, 5, 7, 14, 16],
  .maxDeg 6 [0, 1, 2, 4, 7, 8, 9, 15],
  .maxDeg 6 [0, 1, 2, 4, 7, 8, 10, 15],
  .maxDeg 6 [0, 1, 2, 4, 7, 8, 13, 15],
  .maxDeg 6 [0, 1, 2, 4, 7, 8, 14, 15],
  .maxDeg 6 [0, 1, 2, 5, 7, 8, 9, 13],
  .maxDeg 6 [0, 1, 2, 5, 7, 8, 9, 14],
  .maxDeg 6 [0, 1, 2, 5, 7, 8, 9, 16],
  .maxDeg 6 [0, 1, 2, 5, 7, 8, 10, 13],
  .maxDeg 6 [0, 1, 2, 5, 7, 8, 10, 14],
  .maxDeg 6 [0, 1, 2, 5, 7, 8, 10, 16],
  .maxDeg 6 [0, 1, 2, 5, 7, 9, 10, 16],
  .maxDeg 6 [0, 1, 2, 5, 7, 9, 13, 14],
  .maxDeg 6 [0, 1, 2, 5, 7, 13, 14, 16],
  .maxDeg 6 [0, 1, 2, 7, 8, 9, 10, 16],
  .maxDeg 6 [0, 1, 2, 7, 8, 9, 13, 14],
  .maxDeg 6 [0, 1, 2, 7, 8, 9, 13, 16],
  .maxDeg 6 [0, 1, 2, 7, 8, 9, 14, 16],
  .maxDeg 6 [0, 1, 2, 7, 8, 10, 13, 14],
  .maxDeg 6 [0, 1, 2, 7, 8, 10, 13, 16],
  .maxDeg 6 [0, 1, 2, 7, 8, 10, 14, 16],
  .maxDeg 6 [0, 1, 2, 7, 8, 13, 14, 15],
  .maxDeg 6 [0, 1, 2, 7, 8, 13, 14, 16],
  .maxDeg 6 [0, 1, 3, 4, 5, 7, 8, 9],
  .maxDeg 6 [0, 1, 3, 4, 5, 7, 8, 10],
  .maxDeg 6 [0, 1, 3, 4, 5, 7, 8, 13],
  .maxDeg 6 [0, 1, 3, 4, 5, 7, 8, 14],
  .maxDeg 6 [0, 1, 3, 4, 5, 7, 8, 15],
  .maxDeg 6 [0, 1, 3, 4, 5, 7, 8, 16],
  .maxDeg 6 [0, 1, 3, 4, 5, 7, 9, 10],
  .maxDeg 6 [0, 1, 3, 4, 5, 7, 9, 14],
  .maxDeg 6 [0, 1, 3, 4, 5, 7, 9, 15],
  .maxDeg 6 [0, 1, 3, 4, 5, 7, 9, 16],
  .maxDeg 6 [0, 1, 3, 4, 5, 7, 10, 13],
  .maxDeg 6 [0, 1, 3, 4, 5, 7, 10, 15],
  .maxDeg 6 [0, 1, 3, 4, 5, 7, 10, 16],
  .maxDeg 6 [0, 1, 3, 4, 5, 7, 13, 14],
  .maxDeg 6 [0, 1, 3, 4, 5, 7, 13, 15],
  .maxDeg 6 [0, 1, 3, 4, 5, 7, 13, 16],
  .maxDeg 6 [0, 1, 3, 4, 5, 7, 14, 15],
  .maxDeg 6 [0, 1, 3, 4, 5, 7, 14, 16],
  .maxDeg 6 [0, 1, 3, 4, 5, 7, 15, 16],
  .maxDeg 6 [0, 1, 3, 4, 7, 8, 9, 15],
  .maxDeg 6 [0, 1, 3, 4, 7, 8, 10, 15],
  .maxDeg 6 [0, 1, 3, 4, 7, 8, 13, 14],
  .maxDeg 6 [0, 1, 3, 4, 7, 8, 13, 15],
  .maxDeg 6 [0, 1, 3, 4, 7, 8, 14, 15],
  .maxDeg 6 [0, 1, 3, 4, 7, 8, 15, 16],
  .maxDeg 6 [0, 1, 3, 5, 7, 8, 9, 13],
  .maxDeg 6 [0, 1, 3, 5, 7, 8, 9, 14],
  .maxDeg 6 [0, 1, 3, 5, 7, 8, 9, 15],
  .maxDeg 6 [0, 1, 3, 5, 7, 8, 9, 16],
  .maxDeg 6 [0, 1, 3, 5, 7, 8, 10, 13],
  .maxDeg 6 [0, 1, 3, 5, 7, 8, 10, 14],
  .maxDeg 6 [0, 1, 3, 5, 7, 8, 10, 15],
  .maxDeg 6 [0, 1, 3, 5, 7, 8, 13, 15],
  .maxDeg 6 [0, 1, 3, 5, 7, 8, 14, 15],
  .maxDeg 6 [0, 1, 3, 5, 7, 8, 15, 16],
  .maxDeg 6 [0, 1, 3, 5, 7, 9, 10, 16],
  .maxDeg 6 [0, 1, 3, 5, 7, 10, 14, 15],
  .maxDeg 6 [0, 1, 3, 7, 8, 9, 10, 16],
  .maxDeg 6 [0, 1, 3, 7, 8, 9, 13, 14],
  .maxDeg 6 [0, 1, 3, 7, 8, 9, 13, 16],
  .maxDeg 6 [0, 1, 3, 7, 8, 9, 14, 16],
  .maxDeg 6 [0, 1, 3, 7, 8, 9, 15, 16],
  .maxDeg 6 [0, 1, 3, 7, 8, 10, 13, 14],
  .maxDeg 6 [0, 1, 3, 7, 8, 10, 13, 16],
  .maxDeg 6 [0, 1, 3, 7, 8, 10, 14, 16],
  .maxDeg 6 [0, 1, 3, 7, 8, 13, 14, 15],
  .maxDeg 6 [0, 1, 3, 7, 8, 13, 14, 16],
  .maxDeg 6 [0, 1, 4, 5, 7, 8, 9, 15],
  .maxDeg 6 [0, 1, 4, 5, 7, 8, 9, 16],
  .maxDeg 6 [0, 1, 4, 5, 7, 8, 10, 15],
  .maxDeg 6 [0, 1, 4, 5, 7, 8, 10, 16],
  .maxDeg 6 [0, 1, 4, 5, 7, 8, 12, 15],
  .maxDeg 6 [0, 1, 4, 5, 7, 8, 13, 15],
  .maxDeg 6 [0, 1, 4, 5, 7, 8, 13, 16],
  .maxDeg 6 [0, 1, 4, 5, 7, 8, 14, 15],
  .maxDeg 6 [0, 1, 4, 5, 7, 8, 14, 16],
  .maxDeg 6 [0, 1, 4, 5, 7, 8, 15, 16],
  .maxDeg 6 [0, 1, 4, 5, 7, 9, 10, 15]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g3checked10 : g3rows10.all (fun r => r.checked 4131253619776) = true := by decide +kernel

private def g3rows11 : List Row := [
  .maxDeg 6 [0, 1, 4, 5, 7, 13, 14, 16],
  .maxDeg 6 [0, 1, 4, 5, 7, 14, 15, 16],
  .maxDeg 6 [0, 1, 4, 7, 8, 9, 15, 16],
  .maxDeg 6 [0, 1, 4, 7, 8, 10, 15, 16],
  .maxDeg 6 [0, 1, 4, 7, 8, 13, 15, 16],
  .maxDeg 6 [0, 1, 4, 7, 8, 14, 15, 16],
  .maxDeg 6 [0, 1, 5, 7, 8, 9, 13, 15],
  .maxDeg 6 [0, 1, 5, 7, 8, 9, 14, 15],
  .maxDeg 6 [0, 1, 5, 7, 8, 9, 15, 16],
  .maxDeg 6 [0, 1, 5, 7, 8, 10, 13, 15],
  .maxDeg 6 [0, 1, 5, 7, 8, 10, 14, 15],
  .maxDeg 6 [0, 1, 5, 7, 8, 10, 15, 16],
  .maxDeg 6 [0, 1, 5, 7, 8, 13, 14, 15],
  .maxDeg 6 [0, 1, 5, 7, 8, 13, 15, 16],
  .maxDeg 6 [0, 1, 5, 7, 8, 14, 15, 16],
  .maxDeg 6 [0, 1, 5, 7, 9, 10, 13, 15],
  .maxDeg 6 [0, 1, 5, 7, 9, 10, 13, 16],
  .maxDeg 6 [0, 1, 5, 7, 9, 10, 14, 15],
  .maxDeg 6 [0, 1, 5, 7, 9, 10, 14, 16],
  .maxDeg 6 [0, 1, 5, 7, 9, 10, 15, 16],
  .maxDeg 6 [0, 1, 5, 7, 9, 13, 14, 15],
  .maxDeg 6 [0, 1, 5, 7, 10, 13, 14, 15],
  .maxDeg 6 [0, 1, 5, 7, 10, 13, 15, 16],
  .maxDeg 6 [0, 1, 5, 7, 13, 14, 15, 16],
  .maxDeg 6 [0, 2, 3, 4, 5, 7, 8, 9],
  .maxDeg 6 [0, 2, 3, 4, 5, 7, 8, 10],
  .maxDeg 6 [0, 2, 3, 4, 5, 7, 8, 13],
  .maxDeg 6 [0, 2, 3, 4, 5, 7, 8, 14],
  .maxDeg 6 [0, 2, 3, 4, 5, 7, 8, 15],
  .maxDeg 6 [0, 2, 3, 4, 5, 7, 8, 16],
  .maxDeg 6 [0, 2, 3, 4, 7, 8, 9, 15],
  .maxDeg 6 [0, 2, 3, 4, 7, 8, 10, 15],
  .maxDeg 6 [0, 2, 3, 4, 7, 8, 13, 14],
  .maxDeg 6 [0, 2, 3, 4, 7, 8, 13, 15],
  .maxDeg 6 [0, 2, 3, 4, 7, 8, 14, 15],
  .maxDeg 6 [0, 2, 3, 5, 7, 8, 9, 14],
  .maxDeg 6 [0, 2, 3, 5, 7, 8, 9, 15],
  .maxDeg 6 [0, 2, 3, 5, 7, 8, 9, 16],
  .maxDeg 6 [0, 2, 3, 5, 7, 8, 10, 14],
  .maxDeg 6 [0, 2, 3, 5, 7, 8, 10, 15],
  .maxDeg 6 [0, 2, 3, 5, 7, 8, 13, 15],
  .maxDeg 6 [0, 2, 3, 5, 7, 8, 14, 15],
  .maxDeg 6 [0, 2, 3, 5, 7, 9, 10, 13],
  .maxDeg 6 [0, 2, 3, 5, 7, 9, 10, 16],
  .maxDeg 6 [0, 2, 3, 7, 8, 9, 10, 16],
  .maxDeg 6 [0, 2, 3, 7, 8, 9, 13, 14],
  .maxDeg 6 [0, 2, 3, 7, 8, 9, 13, 16],
  .maxDeg 6 [0, 2, 3, 7, 8, 9, 14, 16],
  .maxDeg 6 [0, 2, 3, 7, 8, 9, 15, 16],
  .maxDeg 6 [0, 2, 3, 7, 8, 10, 13, 14],
  .maxDeg 6 [0, 2, 3, 7, 8, 10, 13, 16],
  .maxDeg 6 [0, 2, 3, 7, 8, 10, 14, 16],
  .maxDeg 6 [0, 2, 3, 7, 8, 13, 14, 15],
  .maxDeg 6 [0, 2, 3, 7, 8, 13, 14, 16],
  .maxDeg 6 [0, 2, 4, 5, 7, 8, 9, 13],
  .maxDeg 6 [0, 2, 4, 5, 7, 8, 9, 16],
  .maxDeg 6 [0, 2, 4, 5, 7, 8, 10, 16],
  .maxDeg 6 [0, 2, 4, 5, 7, 8, 13, 14],
  .maxDeg 6 [0, 2, 4, 5, 7, 8, 13, 16],
  .maxDeg 6 [0, 2, 4, 5, 7, 8, 14, 16],
  .maxDeg 6 [0, 2, 4, 5, 7, 13, 14, 16],
  .maxDeg 6 [0, 2, 4, 5, 7, 13, 15, 16],
  .maxDeg 6 [0, 2, 4, 7, 8, 9, 15, 16],
  .maxDeg 6 [0, 2, 4, 7, 8, 10, 15, 16],
  .maxDeg 6 [0, 2, 4, 7, 8, 13, 15, 16],
  .maxDeg 6 [0, 2, 4, 7, 8, 14, 15, 16],
  .maxDeg 6 [0, 2, 5, 7, 8, 9, 13, 15],
  .maxDeg 6 [0, 2, 5, 7, 8, 9, 15, 16],
  .maxDeg 6 [0, 2, 5, 7, 8, 10, 13, 15],
  .maxDeg 6 [0, 2, 5, 7, 8, 10, 15, 16],
  .maxDeg 6 [0, 2, 5, 7, 8, 13, 15, 16],
  .maxDeg 6 [0, 2, 5, 7, 8, 14, 15, 16],
  .maxDeg 6 [0, 2, 5, 7, 13, 14, 15, 16],
  .maxDeg 6 [0, 2, 7, 8, 9, 13, 15, 16],
  .maxDeg 6 [0, 2, 7, 8, 9, 14, 15, 16],
  .maxDeg 6 [0, 2, 7, 8, 10, 13, 14, 15],
  .maxDeg 6 [0, 2, 7, 8, 10, 13, 15, 16],
  .maxDeg 6 [0, 2, 7, 8, 10, 14, 15, 16],
  .maxDeg 6 [0, 2, 7, 8, 13, 14, 15, 16],
  .maxDeg 6 [0, 3, 4, 5, 7, 8, 9, 16],
  .maxDeg 6 [0, 3, 4, 5, 7, 8, 10, 16],
  .maxDeg 6 [0, 3, 4, 5, 7, 8, 13, 16],
  .maxDeg 6 [0, 3, 4, 5, 7, 8, 14, 16],
  .maxDeg 6 [0, 3, 4, 5, 7, 8, 15, 16],
  .maxDeg 6 [0, 3, 4, 7, 8, 9, 15, 16],
  .maxDeg 6 [0, 3, 4, 7, 8, 10, 15, 16],
  .maxDeg 6 [0, 3, 4, 7, 8, 13, 15, 16],
  .maxDeg 6 [0, 3, 4, 7, 8, 14, 15, 16],
  .maxDeg 6 [0, 3, 5, 7, 8, 9, 13, 15],
  .maxDeg 6 [0, 3, 5, 7, 8, 9, 15, 16],
  .maxDeg 6 [0, 3, 5, 7, 8, 10, 15, 16],
  .maxDeg 6 [0, 3, 5, 7, 8, 13, 15, 16],
  .maxDeg 6 [0, 3, 5, 7, 8, 14, 15, 16],
  .maxDeg 6 [0, 3, 7, 8, 9, 10, 15, 16],
  .maxDeg 6 [0, 3, 7, 8, 9, 13, 14, 16],
  .maxDeg 6 [0, 3, 7, 8, 9, 13, 15, 16],
  .maxDeg 6 [0, 3, 7, 8, 9, 14, 15, 16],
  .maxDeg 6 [0, 3, 7, 8, 10, 13, 14, 16],
  .maxDeg 6 [0, 3, 7, 8, 10, 13, 15, 16],
  .maxDeg 6 [0, 3, 7, 8, 10, 14, 15, 16]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g3checked11 : g3rows11.all (fun r => r.checked 4131253619776) = true := by decide +kernel

private def g3rows12 : List Row := [
  .maxDeg 6 [0, 5, 7, 8, 9, 13, 15, 16],
  .maxDeg 6 [0, 5, 7, 8, 10, 13, 15, 16],
  .maxDeg 6 [0, 5, 7, 8, 10, 14, 15, 16],
  .clique [1, 2, 3, 13, 14]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g3checked12 : g3rows12.all (fun r => r.checked 4131253619776) = true := by decide +kernel

private def g3rows : List Row := List.flatten [g3rows0, g3rows1, g3rows2, g3rows3, g3rows4, g3rows5, g3rows6, g3rows7, g3rows8, g3rows9, g3rows10, g3rows11, g3rows12]
private theorem g3checked : g3rows.all (fun r => r.checked 4131253619776) = true := by
  simp only [g3rows,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,g3checked0,g3checked1,g3checked2,g3checked3,g3checked4,g3checked5,g3checked6,g3checked7,g3checked8,g3checked9,g3checked10,g3checked11,g3checked12,Bool.and_self]

private def g3stream0 : List Nat := [
  0x6eb05000006ead4fc0006eac4f00006eaa4ec0006ea94d40006ea84cc0006ea54c80006ea44c40006ea34c00006ea14bc0006e9f4a00006e9e49c0006d694940006d683d40006d663980006d653600006d6431c0006c772c4002c41b494c74fd4b5281b000f549d490b82d4e0e6360c73412c31c0049d374e527000e63613631cd04b92c49c004d53334000074bb31cd0430c70012549d575612500159569270001b07d3f5294b06c0007d2751d4307c005214449c004f13b07c004941f008050201b3401b001405394f494000180902c0c540a64ed3c2c400360a629800074c72eca623d264a0a6000a626899420a6001274948f0001d4c52f074004c930074000741b07cb11e48f2647c4001b00153549400014d5313f001404f13c0013f4ed3b0015054555540005415454000358f301cf3000130651745c000c83338432,
  0x1e0002c4b1000b1b6c0006efbb680006efab640006ef9b580006ef8b440006ef6b400006ef5b3c0006ef4b380006ef3b300006ef2b2c0006ef1b280006ef0b240006eefb180006eedb140006eebb0c001e0780001bbaac2000b12c4002c4b10001bba6c00001bb9ebf0001bb9abc0001bb96ba0001bb92b90001bb8eb80001bb86b70001bb82b60001bb7eb50001bb7ab40001bb76b30001bb72b20001bb6eb10001bb6aac0001bb66aa0001bb5aa9000b12c40006ed1aa00006ed0a940006ecfa840006ecea7c0006ecca780006ecb5940006eca5900006ec95680006ec75640006ec65600006ec555c0006ec35540006ec25500006ec054c0006ebf5480006ebd5440006ebc5400006ebb53c0006eba5380006eb95340006eb85300006eb752c0006eb65280006eb55240006eb45200006eb351c0006eb25100006eb150c00,
  0xc24002c4b100326cbc00c9b2600309c2400c27090001bce32d0001bcdf2c0001bcdb2b0001bcd72a0001bcd3290001bccf28002dbc9c00b6f26002dbc9400b6edb0001bccb240001bcc7230001bcc3220001bcbf210001bcb7200001bcb31f0001bcaf1e0001bcab1d0001bca71c0001bca31b0001bc9f18000781e00006f26c5c0006f25c580006f24c540006f23c4c0006f22c480006f21c400006f20c3c0006f1fc2c0006f1ec28001e3090001bc77080001bc73070001bc6f060001bc6b050001bc67040001bc63030001bc5f020001bc5afe0001bc56fa0001bc52f90001bc4ef80001bc4af60001bc42f40001bc3ef30001bc3af20001bc2ef10001bc2af00001bc26ef0001bc22ed0001bc1eea0001bc1ae90001bc16e70001bc12e50001bc0ee40001bc0ae30001bc06e00001bc02de0001bbfedd0001bbfadc00078,
  0x29c853fc050001b01821080bc0381205c85364a7404260001b01808030230841e07cfe26c0f064850300003414214230001b0181d434210780d03c0926d0807c00204850641d0000802cfe02000028fe02cff411120300006c06014210789b048143200b0001b018080841c3fc091f813064a7028000341029c090001b018050841c1f80e040c802000058193200500006008050200acd0020000607c0902d360ac0c0a41d299234a4060012d4d00c0000b3412e4b00b0001d2992b02d2448c0b0012a4a40b000094e13a024004e53702400008050200a018094f541018005093e02400074bb0252b098234992026899018060008f4889a2640648121024001e47d1f0fe0180000c060240b0333407ca600c0006c210801c078bb1f47c1e499268fecd0004310c00103ccc004033200309cc000c2709000b12c4002c4b100309,
  0x2b87c000022ec8413450334a600003008a6264d5cc9061f0b8334ea1507c0000300b333fcb8298ea14454334a6000030088103410044d93d8e72690843099354552104a140ae268000085a154ae154000089a42ca62ec84134503349a0000216858334bb000032e1702e42b3545111c842980000c021f099334d5168502109a0000223c84144572b89900002130472b88f00002338af1987d00002424290ac79338af1987c0001b00c2b2e15455ec85907c5dd7b2dc2b000b42d9711f00001802494cd2b8531e40000c022e09111c493342b00003008ba0a4971705b338290001b00c29b1155548b81e5752d0290001b00c290ac792dac7560b82dd7e0a40000d7c5e9735f4b52e15a1e40000d795e1725d8b82d1590ac0006c0354ec12e17e5e4b70a40006c060841e070204891f030052f00e04881278260300003c1306405,
  0x5143907874274e936c420e40006c063a0da078210e49c0e40006c06110410782127441000068ae2989a22488c9329a948c006859f32d220000616453058193710709d9d66d9733e2c89ccc09c0006c0309c042e4d668da7191ab6a869484d3346f509c00b5ad13c8ee1cd21000d2350e9b30743a0690001b01802484270581951469078cf1b62389e2c4889d3a441330ca678270001b019f97e1f57d01e270a5289814880006dab6a9a768d21beed9351210001b34cd1bdd21000021a46633869000d939d0739c0006c060541a0782126c150001b018021f011070210347e2401d064f6480a63fc552104a140ae1f00000cd0354c84192000003267332e047144843400000c02354cdcc89a2e0c80001b0180d03c1e0849b03400124542109a0001b018110681c0847e044000089a03c130641a074903d87c298ff1548412850,
  0x7fa0180c1e270a22918561cb92bc794880006c0301802514db0789d1e8402bd259f67c2e5224c8d2454001ea02800a4289881e80006c06009453681e9e89c62989291131cc7a00003008d6338791080006c06009074a41e084333a5267f1f57e0742bca32949c49585454330001b0192a104130641e0849d1083332a709b0b01f4cc19121695983a0d17decf3c8330001b01856169a167d9603c130641c078cc1ea733f8b01f464484e834df70cca40cc007f0743a2da4852a0000301816064cf496709ce7635b322e5263a441330ca651290001b019f87d5f41d01e290a22718749800008cd2b8534900001802ccc2733444158394990536d2391a43910ce4892409c0006c067fa0180e04078a22909c605260001b018db0782190644274c9101a5348d4ba1240001b018db078211089d48c000180248e2d338440001b01802,
  0xfc3e3b0773c2151f076924e00f80000c060087c3f0e0bca483e47c0001b00c069395f3e497c387c0001b018da070215747f0e40006c0604019070211f810000393f8110ccf60643300015050f60e400044813d8100cc000a0221f0fe0341505085240f639c330e4272ec27000030e5073a87a7edfa7d9fd2e0e93a147510ee0e40000854144cd1e80006c0301802514390790535515370522e0a2cccdb2747a2bc769ee7c36a028011444d860e40006c06811fe80603288a40789c614a20001b00c060085115dff81606078b82b89c275804540000d043fd060e4333558f6358e359152e052144dc0cc0006ea6a9cd24540006c0600945154dc078560ce0480603270da288a4985872bc330001b018020114536c1e9889d2bc7a0cc0006c06050190782126c140008539c27490560cc394890548c42454270001b00c0600a04,
  0x2e86d450733c726ac4f80f80006ced28c77b6184608b745000159112ec553fd1100002370a112853210cd4111100056168a11580006c03018023f94507011040351f8d9038094211d298fb268b84010925911138360e4a233a338c5133e8f13e70dc50ed3d20c0d40006c030180203c130581a29c853fd1d298fb268b8401092584e0d4360e4a233a338c5133e8f13e473c34ed0d40006f263e0f7c45130020e834f13b726290000199c669986583e32cca8b8a20000600a350f8ce0e400018028c2368d0ce66996324360001b00c06009450e41c1d0da1fc351da493f0ce1ac3f380730d40000c060083e0d43633a4a9355e25c7c3e8efbcc733b4350001bbe30c3e07c0000667198658ca332470f80000c060082420cdb0e43e852130fcf1c987c3f0e4bda483dc390000301a4b57cf725ef61f00001876930e40fc0006c06,
  0x6008fc110ce366460f83e0001b00c0600849514a1070b83f90904410244a23fc0929c7e04c9100006008a22041329cfc110ce91646368db1d0a200006671966619a2cccc32a3f3f00001a44904c92cc0003c093644428800018854341f03c090e694a4c872186e24400008ce2345e180f40e40000c353a8363544c14884284fe0d8000d89a1250524436000a12cd090d80000c5413857244b3355000d40000c020cc3503414215113ec3615c4e150d5258b8cc83300003018022849a1484935496cc905458ff3f0362883933a318cd1d3e041330ca650360001b1dcfa3e6a94740006c06009450551e078130f8fc93e4b36874275632e86d454733c726ab0f73f00006ced28d141ded760cb64540000c06008fc3386b669986583f32cc9920fc000069243f380730fc0006c06008130694536c1e1d0da2703e33a4a58a45,
  0x370ce1ba6f9d0c91b800018cc32a6d1b80000c4b144962a0430001b00c063541c0847012c4723cdc284b8420fe42c3e044103a88503c390ea91a3e922186e2004610d05679a032c3a0001b018871b8822183a0f28ea4116328d16987734c3a000030088c258a8340513f8dc0541441c701c00000c022e0ae40ca80001b018a13a8dc4103e29c13289122a4702a09f9c66e0e83c458d132877698d31c000679a2331160001b01a729be742a01e084702744610d05679a032d120001b324d26907735105001a36a8c93f000018020fa288b221339a36a8c90f800018020f8ce88e278a891679a032c3e000c9329a824400019a369dab328cc87c3e000030d83e1504e15cb8258d540036000030f8d513052210a13f83e000030189121096414fecc80d05414284854183e448a704ca29d6762a0a91c03e000022bc7d338643d0a2,
  0x181204c20084bc0480006c030180251411040f60801f3fd1c298fb268b8cc8961304e284270d0d91d0be20cdb0f41f0001b018da0801c084bd1fc340d00006c030180209c3633a358c63344cfa3e6e5c37143c4ed25c73184f409c0006c060d86e080210e8ca2f8bd6dc742f0360001b019b26e9c070cc3084c52f0731b800715b93283a0001b01a2f8b8200843332cbd701bc2f8bc1d036001c56f8cc0cc00018028d2308ca36338276d9b932c270001b018c930c20085c5709be2f8bc3161609c0029c0904c8107c0006c0609c1c0791f0cc1d0d8703f8a607c1d0001b01911070213f810298ff024a71f8130d800018020d83a1b87008cfe0410d0741f29c0e3359b6759965d9533c86330caa341d00006a3e92324860000d050851c00000c021b9063fc96024ae120dc41010204a704c6e00006008cd10d9b6759965d95,
  0x8a22c884ce6edc63241f0001b01802514f60801c0a02429c01278bc0980e1f8010001b00c060080f068855142007cff470270f4012ec56404330dcbe1d0da1d83f3f4ce1ac010001b018021501906945080010cc372f874368760fcfd3386b004000186e0dc16064cf92e4e93cc932db40dc0006c0600816064db514201d0bd368370cccf9364a330ca6cc33001bd6e0c530c730dc00018330ea470cc0006c06009450b020078742f89d36c400b00006c0636820078212f49c0dc2c0001b00c06009010b545080a112496006363386e2f8742f5b96f8c3316070040006c060082d0a02c0900f04c01011450d8201ecce07e358c6334051d3e0f7106cdaa8be3c4ed81c01000031504e2e09640054000031644c148b8259000f40000c02334fb14c58370a1404270001b0181806820084bc0600006c0605c19080212f0170001b,
  0x278a114c47259032c82409cce0e83f100ca2f9d71d0bd09000160431240006c0301802514a608120258491384c3546d0d0d90cc740dcbe0d000018028b62b0d8ce1b40006c0301802514cd10c200701e11cdc47ca12e0a807d0142d0f090273383a0fc40328be751d72f0bd1d04900072760c91000006c06890200843f1c9d8774bd0f0d3347260fc00328cc74c3f0001b01a2087c200843a330be765dc2f0bd1d03a00072774cb0e80006c0689e2a88c2008427328cc2f9ce73cbc2f47409c0000c3a325df09cd61b427001d5744cb0e80006c06324c408021769de318bc1cc270001b018028b225886280802133826325df090be11824001d375ccb0980006cc9349dc1dcd4090000180207c2409cce71dc1098cc87c1f0000688e2709dbf710cb09c00328cc6d427001bb71cca09800018028aa20339bb71cca0900001802,
  0x1b0180251427080742f8db3a44509c0006c063a0da080210ecbd09c0000cd53ab320a42b0980000c023341f124a723d24370282583607c0006c060084909145370200a01f09c90338362990739d010dc262f83a3287475cbd07c0006c061c841080212f4e91d0370001b01802872288862551420100262f8c9119dc1a426001203a9070d80001a2c09c2700003144582e0340001b018220701e47c220001b0180e03c20084bc0380000c06008ff0d0240fc334062d8ac56338d5150360900006c0301802514d908033354bb0dcbe1d0da2f64290244914cc328ce7403300006008371d0db90e46910ce1b9db7591930c730dc002cccb7486e0001b01802514da08242914bd339db7591930c730dc0006c060086d0cd45082440dcda2f8740cc00168541b40000c521644c2e09640c3f0001b00c060094533420124dc07d01,
  0xb024265020d0dc148592e0240001b00c060094535420154dc14084090db2fa6297e600dcaf368d61a1ed380240001b019ee7c0747ac2030cc52f5ae0900007c26090a70e0282645915c9041cea07c00090282403a29920090004050739c330e80000ca70a0900e0d50d8540e00006c06008a62ed4549012080e741c160cc2b33c425a7322e8670e074795e32f4c6311b30e00006ce9486d53a0f2790380001b018330801e08474270bd3a0380cc0006c063a420084412f8330001b0182b080212f9e6795e32f4c530dd00ac0006c060ac20084bd791e2314c37482b000033642c0983f2648f1645229c962e028408270980006c03018020cd4529c200a09009c26354422985a0dd022f8291d1f07b9f1380e436a790980006c060ac20084bd7bded314c374837001db758c530c730ac0000c651b0b90a400cc86d0a42659426,
  0x1cc2400003098240a416afce52e46405800090290ace51ac24000033d0b91902b0001b018240b42e08021304742f428b26c5b0cd2351e00900006c060a0eb1cce33bd670a00006c061dd663bcdf1cc280000301802358ce3d4260001b018720b42e3007409824076ee59cec38c730900006c061dd66bb0f037c730980006ec5baec93b0f01cc240001b344d31dc1f0001b01abfad2baadab8b88160802135c1d350d22f9e01d0bd058001c8d3345e10740000c02308cd1b4bb3540c0000c0881d048170600e0048507cff29c28241060902609c3610c570040000853164ae09c0006c0301802514d508055098ae1288439d070cc2b09cbe1d1e578de82f4c630dae0980006c0609c20084bd6c1b130cc51cc27001e479de2318c36bc270000600a5896c5095e59968af210e741c33099745f0aa098002b4ab5c8260000336427,
  0x58330d8bf0f0ce3d4971845c0dcb9c001600006731ca735c80e8cc32e3e0f000018020d8ce8ea3d37ce31cc360001b0ec2d0b8040e0c10d0740a036cc72e3c8ee1cc360000672dc91c83a38ccb1ce3837c3b000068ee373243a0000609818038380cce53d45f26033000031786b25c3800006394f43d437000060cc2d0b83430472301ef7b4e337c750cc00019f07b8e337c750d00006c030cc360d339c28b925c5b0cc0006c03c3f3a2e49716c360001b01834080212f8740d8bd780d446f301cdf33b8340011a348737cb303c8360001b00c06008725582d0b8c00f034784cb46c751ccdf0d0000191a324731d4e30d00006c060b42e0a074304720b077598d337de11ccc938e3b0cc0006c06074d10802159de16b4bd38ccb1d0738e23e3782c0001b00c0240c16b52a8a86d3b4abd2e4240acf433867058000a0743c0ec,
  0xa431a88d30d800018360e8df38c750c00006c03018020c02d51820070e31ccdf59a390f09611cb82843a0b0c1330742f47f7815b34897c142c0001b00c061c82c0b42e07021303191d0972015c0b00006c0301802ccca83402d518200e83c304cc1d0bd27de0580d22e6e60f00006c03018720b02d0b81e084c0ae4742e49d5843c0001b019f07bdea080be2f4720e80006c030180259e378f02d5182037c3c258472e0a10d830304ca1d0822f55b780973531a0c00006c030184c11c4b1ca378682a0b42e07021284c00e8df85c302001d5730425c300001b00c0600b33340a80b546080360f0c13287427cbd581e02e4d4af03c000031c82a0b42e3003a1d1e1280d3586b92e43c0001b00c06009ee7b5ec7a5560b420304bd1c8360001b018331ccdf3b5660cc0006c0638cf159c330001b00c06008bb164a614d240b4a1,
  0x2d57f62c9d27074144001c4b62d18c1400006c03018021402d518200709623c470ecb8284c1c04301d0971fcbd56c3b0001b00c0600927af946340a80801e2e43012874270bd580500001b01820078212f89d5844a0002c0982c0004315c460001b00c060b0521303f2e0a125884408411cced598452c0e01902c000069e277378dd1d0450001b01813064f159c402c0e419041000069e277384e21d040000030182b0943a2788140838394f517c970f0000bc293943a000031ac642e42f000020dc6a1906b0e0af0ad030ac0006c03018020b5460cc200782c2b89923c30258311ccdf398363047482c9c2f56028cb00bc29349300b00006c720a82d0b8c01d20a2816128cb00bc29346a20d80006c060082d518e30801e59c7537c36304748249c2f560294b00c429351300c40006c061c82d0b81e084c01d208275612c0a5,
  0x6c060083303c1a5181cbf6fcb72ddc04980d8932556e5b08220074068001bc942496f0d80006c03018020c0165582e0954608074208bd56c310001b01820070212f88057016000163fc2c01c27154c201c0000c0625920418d5118070f0d63d4b03946801c0006c030183101cd63d4b00dab04c53f3b4f11cc070001b00c060082a0b9462e01e14833b86dfae6e6140b72d58b5fc9f274740d80000c06008312e0ae2865c979022c04119073380310001b018021482d0cd460801e0c0311ccdf39a5d0d8b0304742f49c580310000223cc2138482b82c0001b00c06009460301e058460b03c26c81338263d43bcc89625c615a96b3d2fdbfc950580006c032e4b81706725cf45414daed4e140b72d57f0ec0006c03018020b03d0cc3b33968147322588f8ea3d37ce31cc2c0001b00c062e4b80782111c965414daed4e140b7,
  0xc40014d0014c000085712c8c12c0006c030185814cd6ab5403d6a43b4f123873188e514c000085211c8c11c0006c06008535181e26c81408371a85e238530000614c4c148842850219698a6697a58681cce23847414c00374de1d068000030084e098311608c210522e0a1408680e4371a8580001b018021a02d0b946080775993caacf11cd181a4c135074780bd1a0001c9e134c690001b018020b42e518ed080733c567abeae46468304d21d1e02f46800072784d11a00006c060088d1785c1cced381661940006c06390f159c5c0000311c4c094b828453205020e4371a8580001b018020b42e0cd460812fa82a3a881d304d235074780bd14c0000c381449617c47130e5284330c4310001b00c060088d25d681440000c060083d230472e332068810f0390dcf5184971380006c03b82fdbf2dcb74970d8932556c0f000,
  0x1fc7404c0006c0600804518ae05c1c2310b04e839fe7ea06802381922c895b56e5b0801fd101d0040006f228885bc190001b018025181703826080130e48e058742f55b209e578cf13b72604c0006c0605820084be1c8bd789e43b4f11dc160001b018021a86ca2687a168b0c42d0b946080f4304cc32874780bd04c0000c061301205c0e2109640804a5682238b01745b3580400026010391a86c3d0040001b00c06008045582d0b94603c13064202385b2c284a1a88a2831304cc32874780bd0100006c0301802a729da6a9ba305215d560a82d0b8255180408031264a1304cc329e6780bd010001c8cb325e10c400008070c44d3084f1688c01c00008591348c1340000c020c4c23540c1b48c1202c2e10a0c40006c030180211c4b518b81601c14c960c45123c4c428d61886339433bfb02c17190d8932556e5b0801fc74,
  0xc4cc328c1780742f4200001b00c0600946258842a020079070582a1f4ce2bca2190211d0bd5809c78de53b8f21dc210001b018661904a080212f8722f5e2790ee3c8770840006c03018023d6689926a9982a518120782e35b322e82519cab2b4f45fd8b1d09c0a80006c061a831080213d0cc32874780bd0b80000c2a0b42e304120603135b322e825280ad2ad7f0a8001c4ac2a98c0940006c030180286e1c4061e8661a5582d0b946338200789b0c4cc328c1780742f4160001b00c0600a558766999e6b98e6551820030ce0b0990c4cc09c96328c141de0288bd1d013000020104d3084f1688c0100000c02010c2030d51508c0b048428b80100006c030180212c4751820070a12e0044003d258512b90b04d0a338390e060058742f55b1fde578cf23bb260100006c06008f5a2e8518687a24195181c3d08b2256e5b080,
  0x649936459007efac0cd2058000580f07109098070e0513945f03c0006c03018390dd681a86135897cc81c0001b01802139464381c0983304c07208381446f17c8084212380e41d4160000683e1137ce31d4130001ba8ea24bea0074d2351ac01c00048170600e01c0404c1e0580c0100006c0600a518625295a5494e505181e2b8b0094ad2ad7f62c9b2809c1d01e0002029827058160001b018020b546118200842c86e1c05a1986a1e204ce
]

private def g3exports0 : List (Nat × (Nat × Nat)) := [
  (49, 0xc00000000000000004000, 0x8800000000000),
  (278, 0x1000000000000121000, 0x400000000000000000),
  (242, 0x580000000000000020000000000c0000, 0x0),
  (26, 0x8000000, 0x0),
  (198, 0x0, 0x44008800000000000000000000820000),
  (215, 0x0, 0x48009000000000000000000001040000),
  (244, 0x0, 0x60000000000000000000000604100000),
  (292, 0x0, 0x6000c000000000000000000004100000),
  (295, 0x0, 0x8040000170000),
  (304, 0x0, 0x400000000000000000000004001b0000),
  (306, 0x0, 0x80000000000000000404000b0000),
  (308, 0x0, 0x80000010000000000004000b0000),
  (314, 0x0, 0x80020000000000000004000b0000),
  (322, 0x0, 0x40000000000000000008040000130000),
  (327, 0x0, 0x40000000000000000008040400030000),
  (328, 0x0, 0x40000000001000000000040400030000),
  (329, 0x0, 0x40000002000000000000040400030000),
  (330, 0x0, 0x40000002000000000008000400030000),
  (331, 0x0, 0x40000002001000000000000400030000),
  (333, 0x0, 0x80004001d0000),
  (334, 0x0, 0x10000000000004001d0000),
  (336, 0x0, 0x80000000000000000004001d0000),
  (669, 0x0, 0x80000000000000080004000d0000),
  (670, 0x0, 0x80020000000000000004000d0000),
  (676, 0x0, 0x40000000000000000000040400150000),
  (681, 0x0, 0x2001000000008000400050000),
  (683, 0x0, 0x40000000001000000008000400050000),
  (689, 0x0, 0x8002001000000000000400050000),
  (690, 0x0, 0x40000002001000000000000400050000),
  (692, 0x0, 0x40000000000000000000040400190000),
  (694, 0x0, 0x40000000000000000008000400190000),
  (699, 0x0, 0x40000002000000000000000400190000),
  (703, 0x0, 0x40008002000000000000000000190000),
  (705, 0x0, 0x40008000000000000000040400090000),
  (709, 0x0, 0x40008000000000000008000400110000),
  (713, 0x0, 0x40008000001000000000000400110000),
  (714, 0x0, 0x40008002000000000000000400110000),
  (717, 0x0, 0x40000000001000000008040000110000),
  (719, 0x0, 0x40000002000000000008040000110000),
  (729, 0x0, 0x40008002001000000000000000110000),
  (733, 0x0, 0x80000000000000000004001e0000),
  (738, 0x0, 0x80000000000000000404000e0000),
  (739, 0x0, 0x80000000000000080004000e0000),
  (742, 0x0, 0x80000010000000000004000e0000),
  (744, 0x0, 0x80020000000000000004000e0000),
  (745, 0x0, 0x8000000000000000040400160000),
  (748, 0x0, 0x40000000000000000000040400160000),
  (750, 0x0, 0x8000001000000000000400160000),
  (751, 0x0, 0x8002000000000000000400160000),
  (752, 0x0, 0x40000000000000000008040000160000),
  (753, 0x0, 0x40000000001000000000040400060000),
  (755, 0x0, 0x40008000000000000000040400060000),
  (757, 0x0, 0x40000000001000000008000400060000),
  (760, 0x0, 0x40000002001000000000000400060000),
  (772, 0x0, 0x400000020000000000000004001a0000),
  (773, 0x0, 0x400080000010000000000000001a0000),
  (774, 0x0, 0x400080000000000000080004000a0000),
  (775, 0x0, 0x400080020000000000000004000a0000),
  (778, 0x0, 0x40008000000000000000040400120000),
  (783, 0x0, 0x40008000000000000008000400120000),
  (785, 0x0, 0x40008002000000000000000400120000),
  (786, 0x0, 0x40008000001000000000040400020000),
  (788, 0x0, 0x8002001000000008000400020000),
  (789, 0x0, 0x40008000001000000008000400020000),
  (790, 0x0, 0x40008002000000000008000400020000),
  (119, 0x0, 0x40008002001000000000000000000000),
  (791, 0x0, 0x400000000000000000000404001c0000),
  (794, 0x0, 0x400000000000000000080004001c0000),
  (795, 0x0, 0x400000000010000000000004001c0000),
  (796, 0x0, 0x400000020000000000000004001c0000),
  (797, 0x0, 0x400080000000000000000404000c0000),
  (798, 0x0, 0x400080000000000000080004000c0000),
  (799, 0x0, 0x400080000010000000000004000c0000),
  (800, 0x0, 0x40008000000000000000040400140000),
  (801, 0x0, 0x40008000000000000008000400140000),
  (802, 0x0, 0x40008000001000000000000400140000),
  (803, 0x0, 0x40008002000000000000000400140000),
  (730, 0x0, 0x8040400000000),
  (804, 0x0, 0x8040400000000),
  (806, 0x0, 0x8040400000000),
  (807, 0x0, 0x40008000000000000008040400040000),
  (808, 0x0, 0x40000002001000000000040400040000),
  (809, 0x0, 0x40008000001000000000040400040000),
  (810, 0x0, 0x40008002000000000000040400040000),
  (811, 0x0, 0x40000002001000000008000400040000),
  (812, 0x0, 0x40008000001000000008000400040000),
  (805, 0x0, 0x8040400000000),
  (814, 0x0, 0x8040400000000),
  (176, 0x0, 0x8040400000000),
  (776, 0x0, 0x40008002001000000000000000000000),
  (815, 0x0, 0x40008002001000000000000000000000),
  (817, 0x0, 0x70034),
  (818, 0x0, 0x131804),
  (267, 0x0, 0x1c6200),
  (819, 0xf00000000000000, 0x4000000),
  (2, 0x0, 0x2000000000000000),
  (5, 0x4000000, 0x0),
  (1, 0x0, 0x1000000000000000),
  (8, 0x240001000, 0x80000000000000000),
  (9, 0x2c0000080, 0x834),
  (10, 0x280002100, 0x0),
  (7, 0x280002000, 0x234),
  (34, 0x220000800, 0x100000000000000000),
  (4, 0x2e0000000, 0x400000000000000034),
  (120, 0x600000000003000, 0x60008000000000000000000000100000),
  (124, 0x20000000000000000600000000003000, 0x40000000000000000000000000000000),
  (142, 0x200000000001000, 0x1400000000000000000000000000),
  (152, 0x200000120001080, 0x1000000000000000000000000000),
  (186, 0x400000000002000, 0xa000000000000000000000000000),
  (84, 0x200000000001000, 0xa000000000000000000000000000),
  (165, 0x400000120002080, 0x8000000000000000000000000000),
  (16, 0x80, 0x1000000000000000000),
  (153, 0x120000080, 0x4800000000000000000000000000),
  (12, 0x100, 0x80000000000000000),
  (199, 0x9000000000000600000120002080, 0x10034),
  (207, 0x8000000000000200000120000080, 0x1000000000000000000000110804),
  (287, 0x8000000000000600000120000080, 0x110834),
  (20, 0x100, 0x1000000000000000000),
  (67, 0x400000000002000, 0x4000000000000000000080105a30),
  (291, 0x4000000000000600000000003000, 0x8000000000000000000000000000),
  (65, 0x8000000000000000600000000043000, 0x8000000000000000000000100000),
  (19, 0x100, 0x800000000000000000),
  (121, 0x400000000002000, 0x2800000000000000000000000000),
  (15, 0x80, 0x800000000000000000),
  (123, 0x1000000000000020000100000, 0x40000000000000000008000400060000),
  (163, 0xa000000000000000000000080000, 0x400400800000400004300),
  (274, 0x1000800000000020000100000, 0x8000400060000),
  (85, 0x140000100, 0xc000000000000000000000000000),
  (275, 0x1400a0000000000000000100000a0100, 0x40000800000100000000000400051024),
  (276, 0x1400a0000000000000000100000a0100, 0x40000800200000000000000400051024),
  (284, 0x1000800000004000000100000, 0x40400050000),
  (52, 0x8000000000000400000460000000, 0x6000000000000000000000000034),
  (56, 0x20000000000001400500000000082800, 0x0),
  (161, 0x20000000000001400600000000083000, 0x0),
  (144, 0x1000800000000028000002000, 0x1000000000000000000080000230),
  (61, 0x400000000002000, 0x1000000000000000000080105a30),
  (251, 0x800000000020000002000, 0x8001000000000000000000080000230),
  (277, 0x1000000000004000000002000, 0x1000000000000000008080000230),
  (167, 0xc800000000000200000000000000, 0x110804),
  (66, 0xc000000000000300000000000000, 0x3000000000000000000000100804),
  (111, 0x220000900, 0x0),
  (17, 0x200, 0x100000000000000000),
  (22, 0x200, 0x800000000000000000),
  (23, 0x200, 0x1000000000000000000),
  (60, 0x300000000000000, 0x5000000000000000000000040034),
  (83, 0x8000000000000300000000000000, 0x6000000000000000000000040034),
  (72, 0x4000000000000300000000000000, 0x3000000000000000000000100804),
  (62, 0x300000000000000, 0x5000000000000000000000101804),
  (108, 0x300000000000000, 0x6000000000000000000000040034),
  (13, 0x200, 0x80000000000000000),
  (33, 0x300000000000000, 0xa0000000),
  (40, 0x200000000020000, 0x28000000000000000000000000000000),
  (38, 0x200000000001000, 0x9000000000000000000000000000),
  (0, 0x700000300000000, 0x800000000000034),
  (11, 0x1000000000000700000180002200, 0x34),
  (28, 0x1000000008040000040000, 0x8001000400000000000000000000030),
  (37, 0x8000000000000000400000000042000, 0x600100000),
  (39, 0x6000001400000000000000084000, 0x400800000600100000),
  (35, 0x6002001000000008040000084000, 0x400800000600100000),
  (51, 0x6000000000000000000000004000, 0x800000400800000200080180),
  (54, 0x10000000000001c00000000000084000, 0x600100000),
  (55, 0x100000000010000, 0x18000000000000000000000000000000),
  (50, 0xe000000000000000000000084000, 0x400800000600100000),
  (47, 0x6000000000000000000000004200, 0x8001000000000400800000200080180),
  (42, 0x1c00300000000084000, 0x8000000000000000000000600100804),
  (46, 0x200000000020000, 0x18000000000000000000000000000000),
  (57, 0xc00200000000024000, 0x8000000000000000000000000000000),
  (63, 0x6000000004000, 0x20004000000000400800000200100800),
  (64, 0xa000000000000002000000085000, 0x8004000000000400800000600100800),
  (68, 0x30000004000, 0x20004000000000400800000200100800),
  (69, 0x8000000000000300000000000000, 0x3000000000000000000000100804),
  (79, 0x1000000008040000020000, 0x4000800200000000000000000000024),
  (58, 0x40008000000001400300000000020000, 0x20000000000000000000000400140124),
  (43, 0x200000180001200, 0x400000000000000000000000000),
  (53, 0x1000000008040000010000, 0x2000400100000000000000000000014),
  (25, 0xe000000000000000000120014000, 0x400000000400800000600160014),
  (59, 0x100000000010000, 0x4000000000000000004001e0094),
  (80, 0x2000000000000000100000000010800, 0x600100000),
  (91, 0x3000a000000000000002000000084000, 0x600100000),
  (100, 0x2000a000000000000100000000084800, 0x8000000000000400800000600100000),
  (103, 0x1000800000000030000004000, 0x400800000000000000),
  (70, 0x100000000000800, 0x1800000000000000000000000000),
  (74, 0x100000000000800, 0x3000000000000000000000000000),
  (76, 0x100000000000800, 0x9000000000000000000000000000),
  (48, 0x800000004020000002000, 0x8001000400000000000000000000030),
  (24, 0x800000004020000000800, 0x2000400100000000000000000000014),
  (36, 0x800000004020000001000, 0x4000800200000000000000000000024),
  (29, 0x4000000000100200000140000000, 0x800000200106824),
  (3, 0x7000001e0000200, 0x800000600100034),
  (6, 0x40000, 0x80010000000000000000004001b0230),
  (18, 0x6000000000000000000000004000, 0x400400800000200080300),
  (27, 0x1c00500000000086800, 0x600120034),
  (14, 0xe000000001800700000120006880, 0x1400000000000800000600120334),
  (21, 0x40000, 0x80010000000000000000004001a2230)
]

private def g3stream1 : List Nat := [
  0x39ada30f59b0ce0270cc151370037ad8eda002c0c731dc78180575d03c10425a1d84e039cc216454272940031e15850271c30031cc79a1d64bac6053164a768400d88563934268400b031dc780902c0d03b5f45c106759e3988e2345d6835930ce0b0c9d68000b031cde8a7b7294b6adbd60be3016c68000c759e684c63286267800c759d680c63286267400d513a0031cc789026cdf38338cac6f29b304dd383ab59d78cc1604b21d370031cc7b61d74ba1345921d380036cd7f7bd65c21b75e1b93a4dd381c473181370031d709c3318ca189c20005812c88df40010f67bcc00108390f86f240dfb1800b031cc771edcf72dd11703ca6240dfce3281bc39df4eba92a61ab5d33005df93030ea40031cc7aa5308591387ea9800c78561287ea9400b031cc741b054060375fdef7e1b4c2bcea6b0ea5a92c61ff6b2148352aa4,
  0x1f8c1d38900d8863854c180cf4bad531ca711cef0031cdbc4e11ca753000c766e9c66f9c371180c8325ab3d400cb4ef1143c1bcef002c0c731dc78a630718d38ebdb8863bc9c11c49dbc60340c74b8ef0031e2e4a2cf32b37ca20031cc78c1d38a21bf2fcb76e298efdc0ba28800b031dc78ef06d1703c6034f134be9d3c0f51846b5414a20cef002c0c731dc791906c153246e18e76dd8f5002c0c771e13c4d06d173400f1912ea70ef3d4611ad4c528853bc00c74c53d4639df763d400b031cc74df0240b0340e24036218e1680bbb0e532a0a223c6123964180d3c4d2fa30a33e96328800b031d33c644ba8a294f958d64002c0c745d9506034f134be8b288fa590a2002c0c74cf1912ea24a43e56495000c765594e5695371180c93206194c00dc13a68000b031cc771ea92f3b1917041370d03f1bc8637da0cd88ba5008,
  0x8dce07d8fb0781c0b2bbb7c2820cce2682f070000b01806f17d6b681848f0b00033b5b2fae00c0830b000b031cc771e180033292f7e89c08e3614054308230031c00cfc098230b0d43085008c003bee1c5f5a2fc840b02c000c03483018485d6ae03bc00b031dc78a23bc7d3d43b0dc9b2414c37c7e682a68dcf4180c64b8d03cebbae8ced686128800b031dc78f345c0fb8717d6b6b7346c3cc00b031dc781b45cced6c0f186e01acf316d4a214f3002c0c74ca4bcd4950f4a669ab835b3d0000902395317d68bf2902d95000300a53483195000b031d8d8603192e342f9aaef8d6e37002c0c74ca4bcd4be6abbdf5b8d800b031d540eb0240e590a818047318d04b9a00030754150002c0c731d3292f540d429c4759000c2708c1b5b54000c76368dcc63286053000c731ed7cc10d4a626ceb3d400b031cc771e3bcdf3d73c,
  0x26cdfdedc25306d1b87f16c3000336ce0df0bc00c7828ca83b3807d0a000c731e0a0e026c371bcdfcda94d742c21c471349c0a000b031dc79301509c0b000b031cc787d0dc9026cdfce35da98eb08f6e1fa8d14ca70a000c704e11ca708c00b031cc74a20180b0341c078c1d38230db2d218e139c2833d2eb576631ca72ec5007000b031d180d30b12f771db320c96ac28002c0c731dc78a6240e10a0230b06033d2ebaf6631c872e84a08c00b031d02c0d34f654bcbbd902c0031d7f9f77e5fd7ef71180c8dbdcc0a000c771e94ddc76dda73b712e860d7b6f08c001173c0f06f37c1e0031cc78b93809b070c13d4e72181c002c0c771eca8371bcdf0715039c8807860319f84b89c3404707000b0164a7aecbb6ead6c1e002c0c731dc782300cc6189f84b8ca2701c308d01401c002c0c771e4c049148541880100c691fb59,
  0x26ceb0c000c731dc782f0240e4dc1c1a4b90c0e026ca2304e72183520c50274a8b0c1c002c0c731dc78a345c01040871419e674df2308f17450002c0c02b2c06b5da0a528d635448e23c6128c00b031dc782fca83745c090406f6799d37c8c23c5d275fc7e9f8310ca180a20031c078c1d44690db2d218e61a400c70a6240ea1a400c731dc787d0c0c11a6c3288352989b3ac30002c0c701820ca72984821ed1a0682b4368294a358d512388f184a2002c0c771e0bd170187f0406926c9d0d483140df6759e2308d1746900318db083002c0c731dc78eb45ca6040230d45037d9d6788c2345d5555624894180690031c1404a008a71a4611b48e46850002c0c740f040121b08d46c69002c0c7702ad2fface84dac0f0486c214831854a1b450002c0c731dc79c2ded1906c151b86d16c4a002c0c731dc782f0dc3b4641501890,
  0x70cf33bcdf23c8c1749dd515f574942486028c00b0193654cf34c643cc00b0192650cf34c643bc00c789b2fb73240a337ca30031d741d2745cfdd4b82d96c2f800b031dc781b45f731f6a603f3a1d06b1b05bdb941514711cc6028c006e9b934ccfc4c740003f10f2b240df0b000c7b78dcc7ddcb27240e90a000c731e2e4c1de07d0dc3b26c903a423002c0c731dc781c45d370a00f1a4b928cc108ce13a886cbb6d1a81c002c0c731d08ca23313029c4821ce6b4874da72e08c00c705008ce7380870b023002c0c70a3a0ee5ad88729c23120cc28c00b031c28cc2d8e78d78873304b28c00b031d4c0cca982c380a30032ccc8df28800c7137d7428078c128b1820f7c4e0280031c140a6a5036218a20031cc78b90a0c120c23140e0a502c21c280031cc78eb3842c21c4d11c9c20c00c731e08c7e1645329c500031cc78a6,
  0xc731dc782345c100acb90b09a2fb4826490ca327218e6384f33bc8f2305d270a74c02300373dc8902f800c78f437f282647ddcca326800c771e750be2e899002c0c771ede0ed45c7d040340c03528c2b3ccef23c8c17499271302a0835755f248941802b000eb38156554502509218099002c0c771e3d4fb45c0f040612306b0acfc1ff6e4c26899663384a8ddc99269630ac00c771e4685b27268996631f07a528fc002c0c741806c151b88f3ec7fdb93099e6598ce12a3773ec00c771e46c9c99e6598f763ec00b031dc7a2b8b22e8b63045c0f1ff761b07a1f0615286d3d400b031dc7874ce8df06c1545c0f1b46c16f6e38545504501cc71180a30031e0ec372409b3a4340031c08c28d642c28cf43d7720d3372186f3a0230031e2409bdccbe3d400c71756c7281bcec0d0a63d000b031dc78a302517043720d3372f86f,
  0x546e16d4351d2041c233c07b1823f318230031d90c621e423002c0c731dde4a20bc1c08c2bb18280b04626728c9c863a1a1d08d64c01c002c0c731dc787ddc8bec9ca63b34111930a98d611800b031dc782845c0f0106a37ce52f8280031cc771e0acb9078693044685dd3d082b002c0c77414c0d61404d3876e11800c731d20c1e1a5f08bcc10ac463582b002c0c771e20d1703ce5de06a01083002c0c731dc787d03c120d0c111b1a359300ac7e8b62e3a62c8af76cb87c1e86a4c8830005020c46002c0c771e4c07e270490ac00c731dc78060240b08c1eb1869307512682b85a158521774cbb2732611888cc4e13ccdf3f48fddc23002c0c731dc782b02d17040900db2d218f33bce123c8c1405d3f9301fcbb1302b0031c3042b0ac00b031dc7a66992627c22f9a5170402b27090ddf2d234f32680037ca31bc2b002c0,
  0x1307b180af31ccf0887c000d32c4cb0a87b0031cc771e1e40e2b4231e81e304e1afa348ce318ca35cfcdd360d9b64230031cc787d370341e800c7046d4445304790031cc787d3703b11800b031cc74232881e1a4c1d44e129abecb4df11a42922469273fdc4d836460a44d308c00c731e0180d1fcdd138490accb1809233cc7080460031d188c71809434c290ac00b031cc78a20bc7d370370ec9026cdf118e10acde08e8808c00128011402b0ac00c704813ca71280011aa6128f20ac4600023a98280ac460031d0ae4018a41328601c4464f9411ec2b002c0c747c1b80f0493d1846b11800c74c6180ca1ce449142b4f9451e42b002c0c746e1e80f048614f46b0ac00c704d12c4fafc28002c0c731dc791906c060340e45cde1fc0f08c611ad485094647d060a0f01f0608fcc608c00c76438f87a0a000b031cc771e4641b,
  0x2ec00c74c6180ca28cac2ee0b41cd91870b344a3002c0c76c149eb00488d344612ec00b00d841b0bab9ab348ac002c0c76b149126bf0123488c184a3000d9362fe19000b031cc771e3dc232fb72dcf74298dc386c60e46f38c6420e6a9ae6c9b49a34cda36c609f0cf08c00b0314360d99f49a002c0c731dc78dd1f849272348c6328cc7c368dba0083002c0b2e7e3607c002c0c747ca98834049a18a729cca3180cf190db36a7c190000681b268602ec634a8c42b06126800b031d4a0c5dc412185292a8bb00058158390f8180681b054d42406fc509a40ca318d2a320ac61c9a002c0c7528264c904929184aa28c00b031d9d674360d99f49a0031d1605920c629ca73264602bccf08883000c9320612640020c994106033ecdb30db3686320c00b027eb2ece360d918c990031d9d674dc4602c4d30a8830031cc787e3744e,
  0x1808f0031cc771e270dd12454111f47cdf27c739368dbbc85d000441807131ccf07444000d332c7309444000451101e2b41e002c0c731dc791726cdc04040d54372b46f394df274ac28c8f6759e2308d57c5d574be181a2248400031d328941899f318be0031d23c62824ca180be0a0db41f146c0d023c00b027fa88880a028000da41b146bcd02f800c74c6180be32a0d23cd4c52fb3648f001ad6b08e23d074948f000d841b0b6b0d42f800b031d28ef5aa2aa368d8818a30031d83208328c6180ac002c0c74a3180c618a093b4bbabca3002c0c74ca81a0d318642b2ad28c00b031cc771e45c060240b034dd2741103c101988a28d9e6748d2316127400c7455150a3188cb180be3b4ef81cdb41f14184cd28c00b031db06ae49c123348d6b8ef00106369aec52fd338ed002c0c7526492b1be8ce0488c184be000da36f17,
  0x31cc78dc08f2a118e008c00b031cc771e08c34380ff26f550dcad1bc2f288e537d05cb8491744e1e84081a0936e79b9f7d308230031cb22e830b7d1e800b031cba67a30b7d17400c72c7b98c2df44e002c0c76a9aa2aabd84081a0936c490031d360d983c40002c0c731dc78f71f7740dcad26c2f0d0a24144e124c2d8e79b22c7b24409046236c34002c0c76d4a1e85b4c409046236c4e002c0c7698a5a97b78409046236c490031d360d991c400031cc78dd08ce02709bd54540dcad1bc2f394cc08c00c787edd04e2b47a0bccc08c00c731e08ce00180d038ff1001e23c9c378521245417442d44c103400c731d28c5d1ec9d7d1f37c9f1da8861f0da36ecf17400c7328174c117400c7069c9c3eca086240e328c001a4ad1a4001109d1ec602bcc733c221ec00c72c637cc1243180d88627400c761182a0e841f5dc499,
  0xcfc22df4af08400b031c1358b6308741907a4c260031d31860329eb7b024c54d4621891350641c88b6024000d8366d80a08812824002c0c745816421189e77a0ca2ec60ae71210021002c0c74060240b3181103c101988a1a0602c4ca0a826091eb7b064a4310bc021c3c85294b62d484292bc08400c771e0bc06038ba3785713052c987f0d01ed37511a4ad0add8759d775437c54da36f0e0ac0033cd836460c44d30dc00110df0accb1809233cc70802b002c0c731dc7857161172e4dc0443f10c2ccac9038b600dc6232c600d12dbfb102accd18434002c0c771e4ac400fc3a10c1806c1545f0f0d12c2406f338aa628340031d1030a36cda79840000cd3386110000b031dc792b1605706d173186032c374b6feae4ab344610dc000d037c34d2344610dc00c74d8365ea0dc00b031db092cae0d2048aa184340034b0bc2f,
  0xbbe298a8da0a000c777136e280a000c731d004d3c502621c288a62a478c81b86109800c771e47117ced1d8a06b324610a000c7739bc62a360260031cc771ec60a20272f298ff37c242a026c54d3180289465094b3f09000b031d0a1210492318c8d310610a000b031d484c5dc4121852223028002c0c771e14d211543e0601a06c1545c060240b3401103cadcb4662286035026649932388d560260031dc78264841b45cd8b58d948e61234c818426002c0c731dc7921488634641b45e60230c918426002c0c74241645504012a3cd31833dcf88c2346109000b00cf180d3b5e92360d918c24002c0c731dc79172e4dc044430b334cac3fdd09038821d73602ac24318623298260caa2bd7008400b031d6017d60577044aa2c57209000b031dadf05c13030886279cda08800c74d8365ed08800c74210906279de832826180d0,
  0x3ff3b36cdaa8c230031cc771e3dc833fe348ce32cfcd9362d909000c731d0e4420fac62986f21890d30e3414837cdf47c87c36cdab3c23002c0c731dc791708cdc2e41140b34caf29dd03f0b0a92434cd48e24142108824189e80984a222d4a18db08800b029bba4db09800b031dc78247ac1b45cc6044ca5fd7e2acaa17824000242204aba2e636024002c0a1687360240031cc78cc374ba15c21002c0c731dc782f0180e035020ac21d441ed3469d5c240a0620986033f0c0a8db3e2267a4da3fea003400c731dc7b18cfcff9782a0031cc771e89e5f3dcff384280031cc771e0bc260180e3ff183e2268709909800c765e93c9909800c731d0902f218f80d8a62409d09b3a1d21d87e1e1b46ecec5b36cda222f209000c731d09801180cfc542821c2a8a91e3106e18426002c0c751cdc4c50491d1846b0a800b031da8428,
  0x6800060180031c70c543081b00018332a6068000bc18002c0c731dc791906c15002c0c731dc7b560bd190601a0541c034220782309902d374e1a4ad289050924f870ff3df1803400b031cc771e090180681b05751d34f7078d52b61d879d987c863fc36cec9036cd336aa3a80d633db809000b031cc771ec60180540f040ff42651941d994850090d609000c731d0a0c1098420fac60e66a240a6d306f218e3414260031cc771ed474d1a4ad289058d5f53fcf7384280031cc74c11083eb1839240a6d306f218e34166b9b26d7d49aa98db368d6b3c26002c0c731dc78dd08d02084bac984c1f9d8759d7754242183629b3b36cdaa8c230033f364d8b64240031cc771e08c243074e2b469289058c5f13fcf720c230031cc74420fac60e49029b4c1bc8638d0520df109000b031cc771e08cc1d38ad1a4a2414247c8e07cdf4,
  0x8f63c1dc7616826078001e01e084220ec350c01e0031cc782808d053dc2a0ac2c0d3731e423002c0c771e0d0154600f1c13f4f06b1c9be0d000b031d17dbc6ec7203c6b51034002c0c771e4607703c6392c6c6f5c03102c0031c0e43c3042b002c0c771e460781180f0a9401686b705bc1c42a002c0c771e4607703c6c6f5bf318ca9282a0031cc74238f23d1d87716826dcc45304230031c12c4f30828000245113f1c87017c260031cc748721ac409000c7078078210883bdccc108c00328c617c220031d8e2391d877168210031d8ea3b1d8771681e0001bc801cc8b21d28e22541b002c0c74e003c122571fd286a3941c00323d247525405d48b23a41b0031e3301a06c1c084ba70f62d7b1906800c731e3809c150473748739c1c0031cc781b381022eb62d7b1906c00c789c06c1b0031cc781aa9450c8cba384953acf7,
  0x1782c0031d0b2f3089de77cb32d05e08800c75e1788b42cc5e0b000c731e380192572002b4a37c21414ff0a8980b0300d32ad38423042a002c0c771e05518244105655b24c8d66c34002c0c745f65998664930408d57830002c0c771e46096042138488c6719a3242c002c0c731dc782a0b0302881546008040c3398871204d2495a570942319a0a800b031dc785115815460920415a570942319a0c000b031dc785915415460920415a570942319a0b000b031d6619665c102348c5802a0031cc7421806048149625c5c0b02acab67d38c108400b031cc753a128a60f131090c239c2c0015b578f924c5f0a800b031cc771e26c0f0402a0846508af3ca8353048639c210031d7fe00258971702a0031d80a0325897170210031cc7b23d24752540501f522c8df08c1e414f73a84a0ab510b0340d83c2981e0031d3ac1e12b51,
  0x1ac5a1b1ca6fcd633c4f0747103800725be33cd60744f1c4160031d95e581d87716814002c0c771e17c15460ca03c0e1ac5a1b1bd71cd33582513c73038006f1c634cd60944f1cc0e002c0c7416044104340a002c0c771e0251803ce00731f2541a1a80ad28d737c210240017cc8325a402c00c8f491d49501f52278d73a4df3ac1a08c09000060240b038d720075050b205895278e401800380e72f09505814002c0c741303c10420130031cc771e0bc170641446116c901b0681e0ab20c84b2c8808030950882c41502d37510d4ae0d8b05ed7c2a8ab5bc0c0016e5b4b42cc630d800b031d5d9785e979044b02acaa5c4350031d791e078de52ccb40b100314c45d173619852c42c0005f324c86102c0031cc771e461162e422414dc0b043318353297b5f0aa2ac5e08800c75ef7b8b42cc5e0d400b031d5e57a5d8112a8ab,
  0xc7f23d2407d489e35cdf038ec05341078199364e1d8770984f134d601c00b031dc79182e47d03c3a0e01433c1734db66d46c1ac5a05000b031dc78174600f168761adb70b8d6206ca05c00b000100c1c9eec535aa605c00b031d6c9b36d00f1ac6c16814002c0c771e4601a03c0e0781905c141c021088761ac63965c83140e0013f52c2408800b031dc79181dc0f9765a1b0c472021002c0c742b03c12c601c168761ac810b81e002c0c74821dc0f048331b01c000143c01b1c01c4f14909014002c0c747703c1218c6c1d8334ec8207000b031c0ac3c3ab18354d333c01a7eee2048753c1b0001717c1700329d0019002c0c771e0511803cf005c6b320631dd4d5382605c00b031d719bc715c43240f3586c18c4f1d826534170031dc7a4c96e5c3c4ee1d877168261c94e05000b031dc79182e47d03c3a0e00e3181432816,
  0xc731dc79182e74f0400517cc603814d1c8c55d5329c92164050019a6a0cf358201549205000b031cc771e0fc1546091040200388c5515229ca0b76e43340e002c0c75a868d9a69c0200cd00408d3380aa6ae45489f03800b031d32b32775e178b43d15675a9655a56830c59154940a4c02fe95b90d301400b031dc7b204632c03cd71a804cbb52c7c9ec6405ccf442e4040031d0680e01419791e0794c4315cb721c03584f0907306c05002c0c731dc7815460052e74f03cc6775dfd181405870219364d01d21c6b206f4722ac338050031dc783a4cd39055180586b05800b031dc7815004024608203ef31b032721bf728b81acd65996b13c714d41d3d8bdc58140031d17c05791e3794c9321c503800b031dc78a239353c6cb90374f0540c32880775e178805d0f4559d6a595690a0c316473094c02fea7bf8d301400c7475,
  0xd096232228959c314050031d358cf154162482007c183122525cb6314310580069cc518c962d42d06000058d305016002c0c771e0632510408460d6040e630f630d096232228959c314080031c16453158c229f1805c0035855b8ecab8892284a027d6205000b031cc771e0385f460100581434d9839997234c12315e0f8a603800c74933ea238909625c5c05800c74270a414af62525cb83243105000690c918cb72582d05000b031dc7b2510415021180400e0508c358e60c0c34e80e0031c15853cd4a7c601400197694d603800b031dc7918cd0b9260100f40b3180e328142305c235a966cd633c550809202c00c76208849625c5c03800b031dc785f460ca0400b2305c235a6660d634c550a49402c006959734cd60a4552500b002c0c731dc675301419791e078de5d400b314c46a99c69cd6b10d333cc1a3805002c0,
  0xb031d0040200c110491345401002c0c7401008110491444803002c0c74020441000d1144002002c0c74110410e43c03002c0c740103c10c6c0242d0c00800b031d03c104250a00800b031d0040200c1103c101948919c0d0bc1504c0a0100c004000180901c040174ad33522549e35c80c6404002c0c731dc78df2891835f210432e22c80014e80234205cd61572502ca1260e186e1886a1930746d0c05002c0c771ecdc0b05518040cf039906448c2345c02c00250d30500e002c0c758d63d8e0408d2305c02c00c7b44cccb902000b031cc771e4601a0400505c0b0640e02016398c10f8a6
]

private def g3exports1 : List (Nat × (Nat × Nat)) := [
  (0, 0x0, 0x0)
]

open OMA.R55Replay in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem g3refute (a : Nat → Bool)
    (hF : ∀ cl ∈ g3rows.map (fun r => r.clause 4131253619776), validCl a cl) : False := by
  have hU : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl := by simp
  have h0 := hU
  have hb0 := block_sound (depth := 10) (bits := 10) (mask := 1023) (perChunkM1 := 255) (steps := 600) (fuel := 40) (baseMask := 0x37ff77babeafeffb37fffffec6ffff75e62dffffe9bffdf7e78784000000efffc0000007e0d4e1ffffe00070a0c0ffffea01ca54fbffc1fffff7b00f00b01f0003b606ff82905b0177f37ffffd51fffffffffefffffbc0188fffff03001000fe40ececffffdfffffedffaf0937f1d251ffffffdffffffffbfcfffffcffbfffdff3fee0ff3ff5fffffbffffffdcfdc6849f7dbffffffff) (importMask := 0x0)
    (exports := g3exports0) (chunks := g3stream0) hF hU h0 (by decide +kernel)
  have h1 := append_valid h0 hb0
  have hb1 := block_sound (depth := 10) (bits := 10) (mask := 1023) (perChunkM1 := 255) (steps := 424) (fuel := 36) (baseMask := 0xec008ff741d5b0a4c880004139080d8b19d6000e76440a08187fffffffffd0003fffffffffeb1fa422bfffef7fff020015ffb5ab04003e0003f86ffaff5fe0fffc7ff906fdffadfe980c800002ae000000202b40a01c3fe7f08000fdffefff9ffff3d3080024000013c07cffd8bfbdaffffffebfe0ff83fdffbf3bffbd7bfbbfceffffeeedfbfffffffbeff423823ffffd8e5abb77049) (importMask := 0x3ffffffffffffffffffffffffffffffffffffffffffffffff)
    (exports := g3exports1) (chunks := g3stream1) hF hU h1 (by decide +kernel)
  obtain ⟨_, ⟨v, hv⟩⟩ := hb1 (0, 0) (by decide +kernel)
  simpa using hv

private def g4rows0 : List Row := [
  .maxDeg 11 [1, 8, 9, 10, 12, 13, 14, 16],
  .maxDeg 11 [2, 8, 9, 10, 12, 13, 14, 16],
  .maxDeg 11 [3, 8, 9, 10, 12, 13, 14, 16],
  .maxDeg 11 [4, 8, 9, 10, 12, 13, 14, 16],
  .maxDeg 11 [5, 8, 9, 10, 12, 13, 14, 16],
  .maxDeg 11 [6, 8, 9, 10, 12, 13, 14, 16],
  .maxDeg 15 [1, 2, 3, 7, 12, 13, 14, 16],
  .maxDeg 15 [1, 2, 4, 7, 12, 13, 14, 16],
  .maxDeg 15 [1, 2, 5, 7, 12, 13, 14, 16],
  .maxDeg 15 [1, 2, 6, 7, 12, 13, 14, 16],
  .maxDeg 15 [1, 3, 4, 7, 12, 13, 14, 16],
  .maxDeg 15 [1, 3, 5, 7, 12, 13, 14, 16],
  .maxDeg 15 [1, 3, 6, 7, 12, 13, 14, 16],
  .maxDeg 15 [1, 4, 5, 7, 12, 13, 14, 16],
  .maxDeg 15 [1, 4, 6, 7, 12, 13, 14, 16],
  .maxDeg 15 [1, 5, 6, 7, 12, 13, 14, 16],
  .maxDeg 15 [2, 3, 4, 7, 12, 13, 14, 16],
  .maxDeg 15 [2, 3, 5, 7, 12, 13, 14, 16],
  .maxDeg 15 [2, 3, 6, 7, 12, 13, 14, 16],
  .maxDeg 15 [2, 4, 5, 7, 12, 13, 14, 16],
  .maxDeg 15 [2, 4, 6, 7, 12, 13, 14, 16],
  .maxDeg 15 [2, 5, 6, 7, 12, 13, 14, 16],
  .maxDeg 15 [3, 4, 5, 7, 12, 13, 14, 16],
  .maxDeg 15 [3, 4, 6, 7, 12, 13, 14, 16],
  .maxDeg 15 [3, 5, 6, 7, 12, 13, 14, 16],
  .maxDeg 15 [4, 5, 6, 7, 12, 13, 14, 16],
  .indep [1, 2, 11, 15],
  .indep [1, 3, 11, 15],
  .indep [1, 4, 11, 15],
  .indep [1, 5, 11, 15],
  .indep [1, 6, 11, 15],
  .indep [2, 3, 11, 15],
  .indep [2, 4, 11, 15],
  .indep [2, 5, 11, 15],
  .indep [2, 6, 11, 15],
  .indep [3, 4, 11, 15],
  .indep [3, 5, 11, 15],
  .indep [3, 6, 11, 15],
  .indep [4, 5, 11, 15],
  .indep [4, 6, 11, 15],
  .indep [5, 6, 11, 15],
  .clique [0, 1, 2, 3, 4],
  .clique [0, 1, 2, 3, 5],
  .clique [0, 1, 2, 3, 6],
  .clique [0, 1, 2, 4, 5],
  .clique [0, 1, 2, 4, 6],
  .clique [0, 1, 2, 5, 6],
  .clique [0, 1, 3, 4, 5],
  .clique [0, 1, 3, 4, 6],
  .clique [0, 1, 3, 5, 6],
  .clique [0, 1, 4, 5, 6],
  .clique [0, 2, 3, 4, 5],
  .clique [0, 2, 3, 4, 6],
  .clique [0, 2, 3, 5, 6],
  .clique [0, 2, 4, 5, 6],
  .clique [0, 3, 4, 5, 6],
  .indep [3, 4, 6, 11],
  .indep [3, 5, 6, 11],
  .indep [4, 5, 6, 11]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g4checked0 : g4rows0.all (fun r => r.checked 3031741992000) = true := by decide +kernel

private def g4rows : List Row := List.flatten [g4rows0]
private theorem g4checked : g4rows.all (fun r => r.checked 3031741992000) = true := by
  simp only [g4rows,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,g4checked0,Bool.and_self]

private def g4stream0 : List Nat := [
  0x5440001040c32b2e687144d011bd826d62b000c286523cc2556001840a19db056d12c91e90a9500041066850d0e826e0237ab1a0002081840c914102cf8e2136815340014322305d4b000041040a19413323509b44fdf2d4400082061033a73287952058cbe426d03d54ac001041028a263619b8478ead2a000840a5451e3af580a00081c34109a15000429a30547c38279ebc563c003081432650a4bca000c28674e80050ca6480081944800102a78e001864d18003089228004191c400082a28600104430800206820800218fc0000429e7e000843af80010671e800208dbc,
  0x2084840c0c88b890e01b7e74080040c29212103258c1c4448681b0300041890d00e3f2a1c0030a242181e943000610286129c3a58a293482c1000104144a20e4c6c2866df1e5a1c0020818909181d1c342dc3800214312127df1e66300030824d192090480061064668384a412000820618a0e40f621f78b07000818b8c503001d3a0092f3a009382c009322a001040a18aab2c314a71a4de3f7c861ad24000820818c8c24f0fbe428d70c000c2868a254a58e28b00040c3104c584c14709a89000418638f8fb12c000820840b213af609b
]

private def g4exports0 : List (Nat × (Nat × Nat)) := [
  (0, 0x0, 0x0)
]

open OMA.R55Replay in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem g4refute (a : Nat → Bool)
    (hF : ∀ cl ∈ g4rows.map (fun r => r.clause 3031741992000), validCl a cl) : False := by
  have hU : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl := by simp
  have h0 := hU
  have hb0 := block_sound (depth := 7) (bits := 7) (mask := 127) (perChunkM1 := 255) (steps := 50) (fuel := 19) (baseMask := 0x7ffffffffffffff) (importMask := 0x0)
    (exports := g4exports0) (chunks := g4stream0) hF hU h0 (by decide +kernel)
  obtain ⟨_, ⟨v, hv⟩⟩ := hb0 (0, 0) (by decide +kernel)
  simpa using hv

private def g5rows0 : List Row := [
  .maxDeg 11 [1, 2, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [1, 3, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [1, 4, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [1, 5, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [1, 6, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [2, 3, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [2, 4, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [2, 5, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [2, 6, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [3, 4, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [3, 5, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [3, 6, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [4, 5, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [4, 6, 8, 9, 10, 12, 13, 14],
  .maxDeg 11 [5, 6, 8, 9, 10, 12, 13, 14],
  .maxDeg 15 [1, 2, 7, 10, 12, 13, 14, 16],
  .maxDeg 15 [1, 3, 7, 10, 12, 13, 14, 16],
  .maxDeg 15 [1, 4, 7, 10, 12, 13, 14, 16],
  .maxDeg 15 [1, 5, 7, 10, 12, 13, 14, 16],
  .maxDeg 15 [1, 6, 7, 10, 12, 13, 14, 16],
  .maxDeg 15 [2, 3, 7, 10, 12, 13, 14, 16],
  .maxDeg 15 [2, 4, 7, 10, 12, 13, 14, 16],
  .maxDeg 15 [2, 5, 7, 10, 12, 13, 14, 16],
  .maxDeg 15 [2, 6, 7, 10, 12, 13, 14, 16],
  .maxDeg 15 [3, 4, 7, 10, 12, 13, 14, 16],
  .maxDeg 15 [3, 5, 7, 10, 12, 13, 14, 16],
  .maxDeg 15 [3, 6, 7, 10, 12, 13, 14, 16],
  .maxDeg 15 [4, 5, 7, 10, 12, 13, 14, 16],
  .maxDeg 15 [4, 6, 7, 10, 12, 13, 14, 16],
  .maxDeg 15 [5, 6, 7, 10, 12, 13, 14, 16],
  .indep [1, 2, 11, 15],
  .indep [1, 3, 11, 15],
  .indep [1, 4, 11, 15],
  .indep [1, 5, 11, 15],
  .indep [1, 6, 11, 15],
  .indep [2, 3, 11, 15],
  .indep [2, 4, 11, 15],
  .indep [2, 5, 11, 15],
  .indep [2, 6, 11, 15],
  .indep [3, 4, 11, 15],
  .indep [3, 5, 11, 15],
  .indep [3, 6, 11, 15],
  .indep [4, 5, 11, 15],
  .indep [4, 6, 11, 15],
  .indep [5, 6, 11, 15],
  .clique [0, 1, 2, 3, 4],
  .clique [0, 1, 2, 3, 5],
  .clique [0, 1, 2, 3, 6],
  .clique [0, 1, 2, 4, 5],
  .clique [0, 1, 2, 4, 6],
  .clique [0, 1, 2, 5, 6],
  .clique [0, 1, 3, 4, 5],
  .clique [0, 1, 3, 4, 6],
  .clique [0, 1, 3, 5, 6],
  .clique [0, 1, 4, 5, 6],
  .clique [0, 2, 3, 4, 5],
  .clique [0, 2, 3, 4, 6],
  .clique [0, 2, 3, 5, 6],
  .clique [0, 2, 4, 5, 6],
  .clique [0, 3, 4, 5, 6],
  .indep [3, 4, 5, 6],
  .indep [3, 4, 5, 15],
  .indep [3, 4, 6, 15],
  .indep [3, 5, 6, 11],
  .indep [3, 5, 6, 15],
  .indep [4, 5, 6, 11],
  .indep [4, 5, 6, 15]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g5checked0 : g5rows0.all (fun r => r.checked 4129106136128) = true := by decide +kernel

private def g5rows : List Row := List.flatten [g5rows0]
private theorem g5checked : g5rows.all (fun r => r.checked 4129106136128) = true := by
  simp only [g5rows,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,g5checked0,Bool.and_self]

private def g5stream0 : List Nat := [
  0x8223204894fae7e01c0140890b47e012254ce1c007afca183674f427d2603d00a5f041036320487d2ae7c022bf8648e4c97287bf010c9c980b01878e811a43ec21809312480247258c1ea660080b4208468139f48c25802c5e1bf00f6145912a1bf265e4c054f40122c7168512311204c7d22f9400a183674f4289020a8840060e5110049810610411190253e91742000c38d488131f44be080142e14000f6094306ce9e890050b56f404008206c64090fa55d00045824cb9c92b150a82002891838fa140912ae920058f55200071c9e38008350c60064d438a00d9e183d4c4,
  0x82f9f007f1c8152c5e5345aa820d8c811a86b1c0051c3d4c440851346802147226a58512387a14a7d322631c02d08206c6469539f652c04b27258020c290a34a9cfb28e01530511c0a14681ab000912a7731c0030f1d19f4091830012a4295a24744712c0081a3e4284a913b9900058c5b2803d7f288152c5e2ad0a30744428902968f40428b2889a5a1448e428931f4ac6500864d689183a229712800d1eb228092b0187151d0233e91530860091939016ca18a6100082058f4e8d5203e918400050c1b3a7a03f521040d8c80fa548a173f000830a1684fa54c898c0010543f,
  0x5b0978052d82893e811244cbd7807ad80ae4c923b6008112d6cd80122675587143a52648f54c772005cc72740102a58b989cac5c53a60003143472944b503d6d380307e5268010347bd48a172572e400d1efa60080fca40002c7bd960038e5d280489001dc800e9d00751c01e74e80366c00f366c00f338400f3c7800f3b7600f376e00f33820163f28f802a7e51e804efca2e008df945a01ec7287a12d226a58e1eacf005a509c9600830a469539f42c9680292a42d56396802054b173128e8d1cb4f0050aca041f1952340d4e802860d9d3cf9584102e3203e952285c5000a,
  0x500837e4cb9c87258020c291a14a7d7320200a0106fc8160b3822c300952852f018028046340a00084163e5cc8ca16a06a10014020df923a14407152922654a5d0300500be101943d52f0400289532e9020014022460e88a5c0500057c006008953268d81082068f9918fa34e959010078a0502fc187947d1a24ccc08028f9f98029d2a6760401442896b73000a0512393223e852b10a00c142264d2b082068f9918fad5c9591400ac1871d28fad449a0ab00e60145e724c39a0830a3eb50ae4ac8a005e0830c3e8932e
]

private def g5exports0 : List (Nat × (Nat × Nat)) := [
  (0, 0x0, 0x0)
]

open OMA.R55Replay in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem g5refute (a : Nat → Bool)
    (hF : ∀ cl ∈ g5rows.map (fun r => r.clause 4129106136128), validCl a cl) : False := by
  have hU : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl := by simp
  have h0 := hU
  have hb0 := block_sound (depth := 7) (bits := 7) (mask := 127) (perChunkM1 := 255) (steps := 101) (fuel := 19) (baseMask := 0x7ffffffffffffffff) (importMask := 0x0)
    (exports := g5exports0) (chunks := g5stream0) hF hU h0 (by decide +kernel)
  obtain ⟨_, ⟨v, hv⟩⟩ := hb0 (0, 0) (by decide +kernel)
  simpa using hv

private def g6rows0 : List Row := [
  .maxDeg 8 [1, 2, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [1, 3, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [1, 4, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [1, 5, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [1, 6, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [2, 3, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [2, 4, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [2, 5, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [2, 6, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [3, 4, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [3, 5, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [3, 6, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [4, 5, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [4, 6, 7, 9, 10, 11, 15, 16],
  .maxDeg 8 [5, 6, 7, 9, 10, 11, 15, 16],
  .maxDeg 12 [1, 2, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [1, 3, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [1, 4, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [1, 5, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [1, 6, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [2, 3, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [2, 4, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [2, 5, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [2, 6, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [3, 4, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [3, 5, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [3, 6, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [4, 5, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [4, 6, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [5, 6, 9, 10, 11, 13, 14, 15],
  .indep [1, 2, 8, 12],
  .indep [1, 3, 8, 12],
  .indep [1, 4, 8, 12],
  .indep [1, 5, 8, 12],
  .indep [1, 6, 8, 12],
  .indep [2, 3, 8, 12],
  .indep [2, 4, 8, 12],
  .indep [2, 5, 8, 12],
  .indep [2, 6, 8, 12],
  .indep [3, 4, 8, 12],
  .indep [3, 5, 8, 12],
  .indep [3, 6, 8, 12],
  .indep [4, 5, 8, 12],
  .indep [4, 6, 8, 12],
  .indep [5, 6, 8, 12],
  .clique [0, 1, 2, 3, 4],
  .clique [0, 1, 2, 3, 5],
  .clique [0, 1, 2, 3, 6],
  .clique [0, 1, 2, 4, 5],
  .clique [0, 1, 2, 4, 6],
  .clique [0, 1, 2, 5, 6],
  .clique [0, 1, 3, 4, 5],
  .clique [0, 1, 3, 4, 6],
  .clique [0, 1, 3, 5, 6],
  .clique [0, 1, 4, 5, 6],
  .clique [0, 2, 3, 4, 5],
  .clique [0, 2, 3, 4, 6],
  .clique [0, 2, 3, 5, 6],
  .clique [0, 2, 4, 5, 6],
  .clique [0, 3, 4, 5, 6],
  .indep [3, 4, 5, 6],
  .indep [3, 4, 6, 12],
  .indep [3, 5, 6, 12],
  .indep [4, 5, 6, 12]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g6checked0 : g6rows0.all (fun r => r.checked 4130716748864) = true := by decide +kernel

private def g6rows : List Row := List.flatten [g6rows0]
private theorem g6checked : g6rows.all (fun r => r.checked 4130716748864) = true := by
  simp only [g6rows,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,g6checked0,Bool.and_self]

private def g6stream0 : List Nat := [
  0x54e41a33e8184c00a12b972016bf1a915284ae65802458c9c8efd2485aa9384467d0309202245812524a58a86c65a4e0000a387a550b89a652e25004084fae5c0081782b168d920028e1ea50284289a410044a9a7cb168d800028e1e9509f44998be00fa0c08709ebd010091c8efd2484eb421f408d84000147a94c88fa05f2000812b63808916024271828e3e812a150ba0004eb019f4681846002862c8a0038959100162f01f007b112be590028c267d02148b9e802471faa481479f408932f880058c5afc03d7e4ce255814621407d22e7a0050e550c00612aa100326a041,
  0x205dcb556dc6416401b8254a14bc6e010a246ddb80082c7a842811aa6ad4003143474340891a96ce40056404307110943926810a36ac802956f1c804ec89b914361a94899d3200e528b4caddb900a9239720260214c92b2001448c1c3d4244b2972b26140112a69f891c3df2b7e01f810e2112342adbbf009dea564115a676fc01f428d932000c6a33e893337a024ad7b016807e44a9a8eb470f7cad6805a9c20d467d0a564b404d9640bbf9cb55041a8d02150d5f801c3e0ab9c000860e263c2504d1a140d6680961460e1e9142594b959396013cb273010a467d2a1652c024,
  0x282020ca183674c841a4d2ae02002820250d9e2a6490606890175e0c002025899120e030004043882630a8e1e59a01000830a163848f2268b310400a95004c9802468010320078f0024b800a74f2b2c0029b3ca4a800a6cea826002983c989000a60ea5220029836908000a50f221e002943a847000a50da01800294307c4805a1491632707091921205003820816811a73e915301c0072a523c0a0448db0e00913a6743c0020c9cfa34c8998e00ca2c41c1562a1a3c9978c9028072a48274c91d0f00148179c140112a6872c1ef958e0039ea71c01fb2
]

private def g6exports0 : List (Nat × (Nat × Nat)) := [
  (0, 0x0, 0x0)
]

open OMA.R55Replay in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem g6refute (a : Nat → Bool)
    (hF : ∀ cl ∈ g6rows.map (fun r => r.clause 4130716748864), validCl a cl) : False := by
  have hU : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl := by simp
  have h0 := hU
  have hb0 := block_sound (depth := 7) (bits := 7) (mask := 127) (perChunkM1 := 255) (steps := 83) (fuel := 16) (baseMask := 0xffffffffffffffff) (importMask := 0x0)
    (exports := g6exports0) (chunks := g6stream0) hF hU h0 (by decide +kernel)
  obtain ⟨_, ⟨v, hv⟩⟩ := hb0 (0, 0) (by decide +kernel)
  simpa using hv

private def g7rows0 : List Row := [
  .maxDeg 11 [1, 8, 9, 10, 12, 13, 14, 16],
  .maxDeg 11 [2, 8, 9, 10, 12, 13, 14, 16],
  .maxDeg 11 [3, 8, 9, 10, 12, 13, 14, 16],
  .maxDeg 11 [4, 8, 9, 10, 12, 13, 14, 16],
  .maxDeg 11 [5, 8, 9, 10, 12, 13, 14, 16],
  .maxDeg 11 [6, 8, 9, 10, 12, 13, 14, 16],
  .maxDeg 15 [1, 2, 3, 7, 8, 13, 14, 16],
  .maxDeg 15 [1, 2, 4, 7, 8, 13, 14, 16],
  .maxDeg 15 [1, 2, 5, 7, 8, 13, 14, 16],
  .maxDeg 15 [1, 2, 6, 7, 8, 13, 14, 16],
  .maxDeg 15 [1, 3, 4, 7, 8, 13, 14, 16],
  .maxDeg 15 [1, 3, 5, 7, 8, 13, 14, 16],
  .maxDeg 15 [1, 3, 6, 7, 8, 13, 14, 16],
  .maxDeg 15 [1, 4, 5, 7, 8, 13, 14, 16],
  .maxDeg 15 [1, 4, 6, 7, 8, 13, 14, 16],
  .maxDeg 15 [1, 5, 6, 7, 8, 13, 14, 16],
  .maxDeg 15 [2, 3, 4, 7, 8, 13, 14, 16],
  .maxDeg 15 [2, 3, 5, 7, 8, 13, 14, 16],
  .maxDeg 15 [2, 3, 6, 7, 8, 13, 14, 16],
  .maxDeg 15 [2, 4, 5, 7, 8, 13, 14, 16],
  .maxDeg 15 [2, 4, 6, 7, 8, 13, 14, 16],
  .maxDeg 15 [2, 5, 6, 7, 8, 13, 14, 16],
  .maxDeg 15 [3, 4, 5, 7, 8, 13, 14, 16],
  .maxDeg 15 [3, 4, 6, 7, 8, 13, 14, 16],
  .maxDeg 15 [3, 5, 6, 7, 8, 13, 14, 16],
  .maxDeg 15 [4, 5, 6, 7, 8, 13, 14, 16],
  .indep [1, 2, 11, 15],
  .indep [1, 3, 11, 15],
  .indep [1, 4, 11, 15],
  .indep [1, 5, 11, 15],
  .indep [1, 6, 11, 15],
  .indep [2, 3, 11, 15],
  .indep [2, 4, 11, 15],
  .indep [2, 5, 11, 15],
  .indep [2, 6, 11, 15],
  .indep [3, 4, 11, 15],
  .indep [3, 5, 11, 15],
  .indep [3, 6, 11, 15],
  .indep [4, 5, 11, 15],
  .indep [4, 6, 11, 15],
  .indep [5, 6, 11, 15],
  .clique [0, 1, 2, 3, 4],
  .clique [0, 1, 2, 3, 5],
  .clique [0, 1, 2, 3, 6],
  .clique [0, 1, 2, 4, 5],
  .clique [0, 1, 2, 4, 6],
  .clique [0, 1, 2, 5, 6],
  .clique [0, 1, 3, 4, 5],
  .clique [0, 1, 3, 4, 6],
  .clique [0, 1, 3, 5, 6],
  .clique [0, 1, 4, 5, 6],
  .clique [0, 2, 3, 4, 5],
  .clique [0, 2, 3, 4, 6],
  .clique [0, 2, 3, 5, 6],
  .clique [0, 2, 4, 5, 6],
  .clique [0, 3, 4, 5, 6],
  .indep [3, 4, 6, 11],
  .indep [3, 5, 6, 11],
  .indep [4, 5, 6, 11]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g7checked0 : g7rows0.all (fun r => r.checked 3039795055680) = true := by decide +kernel

private def g7rows : List Row := List.flatten [g7rows0]
private theorem g7checked : g7rows.all (fun r => r.checked 3039795055680) = true := by
  simp only [g7rows,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,g7checked0,Bool.and_self]

private def g7stream0 : List Nat := [
  0x6195973438a26808de9b40b158006143291e612ab000c20576c15b94b247a42a90001040c334286871b41011bd58e4001040c2249040b3e386d0c154d00050c88c1752c00010410286504cc8d368513f7cb510002081840ce9cca1e5481632f8da182f552b00041040a2898d370e11e3ab4a8002102951478ebd60280418709a1500041030a68c151f0d01e7af158f000c2050c994292f280040a19dbb000c28674e80050ca6480081944800102a78e001864d18003089228004191c400082a28600104430800206820800218fc0000429e7e000843af80010671e800208dbc,
  0x104404840c0c88b871201b7ebc080061480908192c60e221c482d8180121a03d7e483800614484303d286000c2898e112c5151a41608000820a2510426361c27c6cf2d08001040c24607868d09508000850c404be3e7998c0030c9a682628900323391c2628c00043141d05ec43ef160e001031718a06002a5401070580106e540106448002081432456406298e349bc7efa1a15a4000104103191849e1f7c8d0ae18001840a1a289529539520001030c41316128d0426a240010618e3e3ec4b000208184205909d7a6d02a2000082
]

private def g7exports0 : List (Nat × (Nat × Nat)) := [
  (0, 0x0, 0x0)
]

open OMA.R55Replay in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem g7refute (a : Nat → Bool)
    (hF : ∀ cl ∈ g7rows.map (fun r => r.clause 3039795055680), validCl a cl) : False := by
  have hU : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl := by simp
  have h0 := hU
  have hb0 := block_sound (depth := 7) (bits := 7) (mask := 127) (perChunkM1 := 255) (steps := 51) (fuel := 19) (baseMask := 0x7ffffffffffffff) (importMask := 0x0)
    (exports := g7exports0) (chunks := g7stream0) hF hU h0 (by decide +kernel)
  obtain ⟨_, ⟨v, hv⟩⟩ := hb0 (0, 0) (by decide +kernel)
  simpa using hv

private def g8rows0 : List Row := [
  .maxDeg 7 [1, 2, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [1, 3, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [1, 4, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [1, 5, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [1, 6, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [2, 3, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [2, 4, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [2, 5, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [2, 6, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [3, 4, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [3, 5, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [3, 6, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [4, 5, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [4, 6, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [5, 6, 8, 9, 10, 14, 15, 16],
  .maxDeg 12 [1, 2, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [1, 3, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [1, 4, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [1, 5, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [1, 6, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [2, 3, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [2, 4, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [2, 5, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [2, 6, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [3, 4, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [3, 5, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [3, 6, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [4, 5, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [4, 6, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [5, 6, 9, 10, 11, 13, 14, 15],
  .indep [1, 2, 7, 12],
  .indep [1, 3, 7, 12],
  .indep [1, 4, 7, 12],
  .indep [1, 5, 7, 12],
  .indep [1, 6, 7, 12],
  .indep [2, 3, 7, 12],
  .indep [2, 4, 7, 12],
  .indep [2, 5, 7, 12],
  .indep [2, 6, 7, 12],
  .indep [3, 4, 7, 12],
  .indep [3, 5, 7, 12],
  .indep [3, 6, 7, 12],
  .indep [4, 5, 7, 12],
  .indep [4, 6, 7, 12],
  .indep [5, 6, 7, 12],
  .clique [0, 1, 2, 3, 4],
  .clique [0, 1, 2, 3, 5],
  .clique [0, 1, 2, 3, 6],
  .clique [0, 1, 2, 4, 5],
  .clique [0, 1, 2, 4, 6],
  .clique [0, 1, 2, 5, 6],
  .clique [0, 1, 3, 4, 5],
  .clique [0, 1, 3, 4, 6],
  .clique [0, 1, 3, 5, 6],
  .clique [0, 1, 4, 5, 6],
  .clique [0, 2, 3, 4, 5],
  .clique [0, 2, 3, 4, 6],
  .clique [0, 2, 3, 5, 6],
  .clique [0, 2, 4, 5, 6],
  .clique [0, 3, 4, 5, 6],
  .indep [2, 4, 6, 7],
  .indep [4, 5, 6, 7],
  .indep [4, 5, 6, 12]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g8checked0 : g8rows0.all (fun r => r.checked 4131285077056) = true := by decide +kernel

private def g8rows : List Row := List.flatten [g8rows0]
private theorem g8checked : g8rows.all (fun r => r.checked 4131285077056) = true := by
  simp only [g8rows,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,g8checked0,Bool.and_self]

private def g8stream0 : List Nat := [
  0x7e01f851306110244d22550a53387e0102f5085a173e9522e84014a268d001638a52224c7d7af0044a99348931f4a858c1001040d1f1163e2459520467d2307c00106142c63f2860e9e3e852a644c600058b4e3f0064dac7c02141870103d7c2068f8aa9e807d1dfaa487c74938954215cf803d8ef9fc8487c74938954215cf402644a57c90058bbf7e016a32e90fa7612000712f9f003074f2b44a43a43e997c7002068f7af40458c022bd588cb1f48c1e803074fa442a12ae8a0223d3074fa442a173d00b13968800242840091328fe1800615f420064d1b7f0400a1631f40,
  0xd61805ae9f805ad9e805acda807afe02d082068f68408924a9d52848e568046d0a993e9d2a164d002054c0b2150d5a00489cfb06001a030e396932e691a03e913aa60b4043684089226a16a956253244ae1a008a86320511da092e7d2255cd002354d638068ada0034ad6c1131801938816af13140010ab4b9a38913a554a1cc30050c1b3a7a043560d04780002081b19040000830a1631f943074f214a7d12656c5f805a4cb9c428d39f4ac9f807b01f94306ce9e861040d4119e80530c1873e8124986014430295226710c02140d21807cfc1871cb4997348d01f489d530,
  0x541c018045cd1e4a9d22854e430004101871d018232a693273e89a83006010410347c06840892489d42a4ae42005a0830a1630a1b46c4b1c3e9d322660801842b0b9f4e9593100b4c2256dd6005a6081226993ab4aecd805a6c106142c614591091638891a63eccc002860e9e4c7d12542ad8940101f486c54c9a360c38e4498fa7470cd8036b15851304d805ac2281128152c46714a26cd80450b0902f50ad0974a90fae8a0222a5858e244ca62c5000c38e46815302ea513d6000811244d4ba50ad6094a9133890016871c993aa48e9d005af1e008d1802d771803f8a01fbf,
  0x2080601022489a974ad4071295226700401804101c00a044a30c8561a40a23810008219387552044a5e8600082060a205195e8028004110ab2e6929f48a102e1400104830840004103402c64e274c914aa7e180180410340561caa74a9a306006010450a603c
]

private def g8exports0 : List (Nat × (Nat × Nat)) := [
  (0, 0x0, 0x0)
]

open OMA.R55Replay in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem g8refute (a : Nat → Bool)
    (hF : ∀ cl ∈ g8rows.map (fun r => r.clause 4131285077056), validCl a cl) : False := by
  have hU : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl := by simp
  have h0 := hU
  have hb0 := block_sound (depth := 7) (bits := 7) (mask := 127) (perChunkM1 := 255) (steps := 84) (fuel := 18) (baseMask := 0x7fffffffffffffff) (importMask := 0x0)
    (exports := g8exports0) (chunks := g8stream0) hF hU h0 (by decide +kernel)
  obtain ⟨_, ⟨v, hv⟩⟩ := hb0 (0, 0) (by decide +kernel)
  simpa using hv

private def g9rows0 : List Row := [
  .maxDeg 12 [1, 2, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [1, 3, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [1, 4, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [1, 5, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [1, 6, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [2, 3, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [2, 4, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [2, 5, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [2, 6, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [3, 4, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [3, 5, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [3, 6, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [4, 5, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [4, 6, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [5, 6, 9, 10, 11, 13, 14, 15],
  .maxDeg 16 [1, 2, 7, 8, 11, 13, 14, 15],
  .maxDeg 16 [1, 3, 7, 8, 11, 13, 14, 15],
  .maxDeg 16 [1, 4, 7, 8, 11, 13, 14, 15],
  .maxDeg 16 [1, 5, 7, 8, 11, 13, 14, 15],
  .maxDeg 16 [1, 6, 7, 8, 11, 13, 14, 15],
  .maxDeg 16 [2, 3, 7, 8, 11, 13, 14, 15],
  .maxDeg 16 [2, 4, 7, 8, 11, 13, 14, 15],
  .maxDeg 16 [2, 5, 7, 8, 11, 13, 14, 15],
  .maxDeg 16 [2, 6, 7, 8, 11, 13, 14, 15],
  .maxDeg 16 [3, 4, 7, 8, 11, 13, 14, 15],
  .maxDeg 16 [3, 5, 7, 8, 11, 13, 14, 15],
  .maxDeg 16 [3, 6, 7, 8, 11, 13, 14, 15],
  .maxDeg 16 [4, 5, 7, 8, 11, 13, 14, 15],
  .maxDeg 16 [4, 6, 7, 8, 11, 13, 14, 15],
  .maxDeg 16 [5, 6, 7, 8, 11, 13, 14, 15],
  .indep [1, 2, 12, 16],
  .indep [1, 3, 12, 16],
  .indep [1, 4, 12, 16],
  .indep [1, 5, 12, 16],
  .indep [1, 6, 12, 16],
  .indep [2, 3, 12, 16],
  .indep [2, 4, 12, 16],
  .indep [2, 5, 12, 16],
  .indep [2, 6, 12, 16],
  .indep [3, 4, 12, 16],
  .indep [3, 5, 12, 16],
  .indep [3, 6, 12, 16],
  .indep [4, 5, 12, 16],
  .indep [4, 6, 12, 16],
  .indep [5, 6, 12, 16],
  .clique [0, 1, 2, 3, 4],
  .clique [0, 1, 2, 3, 5],
  .clique [0, 1, 2, 3, 6],
  .clique [0, 1, 2, 4, 5],
  .clique [0, 1, 2, 4, 6],
  .clique [0, 1, 2, 5, 6],
  .clique [0, 1, 3, 4, 5],
  .clique [0, 1, 3, 4, 6],
  .clique [0, 1, 3, 5, 6],
  .clique [0, 1, 4, 5, 6],
  .clique [0, 2, 3, 4, 5],
  .clique [0, 2, 3, 4, 6],
  .clique [0, 2, 3, 5, 6],
  .clique [0, 2, 4, 5, 6],
  .clique [0, 3, 4, 5, 6],
  .indep [3, 4, 5, 16],
  .indep [3, 4, 6, 16],
  .indep [3, 5, 6, 16],
  .indep [4, 5, 6, 12],
  .indep [4, 5, 6, 16]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g9checked0 : g9rows0.all (fun r => r.checked 3031773449280) = true := by decide +kernel

private def g9rows : List Row := List.flatten [g9rows0]
private theorem g9checked : g9rows.all (fun r => r.checked 3031773449280) = true := by
  simp only [g9rows,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,g9checked0,Bool.and_self]

private def g9stream0 : List Nat := [
  0x71280224085a4a0044aa23e852a662c400d1cb63802860d9d831c10a1688fa14a998c100923831a8901f4ca57c700954454ca5c47000430710a512042a1a41011e041265cd1c3cf92493e0c2ac80024831c813a3612402558a02a042ba4808250c1b3a9233d53146a582020922c6523f90996a90a7d0225f040041e7d02746c24000e204c08001faa0a247a0487d3225efc00a16320470050c1b3b0a246083501f50950ae8c0132b0680fa25f180041a7d0a05d1400710ae2003470f457d11f002e68e1e86a92098a009973470f43541448e428129f5d1000a18b2180142d5c2,
  0x7600c367a0161e28c002a3c516804e78a27008cf143601f40292e3982458ccc082c7a3407dfa44ec0c00306ca1068b420b46810a854d4c000a307a2428142b52d1a004a6c60f48a15a94ce0d8028b538b48a943936008954a6028f62acc0028b53846460014306cec1851124652f46c54a500132e68e1e810d2ae4ec812454a1cc0007d0a364c8005187d228428172e000c50e4e7d220548d84300043071285028548dac001025132e68e1e7d0e6a4927c18558f800712b2680831e5ca2458ccc1691fc8940132d0a30fa044914af98004095b2c02c861448f62a544a20912a6,
  0x1265cd1c3d020c34ab170100501010c1c409071180a22a5528780401232751a252816bd06001852810916329c602168d11f4ccc1005a91fba5230030283068e2a9d2b208ad33e08016a828382204685a8e00a55bc1c008115a914274ae4680042e10a209d325763001836890b7140028c1e28916327d12048994af0a015b152a1a1048992b814005030600c031a3a2ad52e881b4089b0300913a674e80112a7d3a24c6d9c5010cf14860038961040483c51f8076f803a7400c3a7400c336600c3c7800c3b
]

private def g9exports0 : List (Nat × (Nat × Nat)) := [
  (0, 0x0, 0x0)
]

open OMA.R55Replay in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem g9refute (a : Nat → Bool)
    (hF : ∀ cl ∈ g9rows.map (fun r => r.clause 3031773449280), validCl a cl) : False := by
  have hU : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl := by simp
  have h0 := hU
  have hb0 := block_sound (depth := 7) (bits := 7) (mask := 127) (perChunkM1 := 255) (steps := 75) (fuel := 20) (baseMask := 0x1ffffffffffffffff) (importMask := 0x0)
    (exports := g9exports0) (chunks := g9stream0) hF hU h0 (by decide +kernel)
  obtain ⟨_, ⟨v, hv⟩⟩ := hb0 (0, 0) (by decide +kernel)
  simpa using hv

private def g10rows0 : List Row := [
  .maxDeg 7 [1, 2, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [1, 3, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [1, 4, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [1, 5, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [1, 6, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [2, 3, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [2, 4, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [2, 5, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [2, 6, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [3, 4, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [3, 5, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [3, 6, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [4, 5, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [4, 6, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [5, 6, 8, 9, 10, 14, 15, 16],
  .maxDeg 12 [1, 2, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [1, 3, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [1, 4, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [1, 5, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [1, 6, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [2, 3, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [2, 4, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [2, 5, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [2, 6, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [3, 4, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [3, 5, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [3, 6, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [4, 5, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [4, 6, 9, 10, 11, 13, 14, 15],
  .maxDeg 12 [5, 6, 9, 10, 11, 13, 14, 15],
  .indep [1, 2, 7, 12],
  .indep [1, 3, 7, 12],
  .indep [1, 4, 7, 12],
  .indep [1, 5, 7, 12],
  .indep [1, 6, 7, 12],
  .indep [2, 3, 7, 12],
  .indep [2, 4, 7, 12],
  .indep [2, 5, 7, 12],
  .indep [2, 6, 7, 12],
  .indep [3, 4, 7, 12],
  .indep [3, 5, 7, 12],
  .indep [3, 6, 7, 12],
  .indep [4, 5, 7, 12],
  .indep [4, 6, 7, 12],
  .indep [5, 6, 7, 12],
  .clique [0, 1, 2, 3, 4],
  .clique [0, 1, 2, 3, 5],
  .clique [0, 1, 2, 3, 6],
  .clique [0, 1, 2, 4, 5],
  .clique [0, 1, 2, 4, 6],
  .clique [0, 1, 2, 5, 6],
  .clique [0, 1, 3, 4, 5],
  .clique [0, 1, 3, 4, 6],
  .clique [0, 1, 3, 5, 6],
  .clique [0, 1, 4, 5, 6],
  .clique [0, 2, 3, 4, 5],
  .clique [0, 2, 3, 4, 6],
  .clique [0, 2, 3, 5, 6],
  .clique [0, 2, 4, 5, 6],
  .clique [0, 3, 4, 5, 6],
  .indep [4, 5, 6, 7],
  .indep [4, 5, 6, 12]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g10checked0 : g10rows0.all (fun r => r.checked 4129137593408) = true := by decide +kernel

private def g10rows : List Row := List.flatten [g10rows0]
private theorem g10checked : g10rows.all (fun r => r.checked 4129137593408) = true := by
  simp only [g10rows,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,g10checked0,Bool.and_self]

private def g10stream0 : List Nat := [
  0x7e8124e1c852a85d0c02d1d254ca20493244aa1c4a00811342c98fa45f280112a6529f4c890b192003895b121802860d9d3c82088927e1005289a073f320805085a34001850b191169430751214a98fb1800008206102c45a60d9d4a9922950e1f00830a03d970e4cc94f924e9a38e2542a173d008d52761380294c897cd00489be7c00a1b3ca532248be6008d2901226fa5803269f4a00347c791164804eb09194691530900232c24650470050da08c00a1b3a910a84aba2803879644005e142001c4097af403f847c9147d0c01630fa10006102bd820050b18f6000265cfbf,
  0x2e69fa042952285d2c0030ab4b9a389522750a9cca000850c5a4cb9c7e8d3c28c000860e2569334711a042a94358a00a183674f41560c38a3e8124d860020816352a4507d0215d0403202081840b0169734712a44ea15396400c1b3a792a848a53388001914306ce9e622058d3f1a2b20101106149929f42c58808d060007cc830712b499a38851a054a1ab2010050c5a4cb9c7e851a54ec9900944cb9a38fd2209c392a150ba000102c68f7c8e01f4f08ca4548183e00950b28400a96408542a6b0001022492274aa15397c01ebe810a1881a3d647245a41f7a021ca265cd1c,
  0x447d327641802d16183891a8c7221e650ab6e2c02054a5b0f0068e2140a94351c0089226a94295718680102860b4e3519f8471322642c01226955a68a340102c5d0ab4689e8b002070b2054ba352a90226c20027168cf8d348933316011a754812301a0089354913297e2c008169658d1e914134ca5c080090fa042a170f006a48d0048c9c5288fa44c8178b0040a962ea512096d0400082058d1ef9647245a41f0801e4600b59b301162805af1e005aee2805ae9f805adde805ad9b005acd9007aca1ad08f96808b1a52d1d2c916327101f49356805a4cb9a7e8124e5a01593,
  0x42860d9d3d0e0b102081c0020020602081850e5cd1c88913aa5095c8400b439632993a452a9d0700b15872aa5528781c02d4c9d2bb0e00586101c4ac8848ca3443c3000c286445848b23
]

private def g10exports0 : List (Nat × (Nat × Nat)) := [
  (0, 0x0, 0x0)
]

open OMA.R55Replay in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem g10refute (a : Nat → Bool)
    (hF : ∀ cl ∈ g10rows.map (fun r => r.clause 4129137593408), validCl a cl) : False := by
  have hU : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl := by simp
  have h0 := hU
  have hb0 := block_sound (depth := 7) (bits := 7) (mask := 127) (perChunkM1 := 255) (steps := 85) (fuel := 19) (baseMask := 0x3fffffffffffffff) (importMask := 0x0)
    (exports := g10exports0) (chunks := g10stream0) hF hU h0 (by decide +kernel)
  obtain ⟨_, ⟨v, hv⟩⟩ := hb0 (0, 0) (by decide +kernel)
  simpa using hv

private def g11rows0 : List Row := [
  .maxDeg 11 [1, 8, 9, 10, 12, 13, 14, 16],
  .maxDeg 11 [2, 8, 9, 10, 12, 13, 14, 16],
  .maxDeg 11 [3, 8, 9, 10, 12, 13, 14, 16],
  .maxDeg 11 [4, 8, 9, 10, 12, 13, 14, 16],
  .maxDeg 11 [5, 8, 9, 10, 12, 13, 14, 16],
  .maxDeg 11 [6, 8, 9, 10, 12, 13, 14, 16],
  .maxDeg 7 [1, 2, 3, 8, 9, 10, 15, 16],
  .maxDeg 7 [1, 2, 4, 8, 9, 10, 15, 16],
  .maxDeg 7 [1, 2, 5, 8, 9, 10, 15, 16],
  .maxDeg 7 [1, 2, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [1, 3, 4, 8, 9, 10, 15, 16],
  .maxDeg 7 [1, 3, 5, 8, 9, 10, 15, 16],
  .maxDeg 7 [1, 3, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [1, 4, 5, 8, 9, 10, 15, 16],
  .maxDeg 7 [1, 4, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [1, 5, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [2, 3, 4, 8, 9, 10, 15, 16],
  .maxDeg 7 [2, 3, 5, 8, 9, 10, 15, 16],
  .maxDeg 7 [2, 3, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [2, 4, 5, 8, 9, 10, 15, 16],
  .maxDeg 7 [2, 4, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [2, 5, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [3, 4, 5, 8, 9, 10, 15, 16],
  .maxDeg 7 [3, 4, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [3, 5, 6, 8, 9, 10, 15, 16],
  .maxDeg 7 [4, 5, 6, 8, 9, 10, 15, 16],
  .indep [1, 2, 7, 11],
  .indep [1, 3, 7, 11],
  .indep [1, 4, 7, 11],
  .indep [1, 5, 7, 11],
  .indep [1, 6, 7, 11],
  .indep [2, 3, 7, 11],
  .indep [2, 4, 7, 11],
  .indep [2, 5, 7, 11],
  .indep [2, 6, 7, 11],
  .indep [3, 4, 7, 11],
  .indep [3, 5, 7, 11],
  .indep [3, 6, 7, 11],
  .indep [4, 5, 7, 11],
  .indep [4, 6, 7, 11],
  .indep [5, 6, 7, 11],
  .clique [0, 1, 2, 3, 4],
  .clique [0, 1, 2, 3, 5],
  .clique [0, 1, 2, 3, 6],
  .clique [0, 1, 2, 4, 5],
  .clique [0, 1, 2, 4, 6],
  .clique [0, 1, 2, 5, 6],
  .clique [0, 1, 3, 4, 5],
  .clique [0, 1, 3, 4, 6],
  .clique [0, 1, 3, 5, 6],
  .clique [0, 1, 4, 5, 6],
  .clique [0, 2, 3, 4, 5],
  .clique [0, 2, 3, 4, 6],
  .clique [0, 2, 3, 5, 6],
  .clique [0, 2, 4, 5, 6],
  .clique [0, 3, 4, 5, 6]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g11checked0 : g11rows0.all (fun r => r.checked 24744948898880) = true := by decide +kernel

private def g11rows : List Row := List.flatten [g11rows0]
private theorem g11checked : g11rows.all (fun r => r.checked 24744948898880) = true := by
  simp only [g11rows,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,g11checked0,Bool.and_self]

private def g11stream0 : List Nat := [
  0x48213c11228eba3cc0200421df3d6824001040c2060e40b1c4075ca1542000104102861a4cc9d3c6d0a24eb4380041028612a43a3442060b88853b70c00103850503618000850ce4f9e5e200010c1e1411820f8e0e0220c18000830a78e321c0204370300010814307230cf283eed98700041040c394093eeca1246304808501d312800082368570c00081840c304a443091bd6a24001040c30e285cf9c7281fa658380050ca5480081944400102a786001864d080030a96080061124000083237e0010544f80020885080040d03d000429e78000843aec0010671d000208db9,
  0x1040c286085479a306d12038f12ab02000830814307
]

private def g11exports0 : List (Nat × (Nat × Nat)) := [
  (0, 0x0, 0x0)
]

open OMA.R55Replay in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem g11refute (a : Nat → Bool)
    (hF : ∀ cl ∈ g11rows.map (fun r => r.clause 24744948898880), validCl a cl) : False := by
  have hU : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl := by simp
  have h0 := hU
  have hb0 := block_sound (depth := 7) (bits := 7) (mask := 127) (perChunkM1 := 255) (steps := 32) (fuel := 17) (baseMask := 0xffffffffffffff) (importMask := 0x0)
    (exports := g11exports0) (chunks := g11stream0) hF hU h0 (by decide +kernel)
  obtain ⟨_, ⟨v, hv⟩⟩ := hb0 (0, 0) (by decide +kernel)
  simpa using hv

private def g12rows0 : List Row := [
  .maxDeg 7 [1, 2, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [1, 3, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [1, 4, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [1, 5, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [1, 6, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [2, 3, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [2, 4, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [2, 5, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [2, 6, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [3, 4, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [3, 5, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [3, 6, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [4, 5, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [4, 6, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [5, 6, 8, 9, 10, 14, 15, 16],
  .maxDeg 11 [1, 2, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [1, 3, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [1, 4, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [1, 5, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [1, 6, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [2, 3, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [2, 4, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [2, 5, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [2, 6, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [3, 4, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [3, 5, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [3, 6, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [4, 5, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [4, 6, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [5, 6, 8, 9, 10, 12, 13, 16],
  .indep [1, 2, 7, 11],
  .indep [1, 3, 7, 11],
  .indep [1, 4, 7, 11],
  .indep [1, 5, 7, 11],
  .indep [1, 6, 7, 11],
  .indep [2, 3, 7, 11],
  .indep [2, 4, 7, 11],
  .indep [2, 5, 7, 11],
  .indep [2, 6, 7, 11],
  .indep [3, 4, 7, 11],
  .indep [3, 5, 7, 11],
  .indep [3, 6, 7, 11],
  .indep [4, 5, 7, 11],
  .indep [4, 6, 7, 11],
  .indep [5, 6, 7, 11],
  .clique [0, 1, 2, 3, 4],
  .clique [0, 1, 2, 3, 5],
  .clique [0, 1, 2, 3, 6],
  .clique [0, 1, 2, 4, 5],
  .clique [0, 1, 2, 4, 6],
  .clique [0, 1, 2, 5, 6],
  .clique [0, 1, 3, 4, 5],
  .clique [0, 1, 3, 4, 6],
  .clique [0, 1, 3, 5, 6],
  .clique [0, 1, 4, 5, 6],
  .clique [0, 2, 3, 4, 5],
  .clique [0, 2, 3, 4, 6],
  .clique [0, 2, 3, 5, 6],
  .clique [0, 2, 4, 5, 6],
  .clique [0, 3, 4, 5, 6],
  .indep [2, 4, 6, 7],
  .indep [2, 5, 6, 7],
  .indep [3, 4, 5, 7],
  .indep [4, 5, 6, 7],
  .indep [4, 5, 6, 11]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g12checked0 : g12rows0.all (fun r => r.checked 7154941795392) = true := by decide +kernel

private def g12rows : List Row := List.flatten [g12rows0]
private theorem g12checked : g12rows.all (fun r => r.checked 7154941795392) = true := by
  simp only [g12rows,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,g12checked0,Bool.and_self]

private def g12stream0 : List Nat := [
  0x70c40204289a2f001448e1ebca962ea54204289a05007d79934950a644c578048822af5e00811244ca4612387a64895429711c02d5836300041850b1908a18827e2005ab0e420074f2542991318200c9b59000448505f0a163203e00fdf467c023474090fb03a7974600a91b06000388811c01f5e357255c0132252bd7807f1903d801df1f4e90f2944bdf002c5cc41820040d7b1d71848f402c4e5a3803074fa842b97000612046001448e1e81fc544acb243e997bf005ce25487d0a85d1401226520c2010a1bf525ce253e910ae7e00c9a3706200224d4c3001460f40a49c2,
  0xf5e80630803d7a016bc7c016bb7a016b76c016b666016b362018bd041850b18f96973878fa14a9d1b25a016983a7d5c15a009945af803d7c387857e64d2b7a01f422c70ead082102768f8042511632d545e38142822420095227731c0183ca55af02912a67118004108503088617248a015236b100030e3503085080153268dad08206a3427d3a564f801022489947a2470f48a12a95699c3d00b55081a9d22550e5e807d1238562f41871a8182d84758802e7921f4ec18005a617248400c9a3719e8080c420840f62b48c617246200b1d487d8340108c1d3ca14af02912a6,
  0xb4083042858c44115a10a8d6370400098041850b3f042800258e1d041858c4e9919f84100012e70f020c286274ab0383002428e020cb193a9d50808a5d0100d100800207831a814a2228d5330600c2e48440281ea55c658a9f0f00122a058617241e00a9b4e2018d3e8d126622002d80943844cadd88007d0a3641c0010e2110f568489b808db0100a14af2200c9d408d529663c0173470f2a1c3d227069542c7238030403c0010e8d6205085a8e00387857e64d2b0a00811244ca3c12387a548a15c34ce048054f040d4e912a858e5e005b0dd0750ad63c78016a44c9dd3a,
  0x1041850b184091328993a556b1e81
]

private def g12exports0 : List (Nat × (Nat × Nat)) := [
  (0, 0x0, 0x0)
]

open OMA.R55Replay in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem g12refute (a : Nat → Bool)
    (hF : ∀ cl ∈ g12rows.map (fun r => r.clause 7154941795392), validCl a cl) : False := by
  have hU : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl := by simp
  have h0 := hU
  have hb0 := block_sound (depth := 7) (bits := 7) (mask := 127) (perChunkM1 := 255) (steps := 84) (fuel := 18) (baseMask := 0x1ffffffffffffffff) (importMask := 0x0)
    (exports := g12exports0) (chunks := g12stream0) hF hU h0 (by decide +kernel)
  obtain ⟨_, ⟨v, hv⟩⟩ := hb0 (0, 0) (by decide +kernel)
  simpa using hv

private def g13rows0 : List Row := [
  .maxDeg 7 [1, 2, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [1, 3, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [1, 4, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [1, 5, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [1, 6, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [2, 3, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [2, 4, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [2, 5, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [2, 6, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [3, 4, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [3, 5, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [3, 6, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [4, 5, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [4, 6, 8, 9, 10, 14, 15, 16],
  .maxDeg 7 [5, 6, 8, 9, 10, 14, 15, 16],
  .maxDeg 11 [1, 2, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [1, 3, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [1, 4, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [1, 5, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [1, 6, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [2, 3, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [2, 4, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [2, 5, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [2, 6, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [3, 4, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [3, 5, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [3, 6, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [4, 5, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [4, 6, 8, 9, 10, 12, 13, 16],
  .maxDeg 11 [5, 6, 8, 9, 10, 12, 13, 16],
  .indep [1, 2, 7, 11],
  .indep [1, 3, 7, 11],
  .indep [1, 4, 7, 11],
  .indep [1, 5, 7, 11],
  .indep [1, 6, 7, 11],
  .indep [2, 3, 7, 11],
  .indep [2, 4, 7, 11],
  .indep [2, 5, 7, 11],
  .indep [2, 6, 7, 11],
  .indep [3, 4, 7, 11],
  .indep [3, 5, 7, 11],
  .indep [3, 6, 7, 11],
  .indep [4, 5, 7, 11],
  .indep [4, 6, 7, 11],
  .indep [5, 6, 7, 11],
  .clique [0, 1, 2, 3, 4],
  .clique [0, 1, 2, 3, 5],
  .clique [0, 1, 2, 3, 6],
  .clique [0, 1, 2, 4, 5],
  .clique [0, 1, 2, 4, 6],
  .clique [0, 1, 2, 5, 6],
  .clique [0, 1, 3, 4, 5],
  .clique [0, 1, 3, 4, 6],
  .clique [0, 1, 3, 5, 6],
  .clique [0, 1, 4, 5, 6],
  .clique [0, 2, 3, 4, 5],
  .clique [0, 2, 3, 4, 6],
  .clique [0, 2, 3, 5, 6],
  .clique [0, 2, 4, 5, 6],
  .clique [0, 3, 4, 5, 6],
  .indep [4, 5, 6, 7],
  .indep [4, 5, 6, 11]
]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem g13checked0 : g13rows0.all (fun r => r.checked 20346934107200) = true := by decide +kernel

private def g13rows : List Row := List.flatten [g13rows0]
private theorem g13checked : g13rows.all (fun r => r.checked 20346934107200) = true := by
  simp only [g13rows,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,g13checked0,Bool.and_self]

private def g13stream0 : List Nat := [
  0x562058f4e9522854e63002054b177eac20b1e810a8548dac2011dec22054b177eb028c1e810a250a5a3d011a142001c40958b4e47011231934b12851e84fa644c63008ab139c5a105a33e8122a6118005907e280062873f868d39a4881530880089226fdf2c130800d1cb5f80589460f48a542670f80427cfe3448b1de8a1ca9e8090f550b7a0060f488171c44994af900238a1c910234ec23808e307a440b8e224ca57c700a10a55cb80237a9c5a440c238007122000e204bd8c021c43e204bd8a002057b100030e7e180244df3e0058bbe8400105550400612aa0003269f3f,
  0x61c50d1d0d3a360693447e020891f14c9a571c02c327213a021a02246814b68201327880a0a452e9d00448cfb38800208169d19f6108011244deac563df800e2868e54913294ee9e807b0a43f8f102a794b420b3e8d8194ac968054910306000d1c93280051f14f9934950a24cc428022489bf942460f4a9142652e1f805a205a5489d52873280102a58bbf8cb420b40851aa50d64000a307a940a10a269180428d1e2481f14c9a57080279124e2d082cfa3409153090012b20505228732401f46859320064d255610fa342ca4000218388128d69a390102842d638022489bf,
  0xa50da01800294307c4805ab080c0a24c9a1c3d591029d32576140234289b9100104254ec8780061c6c34c891a7663804212707030e2a1a34ec04801c0434046810a86a380494e3803a021a02340894b6120048e1e1629934ac28022489bd18555bc0c953277630008169d52548a1c95002460f4a9132852adc0c0040a962ef870f8cac8007cfd5bc048d1216ef802a50a5e3c00105a8428d02a6afc00314351a044a94b67c01fac2054b178e3a32c00b1f091c15600820c38a1b0d1a760693447c0089226f5f2c12b003f2054b178e387ab7e0160314351a044a94b68e01fc7,
  0x28136781871434e171e694905e04005086ce9e2c048920c094a832e008012382311e180010c20717263cab40200284102ca18367448c20b82000a0c394307ce002c580152a0091a0040c801e3c00e1c0061700244800a74f2b2c0029b3ca4a800a6cea826002983c989000a60ea5220029836908000a50f221e002943a84700
]

private def g13exports0 : List (Nat × (Nat × Nat)) := [
  (0, 0x0, 0x0)
]

open OMA.R55Replay in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem g13refute (a : Nat → Bool)
    (hF : ∀ cl ∈ g13rows.map (fun r => r.clause 20346934107200), validCl a cl) : False := by
  have hU : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl := by simp
  have h0 := hU
  have hb0 := block_sound (depth := 7) (bits := 7) (mask := 127) (perChunkM1 := 255) (steps := 98) (fuel := 18) (baseMask := 0x3fffffffffffffff) (importMask := 0x0)
    (exports := g13exports0) (chunks := g13stream0) hF hU h0 (by decide +kernel)
  obtain ⟨_, ⟨v, hv⟩⟩ := hb0 (0, 0) (by decide +kernel)
  simpa using hv

theorem mainProof : OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H3_R1_H1_R1.H1 := by
  intro g hg G _ h5 h4 degrees hNear hFar hMask
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact graphImpossible 4131253357632 g0rows g0checked g0refute G h5 h4 degrees hNear hFar hMask
  · exact graphImpossible 4139306421312 g1rows g1checked g1refute G h5 h4 degrees hNear hFar hMask
  · exact graphImpossible 4131284814912 g2rows g2checked g2refute G h5 h4 degrees hNear hFar hMask
  · exact graphImpossible 4131253619776 g3rows g3checked g3refute G h5 h4 degrees hNear hFar hMask
  · exact graphImpossible 3031741992000 g4rows g4checked g4refute G h5 h4 degrees hNear hFar hMask
  · exact graphImpossible 4129106136128 g5rows g5checked g5refute G h5 h4 degrees hNear hFar hMask
  · exact graphImpossible 4130716748864 g6rows g6checked g6refute G h5 h4 degrees hNear hFar hMask
  · exact graphImpossible 3039795055680 g7rows g7checked g7refute G h5 h4 degrees hNear hFar hMask
  · exact graphImpossible 4131285077056 g8rows g8checked g8refute G h5 h4 degrees hNear hFar hMask
  · exact graphImpossible 3031773449280 g9rows g9checked g9refute G h5 h4 degrees hNear hFar hMask
  · exact graphImpossible 4129137593408 g10rows g10checked g10refute G h5 h4 degrees hNear hFar hMask
  · exact graphImpossible 24744948898880 g11rows g11checked g11refute G h5 h4 degrees hNear hFar hMask
  · exact graphImpossible 7154941795392 g12rows g12checked g12refute G h5 h4 degrees hNear hFar hMask
  · exact graphImpossible 20346934107200 g13rows g13checked g13refute G h5 h4 degrees hNear hFar hMask

end R55Graph

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H3_R1_H1_R1.H1 := R55Graph.mainProof
