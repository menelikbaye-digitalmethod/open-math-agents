import OMAReductions.R_DisjointNPPairs_no_complete_disjoint_NP_pair_variants_exists_of_NP_eq_coNP_R2

/-!
One certificate lists the original guessed bits and the index of each table
row used in a run. A row specifies a control change and one operation per
stack. The operation checks a list of top symbols with zero for missing cells,
drops a number of cells, and prepends a word. The initial and final controls
and the input and output stack encodings are in the header. Padding and
certificate lengths use the given bitstring encoding.
-/
open ComplexityTheory DisjointNPPairs BitstringEncoding Turing

namespace OMA.R_DisjointNPPairs_no_complete_disjoint_NP_pair_variants_exists_of_NP_eq_coNP_R2_H1_R1

/-- One fixed polynomial-time checker verifies this explicit row representation.
No condition is imposed on its response to malformed outer instances. -/
def H1 : Prop :=
  ∃ V : (List Bool × List Bool) → Bool, IsPolyTime V ∧
    ∀ (h : ℕ × ℕ × List (Bool × ℕ × ℕ × List ℕ)) (rows : List (ℕ × ℕ × List (List ℕ × ℕ × List ℕ)))
      (x : List Bool) (b t : ℕ) (z : List Bool),
      (V (delimit (bitEncode (h,rows)) ++ delimit x ++ List.replicate b true ++ [false] ++
        List.replicate t true, z) = true ↔
      ∃ (w : List Bool) (ids : List ℕ), w.length ≤ b ∧ ids.length = t ∧
        (∀ i ∈ ids, i < rows.length) ∧
        z = delimit w ++ ids.flatMap (fun i => List.replicate i true ++ [false]) ∧
        let start : ℕ × List (List ℕ) := (h.1, h.2.2.map (fun spec =>
          if spec.1 then (bitEncode (x,w)).map (fun b => if b then spec.2.2.1 else spec.2.1)
          else []))
        let stop : ℕ × List (List ℕ) := (h.2.1, h.2.2.map (fun spec => spec.2.2.2))
        let step := fun (c : ℕ × List (List ℕ)) (i : ℕ) =>
          (rows[i]?).bind (fun row =>
            let pairs := c.2.zip row.2.2
            if c.1 = row.1 ∧ c.2.length = row.2.2.length ∧
                pairs.all (fun v => v.2.1.zipIdx.all (fun e => (v.1[e.2]?).getD 0 == e.1)) = true
            then some (row.2.1, pairs.map (fun v => v.2.2.2 ++ v.1.drop v.2.2.1))
            else none)
        ids.foldlM step start = some stop)

/-- Finite compilation is a local condition. A chosen encoding preserves initialization,
recognizes the two output values, and represents each transition on an invariant
containing the initial configurations. Halted configurations are left in place. -/
def H2 : Prop :=
  ∀ (R : (List Bool × List Bool) → Bool)
    (M : TM2ComputableInPolyTime bitEncode bitEncode R),
    ∃ (h : ℕ × ℕ × List (Bool × ℕ × ℕ × List ℕ)) (rows : List (ℕ × ℕ × List (List ℕ × ℕ × List ℕ))) (enc : M.tm.Cfg → ℕ × List (List ℕ))
      (good : M.tm.Cfg → Prop),
      (∀ (x w : List Bool),
        let c := initList M.tm ((bitEncode (x,w)).map M.inputAlphabet.invFun)
        good c ∧ enc c = (h.1, h.2.2.map (fun spec =>
          if spec.1 then (bitEncode (x,w)).map (fun b => if b then spec.2.2.1 else spec.2.1)
          else []))) ∧
      (∀ v : Bool, enc (haltList M.tm ((bitEncode v).map M.outputAlphabet.invFun))
        = (h.2.1, h.2.2.map (fun spec => spec.2.2.2)) ↔ v = true) ∧
      (∀ c, good c →
        let next := (M.tm.step c).getD c
        let step := fun (c : ℕ × List (List ℕ)) (i : ℕ) =>
          (rows[i]?).bind (fun row =>
            let pairs := c.2.zip row.2.2
            if c.1 = row.1 ∧ c.2.length = row.2.2.length ∧
                pairs.all (fun v => v.2.1.zipIdx.all (fun e => (v.1[e.2]?).getD 0 == e.1)) = true
            then some (row.2.1, pairs.map (fun v => v.2.2.2 ++ v.1.drop v.2.2.1))
            else none)
        good next ∧ ∀ y, (∃ i, i < rows.length ∧ step (enc c) i = some y) ↔ y = enc next)

/-- Reading a row at a time preserves the represented configuration. -/
theorem row_run {A S : Type} (f : A → A) (good : A → Prop) (enc : A → S)
    (step : S → ℕ → Option S) (d : ℕ)
    (localStep : ∀ c, good c → good (f c) ∧
      ∀ y, (∃ i, i < d ∧ step (enc c) i = some y) ↔ y = enc (f c)) :
    ∀ (t : ℕ) c, good c → ∀ y,
      (∃ ids : List ℕ, ids.length = t ∧ (∀ i ∈ ids, i < d) ∧
        ids.foldlM step (enc c) = some y) ↔ y = enc (f^[t] c) := by
  intro t
  induction t with
  | zero =>
    intro c hc y
    constructor
    · rintro ⟨ids,hl,_,hs⟩
      have he := List.length_eq_zero_iff.mp hl
      subst ids
      exact (Option.some.inj hs).symm
    · rintro rfl
      exact ⟨[],rfl,by simp,rfl⟩
  | succ t ih =>
    intro c hc y
    obtain ⟨hg,hlocal⟩ := localStep c hc
    rw [Function.iterate_succ_apply]
    constructor
    · rintro ⟨ids,hl,hbound,hs⟩
      cases ids with
      | nil => simp at hl
      | cons i ids =>
        have hl' : ids.length = t := Nat.succ.inj hl
        have hi := hbound i List.mem_cons_self
        cases he : step (enc c) i with
        | none => simp [List.foldlM_cons,he] at hs
        | some z =>
          have hz := (hlocal z).mp ⟨i,hi,he⟩
          subst z
          exact (ih (f c) hg y).mp ⟨ids,hl',
            fun j hj => hbound j (List.mem_cons_of_mem _ hj),
            by simpa [List.foldlM_cons,he] using hs⟩
    · intro hy
      obtain ⟨i,hi,he⟩ := (hlocal (enc (f c))).mpr rfl
      obtain ⟨ids,hl,hb,hs⟩ := (ih (f c) hg y).mpr hy
      refine ⟨i::ids,by simp [hl],?_,?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hi
        · exact hb j hj
      · simpa [List.foldlM_cons,he] using hs

/-- A successful optional execution and the execution that stays in place on
halt agree up to the point where the former returns its final configuration. -/
theorem frozen_of_some {A : Type} (f : A → Option A) : ∀ (n : ℕ) (a b : A),
    (flip bind f)^[n] (some a) = some b → (fun c => (f c).getD c)^[n] a = b := by
  intro n
  induction n with
  | zero => intro a b h; exact Option.some.inj h
  | succ n ih =>
    intro a b h
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind f)^[n] (f a) = some b at h
    cases he : f a with
    | none =>
      rw [he, Function.iterate_fixed (f := flip bind f) (x := none) rfl n] at h
      cases h
    | some z =>
      rw [he] at h
      simpa [he] using ih z b h

theorem fixed_clock (M : FinTM2) (s : List (M.Γ M.k₀)) (o : List (M.Γ M.k₁))
    {p t : ℕ} (h : TM2OutputsInTime M s (some o) p) (ht : p ≤ t) :
    (fun c => (M.step c).getD c)^[t] (initList M s) = haltList M o := by
  have he := frozen_of_some M.step h.steps (initList M s) (haltList M o) h.evals_in_steps
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (h.steps_le_m.trans ht)
  rw [hj, Nat.add_comm h.steps j, Function.iterate_add_apply, he]
  exact Function.iterate_fixed (f := fun c => (M.step c).getD c) (x := haltList M o) rfl j

theorem list_payload_length {α : Type} [BitstringEncoding α] (l : List α) :
    l.length ≤ (bitEncode l).length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    change l.length + 1 ≤ (delimit (bitEncode a) ++ bitEncode l).length
    rw [List.length_append, length_delimit]
    omega

theorem row_log_length (d : ℕ) (ids : List ℕ) (h : ∀ i ∈ ids, i < d) :
    (ids.flatMap (fun i => List.replicate i true ++ [false])).length ≤ ids.length*d := by
  induction ids with
  | nil => simp
  | cons i l ih =>
    have hi := h i List.mem_cons_self
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    calc
      _ = (i+1) + (l.flatMap (fun j => List.replicate j true ++ [false])).length := by
        simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      _ ≤ d + l.length*d := Nat.add_le_add (by omega) ht
      _ = _ := by simp [Nat.add_mul, Nat.add_comm]

theorem cert_bound {H : Type} [BitstringEncoding H] {T : Type} [BitstringEncoding T]
    (h : H) (rows : List T) (x w : List Bool) (b t : ℕ) (ids : List ℕ)
    (hw : w.length ≤ b) (ht : ids.length ≤ t) (hi : ∀ i ∈ ids, i < rows.length) :
    (delimit w ++ ids.flatMap (fun i => List.replicate i true ++ [false])).length ≤
      ((delimit (bitEncode (h,rows)) ++ delimit x ++ List.replicate b true ++ [false] ++
        List.replicate t true).length+1)^2 := by
  let n := (delimit (bitEncode (h,rows)) ++ delimit x ++ List.replicate b true ++ [false] ++
    List.replicate t true).length
  have nval : n = 2*(bitEncode (h,rows)).length + 1 + (2*x.length+1) + b + 1 + t := by
    simp [n, List.length_append, length_delimit] <;> omega
  have hrow := list_payload_length rows
  have hpair : (bitEncode (h,rows)).length =
      (delimit (bitEncode h)).length + (bitEncode rows).length := by
    change (delimit (bitEncode h) ++ bitEncode rows).length = _
    rw [List.length_append]
  have hn : rows.length ≤ n := by omega
  have hw' : w.length ≤ n := by omega
  have ht' : ids.length ≤ n := by omega
  have hblock := (row_log_length rows.length ids hi).trans (Nat.mul_le_mul ht' hn)
  change _ ≤ (n+1)^2
  rw [List.length_append, length_delimit]
  calc
    _ ≤ (2*n+1) + n*n := Nat.add_le_add (by omega) hblock
    _ = _ := by ring

theorem bounded_language (V : (List Bool × List Bool) → Bool) (hV : IsPolyTime V) :
    ∃ U : DecisionProblem, U ∈ NP ∧ ∀ y, U y = true ↔
        ∃ z : List Bool, z.length ≤ (y.length+1)^2 ∧ V (y,z) = true := by
  classical
  let U : DecisionProblem := fun y =>
    decide (∃ z : List Bool, z.length ≤ (y.length+1)^2 ∧ V (y,z) = true)
  have hu (y : List Bool) : U y = true ↔
      ∃ z : List Bool, z.length ≤ (y.length+1)^2 ∧ V (y,z) = true := by
    simp only [U, decide_eq_true_iff]
  refine ⟨U, ?_, hu⟩
  refine ⟨(Polynomial.X+1)^2, V, hV, ?_⟩
  intro y
  simpa only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    using hu y

theorem main : H1 → H2 → OMA.R_DisjointNPPairs_no_complete_disjoint_NP_pair_variants_exists_of_NP_eq_coNP_R2.H1 := by
  intro checker compile
  obtain ⟨V,hV,hcheck⟩ := checker
  obtain ⟨U,hU,hu⟩ := bounded_language V hV
  refine ⟨U,hU,?_⟩
  intro R M
  obtain ⟨h,rows,enc,good,hinit,hout,hlocal⟩ := compile R M
  let step := fun (c : ℕ × List (List ℕ)) (i : ℕ) =>
          (rows[i]?).bind (fun row =>
            let pairs := c.2.zip row.2.2
            if c.1 = row.1 ∧ c.2.length = row.2.2.length ∧
                pairs.all (fun v => v.2.1.zipIdx.all (fun e => (v.1[e.2]?).getD 0 == e.1)) = true
            then some (row.2.1, pairs.map (fun v => v.2.2.2 ++ v.1.drop v.2.2.1))
            else none)
  let stop : ℕ × List (List ℕ) := (h.2.1, h.2.2.map (fun spec => spec.2.2.2))
  let start := fun (x w : List Bool) => (h.1, h.2.2.map (fun spec =>
          if spec.1 then (bitEncode (x,w)).map (fun b => if b then spec.2.2.1 else spec.2.1)
          else []))
  have hcomp (x w : List Bool) (t : ℕ) (hclock : M.time.eval (bitEncode (x,w)).length ≤ t) :
      R (x,w) = true ↔ ∃ ids : List ℕ, ids.length = t ∧ (∀ i ∈ ids, i < rows.length) ∧
        ids.foldlM step (start x w) = some stop := by
    let c := initList M.tm ((bitEncode (x,w)).map M.inputAlphabet.invFun)
    obtain ⟨hg,hs⟩ := hinit x w
    have hex := row_run (fun c => (M.tm.step c).getD c) good enc step rows.length
      hlocal t c hg stop
    have he := fixed_clock M.tm ((bitEncode (x,w)).map M.inputAlphabet.invFun)
      ((bitEncode (R (x,w))).map M.outputAlphabet.invFun) (M.outputsFun (x,w)) hclock
    change (fun c => (M.tm.step c).getD c)^[t] c = _ at he
    change enc c = start x w at hs
    rw [he,hs] at hex
    constructor
    · intro hb
      exact hex.mpr ((hout _).mpr hb).symm
    · intro hids
      exact (hout _).mp (hex.mp hids).symm
  refine ⟨bitEncode (h,rows),?_⟩
  intro x b t hclock
  rw [hu]
  constructor
  · rintro ⟨z, _, hz⟩
    obtain ⟨w,ids,hw,ht,hi,_,hrun⟩ := (hcheck h rows x b t z).mp hz
    exact ⟨w,hw,(hcomp x w t (hclock w hw)).mpr ⟨ids,ht,hi,hrun⟩⟩
  · rintro ⟨w,hw,hr⟩
    obtain ⟨ids,ht,hi,hrun⟩ := (hcomp x w t (hclock w hw)).mp hr
    let z := delimit w ++ ids.flatMap (fun i => List.replicate i true ++ [false])
    exact ⟨z, cert_bound h rows x w b t ids hw (le_of_eq ht) hi,
      (hcheck h rows x b t z).mpr ⟨w,ids,hw,ht,hi,rfl,hrun⟩⟩

end OMA.R_DisjointNPPairs_no_complete_disjoint_NP_pair_variants_exists_of_NP_eq_coNP_R2_H1_R1
