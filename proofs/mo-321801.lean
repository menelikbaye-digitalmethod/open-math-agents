import OMAStatements.S_mo_321801

open OMA.S_mo_321801

namespace OMA.P_mo_321801

/-! ### Part 1: `applyList` properties and reversibility of `KQuasigroup` -/

private lemma applyList_append {X Y : Type} (f : X → Y → Y) :
    ∀ (l₁ l₂ : List X) (v : Y),
      applyList f (l₁ ++ l₂) v = applyList f l₁ (applyList f l₂ v)
  | [], _, _ => rfl
  | a :: l₁, l₂, v => by
    simp only [List.cons_append, applyList]
    rw [applyList_append f l₁ l₂ v]

private lemma applyList_inv_right {X Y : Type} (f g : X → Y → Y)
    (hfg : ∀ i v, f i (g i v) = v) :
    ∀ (l : List X) (v : Y), applyList f l (applyList g l.reverse v) = v
  | [], v => rfl
  | a :: l, v => by
    simp only [List.reverse_cons, applyList_append, applyList]
    rw [applyList_inv_right f g hfg l (g a v), hfg a v]

private lemma applyList_inv_left {X Y : Type} (f g : X → Y → Y)
    (hgf : ∀ i v, g i (f i v) = v) :
    ∀ (l : List X) (v : Y), applyList g l.reverse (applyList f l v) = v
  | [], v => rfl
  | a :: l, v => by
    simp only [List.reverse_cons, applyList_append, applyList]
    rw [hgf a (applyList f l v), applyList_inv_left f g hgf l v]

lemma kQuasigroup_reversible (X : Type) (k : ℕ) (Q : KQuasigroup X k) (hk : 1 ≤ k) :
    (∀ u v, Q.mul u (Q.ldiv u v) = v) ∧
    (∀ u v, Q.ldiv u (Q.mul u v) = v) ∧
    (∀ r : Fin k, IsReversibleOp (fun x : Fin (k + 1) → X => Q.S r (x 0) (fun j => x j.succ))) ∧
    (∀ r : Fin k, IsReversibleOp (fun x : Fin (k + 1) → X => Q.T r (x 0) (fun j => x j.succ))) ∧
    (∀ r : Fin k, IsReversibleOp (fun x : Fin (2 * k) → X =>
      Q.Gamma r (fun j => x ⟨j.1, by omega⟩) (fun j => x ⟨k + j.1, by omega⟩))) := by
  have hfg : ∀ i v, Q.fOp i (Q.gOp i v) = v := Q.fg_inv
  have hgf : ∀ i v, Q.gOp i (Q.fOp i v) = v := Q.gf_inv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    exact applyList_inv_right Q.fOp Q.gOp hfg (List.ofFn u) v
  · intro u v
    exact applyList_inv_left Q.fOp Q.gOp hgf (List.ofFn u) v
  · intro r
    let G₁ : (Fin (k + 1) → X) ≃ (Fin (k + 1) → X) :=
      { toFun := fun x => Fin.cons (x 0) (Q.fOp (x 0) (fun j => x j.succ))
        invFun := fun y => Fin.cons (y 0) (Q.gOp (y 0) (fun j => y j.succ))
        left_inv := fun x => by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp
          · simp only [Fin.cons_zero, Fin.cons_succ]
            exact congrFun (hgf (x 0) (fun s => x s.succ)) j
        right_inv := fun y => by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp
          · simp only [Fin.cons_zero, Fin.cons_succ]
            exact congrFun (hfg (y 0) (fun s => y s.succ)) j }
    let sw : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 r.succ
    let G : (Fin (k + 1) → X) ≃ (Fin (k + 1) → X) :=
      { toFun := fun x i => G₁ x (sw i)
        invFun := fun y => G₁.symm (fun i => y (sw i))
        left_inv := fun x => by
          dsimp only
          have h : (fun i => G₁ x (sw (sw i))) = G₁ x := by
            funext i; simp [sw]
          rw [h, G₁.symm_apply_apply]
        right_inv := fun y => by
          funext i
          simp [sw] }
    refine ⟨k + 1, k + 1, le_rfl, Nat.succ_pos k, G, fun x => ?_⟩
    change G₁ x (sw 0) = Q.S r (x 0) (fun j => x j.succ)
    simp [G₁, sw, KQuasigroup.fOp]
  · intro r
    let G₁ : (Fin (k + 1) → X) ≃ (Fin (k + 1) → X) :=
      { toFun := fun x => Fin.cons (x 0) (Q.gOp (x 0) (fun j => x j.succ))
        invFun := fun y => Fin.cons (y 0) (Q.fOp (y 0) (fun j => y j.succ))
        left_inv := fun x => by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp
          · simp only [Fin.cons_zero, Fin.cons_succ]
            exact congrFun (hfg (x 0) (fun s => x s.succ)) j
        right_inv := fun y => by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp
          · simp only [Fin.cons_zero, Fin.cons_succ]
            exact congrFun (hgf (y 0) (fun s => y s.succ)) j }
    let sw : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 r.succ
    let G : (Fin (k + 1) → X) ≃ (Fin (k + 1) → X) :=
      { toFun := fun x i => G₁ x (sw i)
        invFun := fun y => G₁.symm (fun i => y (sw i))
        left_inv := fun x => by
          dsimp only
          have h : (fun i => G₁ x (sw (sw i))) = G₁ x := by
            funext i; simp [sw]
          rw [h, G₁.symm_apply_apply]
        right_inv := fun y => by
          funext i
          simp [sw] }
    refine ⟨k + 1, k + 1, le_rfl, Nat.succ_pos k, G, fun x => ?_⟩
    change G₁ x (sw 0) = Q.T r (x 0) (fun j => x j.succ)
    simp [G₁, sw, KQuasigroup.gOp]
  · intro r
    have hr2k : 0 < 2 * k := by omega
    let split2k : (Fin (2 * k) → X) ≃ (Fin k → X) × (Fin k → X) :=
      { toFun := fun x => (fun j => x ⟨j.1, by omega⟩, fun j => x ⟨k + j.1, by omega⟩)
        invFun := fun p i =>
          if h : i.1 < k then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - k, by omega⟩
        left_inv := fun x => by
          funext i
          by_cases h : i.1 < k
          · simp [h]
          · simp only [h, dite_false]
            congr 1
            ext
            dsimp
            omega
        right_inv := fun p => by
          refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
          · simp [j.2]
          · dsimp only
            have hnot : ¬ (k + j.1 < k) := by omega
            rw [dif_neg hnot]
            exact congrArg p.2 (Fin.ext (by dsimp; omega)) }
    let divEquiv : (Fin k → X) × (Fin k → X) ≃ (Fin k → X) × (Fin k → X) :=
      { toFun := fun p => (Q.rdiv p.1 p.2, p.2)
        invFun := fun p => (Q.mul p.1 p.2, p.2)
        left_inv := fun p => by
          ext j
          · exact congrFun (Q.rdiv_mul p.1 p.2) j
          · rfl
        right_inv := fun p => by
          ext j
          · exact congrFun (Q.mul_rdiv p.1 p.2) j
          · rfl }
    let G₁ : (Fin (2 * k) → X) ≃ (Fin (2 * k) → X) := split2k.trans (divEquiv.trans split2k.symm)
    let r2k : Fin (2 * k) := ⟨r.1, by omega⟩
    let sw : Equiv.Perm (Fin (2 * k)) := Equiv.swap ⟨0, hr2k⟩ r2k
    let G : (Fin (2 * k) → X) ≃ (Fin (2 * k) → X) :=
      { toFun := fun x i => G₁ x (sw i)
        invFun := fun y => G₁.symm (fun i => y (sw i))
        left_inv := fun x => by
          dsimp only
          have h : (fun i => G₁ x (sw (sw i))) = G₁ x := by
            funext i; simp [sw]
          rw [h, G₁.symm_apply_apply]
        right_inv := fun y => by
          funext i
          simp [sw] }
    refine ⟨2 * k, 2 * k, le_rfl, hr2k, G, fun x => ?_⟩
    have hsw : sw ⟨0, hr2k⟩ = r2k := Equiv.swap_apply_left _ _
    change G₁ x (sw ⟨0, hr2k⟩) = _
    rw [hsw]
    simp [G₁, split2k, divEquiv, r2k, r.2, KQuasigroup.rdiv]

/-! ### Part 2: Regularity of `0`-`1` matrices satisfying `A^k = J_n` -/

lemma zeroOne_pow_eq_ones_rowColSum (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℕ)
    (hk : 1 ≤ k) (hn : 1 ≤ n)
    (_h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hpow : A ^ k = allOnesMat (Fin n)) :
    ∃ m : ℕ, 1 ≤ m ∧
      (∀ i, ∑ j, A i j = m) ∧
      (∀ j, ∑ i, A i j = m) ∧
      n = m ^ k := by
  have hcomm : A * allOnesMat (Fin n) = allOnesMat (Fin n) * A := by
    rw [← hpow, ← pow_succ', ← pow_succ]
  have hrc : ∀ i j : Fin n, ∑ l, A i l = ∑ l, A l j := by
    intro i j
    have h := congrFun (congrFun hcomm i) j
    simpa [Matrix.mul_apply, allOnesMat] using h
  let i0 : Fin n := ⟨0, hn⟩
  let m : ℕ := ∑ l, A i0 l
  have hcol : ∀ j, ∑ l, A l j = m := fun j => (hrc i0 j).symm
  have hrow : ∀ i, ∑ l, A i l = m := fun i => (hrc i i0).trans (hcol i0)
  have hrow_pow : ∀ t : ℕ, ∀ i : Fin n, ∑ j, (A ^ t) i j = m ^ t := by
    intro t
    induction t with
    | zero =>
      intro i
      simp [Matrix.one_apply]
    | succ t ih =>
      intro i
      rw [pow_succ]
      simp_rw [Matrix.mul_apply]
      rw [Finset.sum_comm]
      calc
        ∑ l : Fin n, ∑ j : Fin n, (A ^ t) i l * A l j
            = ∑ l : Fin n, (A ^ t) i l * ∑ j : Fin n, A l j := by
              refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum ..).symm
        _ = ∑ l : Fin n, (A ^ t) i l * m := by
              refine Finset.sum_congr rfl fun l _ => by rw [hrow l]
        _ = (∑ l : Fin n, (A ^ t) i l) * m := (Finset.sum_mul ..).symm
        _ = m ^ t * m := by rw [ih i]
        _ = m ^ (t + 1) := (pow_succ m t).symm
  have hnk : n = m ^ k := by
    have hk_row := hrow_pow k i0
    rw [hpow] at hk_row
    simpa [allOnesMat] using hk_row
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    rw [hm_eq, zero_pow (by omega : k ≠ 0)] at hnk
    omega
  exact ⟨m, hm, hrow, hcol, hnk⟩

/-! ### Part 3: Matrix power counting lemma and forward correspondence -/

private lemma permSumMat_pow {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (f : Fin m → V → V) :
    let A : Matrix V V ℕ :=
      Matrix.of (fun u v => (Finset.univ.filter (fun i : Fin m => f i v = u)).card)
    ∀ (t : ℕ) (u v : V),
      (A ^ t) u v =
        (Finset.univ.filter (fun w : Fin t → Fin m => applyList f (List.ofFn w) v = u)).card := by
  intro A t
  induction t with
  | zero =>
    intro u v
    rw [pow_zero, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv
      have hfilt : Finset.univ.filter (fun w : Fin 0 → Fin m => applyList f (List.ofFn w) u = u) =
          Finset.univ := by
        ext w
        simp [applyList]
      rw [hfilt]
      simp
    · have hfilt : Finset.univ.filter (fun w : Fin 0 → Fin m => applyList f (List.ofFn w) v = u) =
          ∅ := by
        ext w
        simp [applyList, Ne.symm huv]
      rw [hfilt, Finset.card_empty, if_neg huv]
  | succ t ih =>
    intro u v
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih]
    have hA : ∀ a b : V, A a b = ∑ i : Fin m, if f i b = a then 1 else 0 := by
      intro a b
      dsimp only [A]
      rw [Matrix.of_apply, Finset.card_filter]
    have hcard : ∀ z : V,
        (Finset.univ.filter (fun w : Fin t → Fin m => applyList f (List.ofFn w) v = z)).card =
          ∑ w : Fin t → Fin m, if applyList f (List.ofFn w) v = z then 1 else 0 := by
      intro z
      rw [Finset.card_filter]
    simp_rw [hA, hcard]
    calc
      ∑ z : V, (∑ i : Fin m, if f i z = u then 1 else 0) *
          (∑ w : Fin t → Fin m, if applyList f (List.ofFn w) v = z then 1 else 0)
          = ∑ z : V, ∑ i : Fin m, ∑ w : Fin t → Fin m,
              (if f i z = u then 1 else 0) *
              (if applyList f (List.ofFn w) v = z then 1 else 0) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
      _ = ∑ i : Fin m, ∑ z : V, ∑ w : Fin t → Fin m,
            (if f i z = u then 1 else 0) *
            (if applyList f (List.ofFn w) v = z then 1 else 0) := Finset.sum_comm
      _ = ∑ i : Fin m, ∑ w : Fin t → Fin m, ∑ z : V,
            (if f i z = u then 1 else 0) *
            (if applyList f (List.ofFn w) v = z then 1 else 0) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin m, ∑ w : Fin t → Fin m,
            if f i (applyList f (List.ofFn w) v) = u then 1 else 0 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
            have hite : ∀ z : V,
                (if f i z = u then 1 else 0) *
                  (if applyList f (List.ofFn w) v = z then 1 else 0) =
                  if applyList f (List.ofFn w) v = z then (if f i z = u then 1 else 0) else 0 := by
              intro z
              split_ifs <;> simp
            simp_rw [hite]
            rw [Finset.sum_ite_eq Finset.univ (applyList f (List.ofFn w) v)
              (fun z => if f i z = u then 1 else 0)]
            simp
      _ = ∑ p : Fin m × (Fin t → Fin m),
            if f p.1 (applyList f (List.ofFn p.2) v) = u then 1 else 0 := by
            rw [Fintype.sum_prod_type]
      _ = ∑ w' : Fin (t + 1) → Fin m,
            if applyList f (List.ofFn w') v = u then 1 else 0 := by
            refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (t + 1) => Fin m)) _ _ fun p => ?_
            simp [Fin.consEquiv_apply, List.ofFn_succ, applyList]
      _ = (Finset.univ.filter (fun w' : Fin (t + 1) → Fin m =>
            applyList f (List.ofFn w') v = u)).card := by
            rw [Finset.card_filter]

private lemma applyList_replicate_iter {X Y : Type} (f : X → Y → Y) (a : X) :
    ∀ (t : ℕ) (v : Y), applyList f (List.replicate t a) v = (f a)^[t] v
  | 0, v => rfl
  | t + 1, v => by
    simp only [List.replicate_succ, applyList, Function.iterate_succ_apply']
    rw [applyList_replicate_iter f a t v]

private lemma iterate_fg_cancel {Y : Type} (f g : Y → Y) (hfg : ∀ v, f (g v) = v) :
    ∀ (t : ℕ) (v : Y), f^[t] (g^[t] v) = v
  | 0, v => rfl
  | t + 1, v => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hfg,
      iterate_fg_cancel f g hfg t v]

lemma kQuasigroup_to_zeroOne_matrix (k m : ℕ) (Q : KQuasigroup (Fin m) k)
    (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (∀ u v, assocMat Q u v = 0 ∨ assocMat Q u v = 1) ∧
    assocMat Q ^ k = allOnesMat (Fin k → Fin m) := by
  have hpow : assocMat Q ^ k = allOnesMat (Fin k → Fin m) := by
    refine Matrix.ext fun u v => ?_
    unfold assocMat
    rw [permSumMat_pow Q.fOp k u v]
    have hfilt : Finset.univ.filter
        (fun w : Fin k → Fin m => applyList Q.fOp (List.ofFn w) v = u) = {Q.rdiv u v} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hw
        have h := Q.mul_rdiv w v
        change Q.rdiv (applyList Q.fOp (List.ofFn w) v) v = w at h
        rw [hw] at h
        exact h.symm
      · rintro rfl
        exact Q.rdiv_mul u v
    rw [hfilt, Finset.card_singleton]
    rfl
  refine ⟨?_, hpow⟩
  intro u v
  have hle1 : assocMat Q u v ≤ 1 := by
    unfold assocMat
    rw [Matrix.of_apply, Finset.card_le_one]
    intro i₁ hi₁ i₂ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    let i0 : Fin m := ⟨0, hm⟩
    let v' : Fin k → Fin m := (Q.gOp i0)^[k - 1] v
    let mkW : Fin m → Fin k → Fin m := fun i r => if r.1 = 0 then i else i0
    have hlist : ∀ i : Fin m, List.ofFn (mkW i) = i :: List.replicate (k - 1) i0 := by
      intro i
      refine List.ext_getElem ?_ ?_
      · simp [hk]
      · intro idx h1 h2
        simp only [List.getElem_ofFn]
        cases idx with
        | zero => simp [mkW]
        | succ j => simp [mkW]
    have hmul : ∀ i : Fin m, applyList Q.fOp (List.ofFn (mkW i)) v' = Q.fOp i v := by
      intro i
      rw [hlist i, applyList, applyList_replicate_iter]
      dsimp only [v']
      rw [iterate_fg_cancel (Q.fOp i0) (Q.gOp i0) (Q.fg_inv i0) (k - 1) v]
    have heq_mul : applyList Q.fOp (List.ofFn (mkW i₁)) v' =
        applyList Q.fOp (List.ofFn (mkW i₂)) v' := by
      rw [hmul i₁, hmul i₂, hi₁, hi₂]
    have hw_eq : mkW i₁ = mkW i₂ := by
      have h1 : Q.rdiv (applyList Q.fOp (List.ofFn (mkW i₁)) v') v' = mkW i₁ :=
        Q.mul_rdiv (mkW i₁) v'
      have h2 : Q.rdiv (applyList Q.fOp (List.ofFn (mkW i₂)) v') v' = mkW i₂ :=
        Q.mul_rdiv (mkW i₂) v'
      rw [heq_mul] at h1
      exact h1.symm.trans h2
    have h0 := congrFun hw_eq ⟨0, hk⟩
    simpa [mkW] using h0
  omega

/-! ### Part 4: Hall's Marriage Theorem decomposition and converse correspondence -/

private lemma zeroOne_regular_decomp {n : ℕ} :
    ∀ (r : ℕ) (B : Matrix (Fin n) (Fin n) ℕ),
      (∀ i j, B i j = 0 ∨ B i j = 1) →
      (∀ i, ∑ j, B i j = r) →
      (∀ j, ∑ i, B i j = r) →
      ∃ π : Fin r → Equiv.Perm (Fin n),
        ∀ u v, B u v = (Finset.univ.filter (fun i : Fin r => π i v = u)).card
  | 0, B, _, hrow, _ => by
    refine ⟨Fin.elim0, fun u v => ?_⟩
    have hle : B u v ≤ ∑ j : Fin n, B u j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    rw [hrow u] at hle
    have h0 : B u v = 0 := by omega
    rw [h0]
    simp
  | r + 1, B, h01, hrow, hcol => by
    let t : Fin n → Finset (Fin n) := fun v => Finset.univ.filter (fun u => B u v = 1)
    have hhall : ∀ s : Finset (Fin n), s.card ≤ (s.biUnion t).card := by
      intro s
      have hleft : ∑ v ∈ s, ∑ u ∈ s.biUnion t, B u v = (r + 1) * s.card := by
        have hinner : ∀ v ∈ s, ∑ u ∈ s.biUnion t, B u v = r + 1 := by
          intro v hv
          rw [← hcol v]
          refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
          rcases h01 u v with h0 | h1
          · exact h0
          · exfalso
            exact hu (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1⟩⟩)
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
      have hright : ∑ v ∈ s, ∑ u ∈ s.biUnion t, B u v ≤ (r + 1) * (s.biUnion t).card := by
        rw [Finset.sum_comm]
        calc
          ∑ u ∈ s.biUnion t, ∑ v ∈ s, B u v
              ≤ ∑ u ∈ s.biUnion t, ∑ v : Fin n, B u v := by
                refine Finset.sum_le_sum fun u _ =>
                  Finset.sum_le_sum_of_subset (Finset.subset_univ s)
          _ = ∑ u ∈ s.biUnion t, (r + 1) := by
                refine Finset.sum_congr rfl fun u _ => hrow u
          _ = (r + 1) * (s.biUnion t).card := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hleft] at hright
      exact Nat.le_of_mul_le_mul_left hright (Nat.succ_pos r)
    obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    have hσ1 : ∀ v : Fin n, B (σ v) v = 1 := fun v =>
      (Finset.mem_filter.mp (hft v)).2
    let B' : Matrix (Fin n) (Fin n) ℕ :=
      Matrix.of (fun u v => if σ v = u then 0 else B u v)
    have hB'01 : ∀ i j, B' i j = 0 ∨ B' i j = 1 := by
      intro i j
      simp only [B', Matrix.of_apply]
      split_ifs
      · exact Or.inl rfl
      · exact h01 i j
    have hB'row : ∀ u, ∑ v, B' u v = r := by
      intro u
      have hsum : ∑ v : Fin n, B u v = B u (σ⁻¹ u) + ∑ v ∈ Finset.univ.erase (σ⁻¹ u), B u v :=
        (Finset.add_sum_erase Finset.univ (fun v => B u v) (Finset.mem_univ (σ⁻¹ u))).symm
      have hsum' : ∑ v : Fin n, B' u v = B' u (σ⁻¹ u) + ∑ v ∈ Finset.univ.erase (σ⁻¹ u), B' u v :=
        (Finset.add_sum_erase Finset.univ (fun v => B' u v) (Finset.mem_univ (σ⁻¹ u))).symm
      have h1 : B u (σ⁻¹ u) = 1 := by
        have := hσ1 (σ⁻¹ u)
        simpa using this
      have h0' : B' u (σ⁻¹ u) = 0 := by simp [B']
      have herase : ∑ v ∈ Finset.univ.erase (σ⁻¹ u), B' u v =
          ∑ v ∈ Finset.univ.erase (σ⁻¹ u), B u v := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hne : σ v ≠ u := by
          intro heq
          have hv' : v = σ⁻¹ u := by
            rw [← heq]
            simp
          exact (Finset.mem_erase.mp hv).1 hv'
        simp [B', hne]
      rw [hrow u, h1] at hsum
      rw [h0', herase] at hsum'
      omega
    have hB'col : ∀ v, ∑ u, B' u v = r := by
      intro v
      have hsum : ∑ u : Fin n, B u v = B (σ v) v + ∑ u ∈ Finset.univ.erase (σ v), B u v :=
        (Finset.add_sum_erase Finset.univ (fun u => B u v) (Finset.mem_univ (σ v))).symm
      have hsum' : ∑ u : Fin n, B' u v = B' (σ v) v + ∑ u ∈ Finset.univ.erase (σ v), B' u v :=
        (Finset.add_sum_erase Finset.univ (fun u => B' u v) (Finset.mem_univ (σ v))).symm
      have h0' : B' (σ v) v = 0 := by simp [B']
      have herase : ∑ u ∈ Finset.univ.erase (σ v), B' u v =
          ∑ u ∈ Finset.univ.erase (σ v), B u v := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hne : σ v ≠ u := (Finset.mem_erase.mp hu).1.symm
        simp [B', hne]
      rw [hcol v, hσ1 v] at hsum
      rw [h0', herase] at hsum'
      omega
    obtain ⟨π', hπ'⟩ := zeroOne_regular_decomp r B' hB'01 hB'row hB'col
    let π : Fin (r + 1) → Equiv.Perm (Fin n) := Fin.cons σ π'
    refine ⟨π, fun u v => ?_⟩
    have hsplit : (Finset.univ.filter (fun i : Fin (r + 1) => π i v = u)).card =
        (if σ v = u then 1 else 0) +
        (Finset.univ.filter (fun i : Fin r => π' i v = u)).card := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
      simp [π]
    rw [hsplit, ← hπ' u v]
    simp only [B', Matrix.of_apply]
    split_ifs with h
    · subst h
      rw [hσ1 v]
    · simp

private lemma matrix_conj_pow {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (e : V₁ ≃ V₂) (A : Matrix V₂ V₂ ℕ) :
    ∀ t : ℕ, (Matrix.of (fun u v => A (e u) (e v))) ^ t =
      Matrix.of (fun u v => (A ^ t) (e u) (e v))
  | 0 => by
    refine Matrix.ext fun u v => ?_
    simp [Matrix.one_apply, e.injective.eq_iff]
  | t + 1 => by
    rw [pow_succ, pow_succ, matrix_conj_pow e A t]
    refine Matrix.ext fun u v => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply]
    exact Fintype.sum_equiv e _ _ fun _ => rfl

lemma zeroOne_matrix_to_kQuasigroup (k n : ℕ) (A : Matrix (Fin n) (Fin n) ℕ)
    (hk : 1 ≤ k) (hn : 1 ≤ n)
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hpow : A ^ k = allOnesMat (Fin n)) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (e : (Fin k → Fin m) ≃ Fin n) (Q : KQuasigroup (Fin m) k),
      n = m ^ k ∧ ∀ u v, assocMat Q u v = A (e u) (e v) := by
  obtain ⟨m, hm, hrow, hcol, hnk⟩ := zeroOne_pow_eq_ones_rowColSum k n A hk hn h01 hpow
  obtain ⟨π, hπ⟩ := zeroOne_regular_decomp m A h01 hrow hcol
  have hcard : Fintype.card (Fin k → Fin m) = Fintype.card (Fin n) := by
    simp [hnk]
  let e : (Fin k → Fin m) ≃ Fin n := Fintype.equivOfCardEq hcard
  let f : Fin m → (Fin k → Fin m) → (Fin k → Fin m) := fun i v => e.symm (π i (e v))
  let g : Fin m → (Fin k → Fin m) → (Fin k → Fin m) := fun i v => e.symm ((π i).symm (e v))
  let A' : Matrix (Fin k → Fin m) (Fin k → Fin m) ℕ :=
    Matrix.of (fun u v => (Finset.univ.filter (fun i : Fin m => f i v = u)).card)
  have hA'_eq : A' = Matrix.of (fun u v => A (e u) (e v)) := by
    refine Matrix.ext fun u v => ?_
    simp only [A', Matrix.of_apply, hπ (e u) (e v)]
    congr 1
    ext i
    simp [f, Equiv.symm_apply_eq]
  have huniq : ∀ v u : Fin k → Fin m,
      ∃! w : Fin k → Fin m, applyList f (List.ofFn w) u = v := by
    intro v u
    have hcnt : (Finset.univ.filter
        (fun w : Fin k → Fin m => applyList f (List.ofFn w) u = v)).card = 1 := by
      rw [← permSumMat_pow f k v u]
      change (A' ^ k) v u = 1
      rw [hA'_eq, matrix_conj_pow e A k, Matrix.of_apply, hpow]
      rfl
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcnt
    refine ⟨w, ?_, ?_⟩
    · have : w ∈ Finset.univ.filter
          (fun w : Fin k → Fin m => applyList f (List.ofFn w) u = v) := by
        rw [hw]; exact Finset.mem_singleton_self w
      exact (Finset.mem_filter.mp this).2
    · intro w' hw'
      have : w' ∈ Finset.univ.filter
          (fun w : Fin k → Fin m => applyList f (List.ofFn w) u = v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ w', hw'⟩
      rw [hw] at this
      exact Finset.mem_singleton.mp this
  let Gamma : Fin k → (Fin k → Fin m) → (Fin k → Fin m) → Fin m :=
    fun r v u => (Classical.choose (huniq v u)) r
  let Q : KQuasigroup (Fin m) k :=
    { S := fun r i u => f i u r
      T := fun r i u => g i u r
      Gamma := Gamma
      fg_inv := fun i u => by
        funext r
        simp [f, g]
      gf_inv := fun i u => by
        funext r
        simp [f, g]
      rdiv_mul := fun v u => by
        exact (Classical.choose_spec (huniq v u)).1
      mul_rdiv := fun w u => by
        have hspec := Classical.choose_spec (huniq (applyList f (List.ofFn w) u) u)
        exact (hspec.2 w rfl).symm }
  refine ⟨m, hm, e, Q, hnk, fun u v => ?_⟩
  have hq : assocMat Q = A' := by
    refine Matrix.ext fun a b => ?_
    rfl
  rw [hq, hA'_eq, Matrix.of_apply]

/-! ### Part 5: Explicit shift-register `k + 1`-ary quasigroups for all `k ≥ 1, m ≥ 1` -/

private def addMod {m : ℕ} (hm : 1 ≤ m) (a b : Fin m) : Fin m :=
  ⟨(a.1 + b.1) % m, Nat.mod_lt _ hm⟩

private def subMod {m : ℕ} (hm : 1 ≤ m) (a b : Fin m) : Fin m :=
  ⟨(a.1 + (m - b.1)) % m, Nat.mod_lt _ hm⟩

private lemma addMod_comm {m : ℕ} (hm : 1 ≤ m) (a b : Fin m) :
    addMod hm a b = addMod hm b a := by
  ext
  simp [addMod, Nat.add_comm]

private lemma addMod_subMod {m : ℕ} (hm : 1 ≤ m) (a b : Fin m) :
    addMod hm (subMod hm a b) b = a := by
  ext
  simp only [addMod, subMod, Nat.mod_add_mod]
  have h1 : a.1 + (m - b.1) + b.1 = a.1 + m := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt a.2]

private lemma subMod_addMod {m : ℕ} (hm : 1 ≤ m) (a b : Fin m) :
    subMod hm (addMod hm a b) b = a := by
  ext
  simp only [addMod, subMod, Nat.mod_add_mod]
  have h1 : a.1 + b.1 + (m - b.1) = a.1 + m := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt a.2]

private def shiftF {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (i : Fin m) (u : Fin k → Fin m) (r : Fin k) : Fin m :=
  if h : r.1 + 1 < k then u ⟨r.1 + 1, h⟩ else addMod hm (u ⟨0, hk⟩) i

private def shiftG {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (i : Fin m) (u : Fin k → Fin m) (r : Fin k) : Fin m :=
  if r.1 = 0 then subMod hm (u ⟨k - 1, by omega⟩) i else u ⟨r.1 - 1, by omega⟩

private lemma shiftF_shiftG {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (i : Fin m) (u : Fin k → Fin m) :
    shiftF hk hm i (shiftG hk hm i u) = u := by
  funext r
  dsimp only [shiftF, shiftG]
  by_cases h1 : r.1 + 1 < k
  · rw [dif_pos h1]
    have h2 : ¬ ((⟨r.1 + 1, h1⟩ : Fin k).1 = 0) := by dsimp; omega
    rw [if_neg h2]
    simp
  · rw [dif_neg h1]
    have h2 : (⟨0, hk⟩ : Fin k).1 = 0 := rfl
    rw [if_pos h2, addMod_subMod]
    congr 1; ext; dsimp; omega

private lemma shiftG_shiftF {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (i : Fin m) (u : Fin k → Fin m) :
    shiftG hk hm i (shiftF hk hm i u) = u := by
  funext r
  dsimp only [shiftG, shiftF]
  by_cases h1 : r.1 = 0
  · rw [if_pos h1]
    have h2 : ¬ ((⟨k - 1, by omega⟩ : Fin k).1 + 1 < k) := by dsimp; omega
    rw [dif_neg h2, subMod_addMod]
    congr 1; ext; dsimp; omega
  · rw [if_neg h1]
    have h2 : (⟨r.1 - 1, by omega⟩ : Fin k).1 + 1 < k := by dsimp; omega
    rw [dif_pos h2]
    congr 1; ext; dsimp; omega

private lemma applyList_shiftF {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∀ (l : List (Fin m)) (hlen : l.length ≤ k) (u : Fin k → Fin m) (r : Fin k),
      applyList (shiftF hk hm) l u r =
        if h : r.1 + l.length < k then u ⟨r.1 + l.length, h⟩
        else addMod hm (u ⟨r.1 + l.length - k, by omega⟩) (l[k - 1 - r.1]'(by omega))
  | [], _, u, r => by
    simp [applyList, r.2]
  | a :: l, hlen, u, r => by
    have hlt_l : l.length ≤ k := by simp only [List.length_cons] at hlen; omega
    have hlen' : l.length + 1 ≤ k := by simpa only [List.length_cons] using hlen
    let v : Fin k → Fin m := applyList (shiftF hk hm) l u
    have hv : ∀ s : Fin k, v s =
        if h : s.1 + l.length < k then u ⟨s.1 + l.length, h⟩
        else addMod hm (u ⟨s.1 + l.length - k, by omega⟩) (l[k - 1 - s.1]'(by omega)) :=
      applyList_shiftF hk hm l hlt_l u
    change shiftF hk hm a v r = _
    dsimp only [shiftF]
    simp only [List.length_cons]
    by_cases h1 : r.1 + 1 < k
    · rw [dif_pos h1, hv ⟨r.1 + 1, h1⟩]
      by_cases h2 : r.1 + (l.length + 1) < k
      · have h2' : (⟨r.1 + 1, h1⟩ : Fin k).1 + l.length < k := by dsimp; omega
        rw [dif_pos h2', dif_pos h2]
        congr 1; ext; dsimp; omega
      · have h2' : ¬ ((⟨r.1 + 1, h1⟩ : Fin k).1 + l.length < k) := by dsimp; omega
        rw [dif_neg h2', dif_neg h2]
        have hb1 : k - 1 - r.1 < (a :: l).length := by simp only [List.length_cons]; omega
        have hb2 : k - 1 - (r.1 + 1) < l.length := by omega
        have hidx : k - 1 - r.1 = (k - 1 - (r.1 + 1)) + 1 := by omega
        have hget : (a :: l)[k - 1 - r.1]'hb1 = l[k - 1 - (r.1 + 1)]'hb2 := by
          simp [hidx]
        rw [hget]
        congr 2
        ext; dsimp; omega
    · rw [dif_neg h1]
      have hnot : ¬ (r.1 + (l.length + 1) < k) := by omega
      rw [dif_neg hnot, hv ⟨0, hk⟩]
      have h0lt : (⟨0, hk⟩ : Fin k).1 + l.length < k := by dsimp; omega
      rw [dif_pos h0lt]
      have hb0 : k - 1 - r.1 < (a :: l).length := by simp only [List.length_cons]; omega
      have hidx0 : k - 1 - r.1 = 0 := by omega
      have hget0 : (a :: l)[k - 1 - r.1]'hb0 = a := by simp [hidx0]
      rw [hget0]
      congr 2
      ext; dsimp; omega

private def shiftQuasigroup {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    KQuasigroup (Fin m) k where
  S := fun r i u => shiftF hk hm i u r
  T := fun r i u => shiftG hk hm i u r
  Gamma := fun r v u => subMod hm (v (Fin.rev r)) (u (Fin.rev r))
  fg_inv := fun i u => shiftF_shiftG hk hm i u
  gf_inv := fun i u => shiftG_shiftF hk hm i u
  rdiv_mul := fun v u => by
    funext r
    have hlen : (List.ofFn (fun s : Fin k => subMod hm (v (Fin.rev s)) (u (Fin.rev s)))).length = k :=
      List.length_ofFn
    have h := applyList_shiftF hk hm
      (List.ofFn (fun s : Fin k => subMod hm (v (Fin.rev s)) (u (Fin.rev s))))
      (le_of_eq hlen) u r
    have hnot : ¬ (r.1 + (List.ofFn (fun s : Fin k =>
        subMod hm (v (Fin.rev s)) (u (Fin.rev s)))).length < k) := by omega
    rw [dif_neg hnot] at h
    rw [h]
    have hu_idx : (⟨r.1 + (List.ofFn (fun s : Fin k =>
        subMod hm (v (Fin.rev s)) (u (Fin.rev s)))).length - k, by omega⟩ : Fin k) = r := by
      ext; dsimp; omega
    have hrev_idx : (⟨k - 1 - r.1, by omega⟩ : Fin k) = Fin.rev r := by
      ext; simp [Fin.val_rev]; omega
    rw [hu_idx, List.getElem_ofFn, hrev_idx, Fin.rev_rev, addMod_comm, addMod_subMod]
  mul_rdiv := fun w u => by
    funext r
    have hlen : (List.ofFn w).length = k := List.length_ofFn
    have h := applyList_shiftF hk hm (List.ofFn w) (le_of_eq hlen) u (Fin.rev r)
    have hnot : ¬ ((Fin.rev r).1 + (List.ofFn w).length < k) := by omega
    rw [dif_neg hnot] at h
    rw [h]
    have hu_idx : (⟨(Fin.rev r).1 + (List.ofFn w).length - k, by omega⟩ : Fin k) = Fin.rev r := by
      ext; dsimp; omega
    have hw_idx : (⟨k - 1 - (Fin.rev r).1, by omega⟩ : Fin k) = r := by
      ext; simp [Fin.val_rev]; omega
    rw [hu_idx, List.getElem_ofFn, hw_idx, addMod_comm, subMod_addMod]

lemma exists_kQuasigroup_all (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Nonempty (KQuasigroup (Fin m) k) ∧
    ∃ A : Matrix (Fin (m ^ k)) (Fin (m ^ k)) ℕ,
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧ A ^ k = allOnesMat (Fin (m ^ k)) := by
  let Q : KQuasigroup (Fin m) k := shiftQuasigroup hk hm
  refine ⟨⟨Q⟩, ?_⟩
  obtain ⟨h01, hpow⟩ := kQuasigroup_to_zeroOne_matrix k m Q hk hm
  have hcard : Fintype.card (Fin (m ^ k)) = Fintype.card (Fin k → Fin m) := by simp
  let e : Fin (m ^ k) ≃ (Fin k → Fin m) := Fintype.equivOfCardEq hcard
  let A : Matrix (Fin (m ^ k)) (Fin (m ^ k)) ℕ := Matrix.of (fun i j => assocMat Q (e i) (e j))
  refine ⟨A, fun i j => h01 (e i) (e j), ?_⟩
  change (Matrix.of (fun i j => assocMat Q (e i) (e j))) ^ k = allOnesMat (Fin (m ^ k))
  rw [matrix_conj_pow e (assocMat Q) k, hpow]
  refine Matrix.ext fun i j => ?_
  rfl

end OMA.P_mo_321801

theorem OMA.solution : type_of% @OMA.S_mo_321801.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X k Q hk
    exact OMA.P_mo_321801.kQuasigroup_reversible X k Q hk
  · intro k n A hk hn h01 hpow
    exact OMA.P_mo_321801.zeroOne_pow_eq_ones_rowColSum k n A hk hn h01 hpow
  · intro k m Q hk hm
    exact OMA.P_mo_321801.kQuasigroup_to_zeroOne_matrix k m Q hk hm
  · intro k n A hk hn h01 hpow
    exact OMA.P_mo_321801.zeroOne_matrix_to_kQuasigroup k n A hk hn h01 hpow
  · intro k m hk hm
    exact OMA.P_mo_321801.exists_kQuasigroup_all k m hk hm
