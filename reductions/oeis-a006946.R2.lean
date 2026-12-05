import OMAStatements.S_oeis_a006946

/-! A binary word and its complement have the same successive XORs. The two
lifts of the all-one word are alternating and adjacent. This is the sole
conflict over one fiber. An extremal odd-order set symmetric in every other
fiber therefore projects to the conjectured even-order optimum. -/
namespace OMA.R_oeis_a006946_R2
open OMA.S_oeis_a006946

/-- The odd-order formula for the simple graph, with constant words allowed. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n →
  2 * indepNum n + binaryNecklaces n = 2 ^ n + 2

/-- In the next odd graph one can choose a maximum set containing exactly one
alternating word and closed under bitwise complement at nonalternating words. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Even n →
  ∃ T : Finset (Fin (n+1) → Bool), isIndependent T ∧ T.card = indepNum (n+1) ∧
    (∀ u ∈ T, (fun i : Fin n => u i.castSucc ^^ u i.succ) ≠ (fun _ => true) →
      (fun i => !(u i)) ∈ T) ∧
    (∃ u ∈ T, (fun i : Fin n => u i.castSucc ^^ u i.succ) = (fun _ => true) ∧
      (fun i => !(u i)) ∉ T)



lemma sizes_bounded (n : ℕ) : BddAbove {k : ℕ | ∃ S : Finset (Fin n → Bool), isIndependent S ∧ S.card = k} := by
  refine ⟨Fintype.card (Fin n → Bool), ?_⟩
  rintro k ⟨S, _, rfl⟩
  exact Finset.card_le_univ S

lemma maximum_exists (n : ℕ) :
    ∃ S : Finset (Fin n → Bool), isIndependent S ∧ S.card = indepNum n := by
  apply Nat.sSup_mem _ (sizes_bounded n)
  exact ⟨0, ∅, by intro u hu; simp at hu, by simp⟩

lemma le_independence {n : ℕ} {S : Finset (Fin n → Bool)} (hS : isIndependent S) :
    S.card ≤ indepNum n := le_csSup (sizes_bounded n) ⟨S,hS,rfl⟩

lemma card_double {X Y : Type*} [DecidableEq Y] (S : Finset X)
    (P : Y → X) (L : X → Bool → Y)
    (hl : ∀ x b, P (L x b) = x) (hne : ∀ x, L x false ≠ L x true) :
    (S.biUnion fun x => {L x false, L x true}).card = 2*S.card := by
  classical
  rw [Finset.card_biUnion]
  · simp [hne, Nat.mul_comm]
  · intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro v hv hw
    have left : P v = i := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> apply hl
    have right : P v = j := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> apply hl
    exact hij (left.symm.trans right)

lemma upper_from_cover {n : ℕ}
    (P : (Fin (n+1) → Bool) → Fin n → Bool)
    (L : (Fin n → Bool) → Bool → Fin (n+1) → Bool)
    (hl : ∀ x b, P (L x b) = x) (hne : ∀ x, L x false ≠ L x true)
    (desc : ∀ {u v}, shiftsTo u v → shiftsTo (P u) (P v))
    (same : ∀ {u v}, u ≠ v → P u = P v → shiftsTo u v → P u = fun _ => true) :
    2 * indepNum n ≤ indepNum (n+1) + 1 := by
  classical
  obtain ⟨S,hS,hcard⟩ := maximum_exists n
  let T := S.biUnion fun x => {L x false, L x true}
  let z := L (fun _ => true) false
  have members {u} (hu : u ∈ T) : P u ∈ S ∧ (u = L (P u) false ∨ u = L (P u) true) := by
    obtain ⟨x,hx,hu⟩ := Finset.mem_biUnion.mp hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> simp [hl, hx]
  have contradictShift {u v} (hu : u ∈ T.erase z) (hv : v ∈ T.erase z)
      (huv : u ≠ v) (hs : shiftsTo u v) : False := by
    obtain ⟨uz,ut⟩ := Finset.mem_erase.mp hu
    obtain ⟨vz,vt⟩ := Finset.mem_erase.mp hv
    obtain ⟨us,ul⟩ := members ut
    obtain ⟨vs,vl⟩ := members vt
    by_cases eq : P u = P v
    · have pu := same huv eq hs
      have pv := eq.symm.trans pu
      rw [pu] at ul
      rw [pv] at vl
      rcases ul with h | h
      · exact uz h
      rcases vl with h' | h'
      · exact vz h'
      exact huv (h.trans h'.symm)
    · exact hS _ us _ vs ⟨eq, Or.inl (desc hs)⟩
  have hInd : isIndependent (T.erase z) := by
    intro u hu v hv huv
    rcases huv.2 with hs | hs
    · exact contradictShift hu hv huv.1 hs
    · exact contradictShift hv hu huv.1.symm hs
  have hle := le_independence hInd
  have hT : T.card = 2 * indepNum n := (card_double S P L hl hne).trans (by rw [hcard])
  by_cases hz : z ∈ T
  · rw [Finset.card_erase_of_mem hz] at hle
    omega
  · rw [Finset.erase_eq_of_notMem hz] at hle
    omega

lemma lower_from_cover {n : ℕ}
    (P : (Fin (n+1) → Bool) → Fin n → Bool)
    (L : (Fin n → Bool) → Bool → Fin (n+1) → Bool)
    (hl : ∀ x b, P (L x b) = x) (hne : ∀ x, L x false ≠ L x true)
    (allL : ∀ u, u = L (P u) false ∨ u = L (P u) true)
    (fromLift : ∀ {u y}, shiftsTo (P u) y → ∃ v, P v = y ∧ shiftsTo u v)
    (toLift : ∀ {x v}, shiftsTo x (P v) → ∃ u, P u = x ∧ shiftsTo u v)
    (T : Finset (Fin (n+1) → Bool)) (hT : isIndependent T)
    (full : ∀ u ∈ T, P u ≠ (fun _ => true) → ∀ v, P v = P u → v ∈ T)
    (one : ∃ u ∈ T, ∃ v, v ∉ T ∧ P u = (fun _ => true) ∧ P v = P u) :
    T.card + 1 ≤ 2 * indepNum n := by
  classical
  let S := T.image P
  have contradictShift {x y} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
      (hs : shiftsTo x y) : False := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    by_cases h : P v = (fun _ => true)
    · have h' : P u ≠ fun _ => true := fun eq => hxy (eq.trans h.symm)
      obtain ⟨u',he,hs'⟩ := toLift hs
      exact hT _ (full u hu h' u' he) _ hv
        ⟨fun eq => hxy (he.symm.trans (congrArg P eq)), Or.inl hs'⟩
    · obtain ⟨v',he,hs'⟩ := fromLift hs
      exact hT _ hu _ (full v hv h v' he)
        ⟨fun eq => hxy ((congrArg P eq).trans he), Or.inl hs'⟩
  have hS : isIndependent S := by
    intro x hx y hy hxy
    rcases hxy.2 with hs | hs
    · exact contradictShift hx hy hxy.1 hs
    · exact contradictShift hy hx hxy.1.symm hs
  obtain ⟨u, hu, v, hv, _, he⟩ := one
  let V := S.biUnion fun x => {L x false,L x true}
  have liftMem {w} (hw : P w ∈ S) : w ∈ V := by
    apply Finset.mem_biUnion.mpr
    refine ⟨P w,hw,?_⟩
    simpa only [Finset.mem_insert, Finset.mem_singleton] using allL w
  have hsub : insert v T ⊆ V := by
    apply Finset.insert_subset
    · apply liftMem
      rw [he]
      exact Finset.mem_image_of_mem _ hu
    · intro w hw
      exact liftMem (Finset.mem_image_of_mem _ hw)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hv] at hc
  have hV : V.card = 2*S.card := card_double S P L hl hne
  have hSm := le_independence hS
  omega


/-- Equality in the two-sheeted cover bound is forced by the extremizer
specified in H2. The covering map drops a word's initial bit and retains
the XOR of each adjacent pair. Its inverse is fixed by the initial bit. -/
lemma cover_equation (h2 : H2) {n : ℕ} (hn : 1 ≤ n) (he : Even n) :
    2 * indepNum n = indepNum (n+1) + 1 := by
  classical
  let deriv (u : Fin (n+1) → Bool) (i : Fin n) : Bool :=
    Bool.xor (u i.castSucc) (u i.succ)

  let liftWord (x : Fin n → Bool) (b : Bool) (i : Fin (n+1)) : Bool :=
    Fin.induction b (fun j prev => Bool.xor prev (x j)) i

  have lift_zero (x : Fin n → Bool) (b : Bool) : liftWord x b 0 = b := by
    simp [liftWord]

  have lift_next (x : Fin n → Bool) (b : Bool) (i : Fin n) :
      liftWord x b i.succ = Bool.xor (liftWord x b i.castSucc) (x i) := by
    simp [liftWord]

  have xor_cancel_l' (a b c : Bool) (h : Bool.xor a b = Bool.xor a c) : b=c := by
    cases a <;> cases b <;> cases c <;> simp_all

  have xor_repeat (a b : Bool) : Bool.xor a (Bool.xor a b) = b := by
    cases a <;> cases b <;> decide

  have deriv_lift (x : Fin n → Bool) (b : Bool) : deriv (liftWord x b) = x := by
    funext i
    change Bool.xor (liftWord x b i.castSucc) (liftWord x b i.succ) = x i
    rw [lift_next, xor_repeat]

  have eq_of_deriv_head {u v : Fin (n+1) → Bool}
      (hf : deriv u = deriv v) (hh : u 0 = v 0) : u = v := by
    funext i
    induction i using Fin.induction with
    | zero => exact hh
    | succ i ih =>
      have h := congrFun hf i
      change Bool.xor (u i.castSucc) (u i.succ) = Bool.xor (v i.castSucc) (v i.succ) at h
      rw [ih] at h
      exact xor_cancel_l' _ _ _ h

  have lift_deriv (u : Fin (n+1) → Bool) : liftWord (deriv u) (u 0) = u := by
    exact eq_of_deriv_head (deriv_lift _ _) (lift_zero _ _)

  have lift_inj (x : Fin n → Bool) {b c : Bool} (h : liftWord x b = liftWord x c) : b=c := by
    simpa only [lift_zero] using congrFun h 0

  have fiber_iff (x : Fin n → Bool) (u : Fin (n+1) → Bool) :
      deriv u=x ↔ u=liftWord x false ∨ u=liftWord x true := by
    constructor
    · intro h
      have e := (lift_deriv u).symm
      rw [h] at e
      cases h0 : u 0
      · exact Or.inl (by simpa only [h0] using e)
      · exact Or.inr (by simpa only [h0] using e)
    · rintro (rfl|rfl) <;> exact deriv_lift _ _

  have deriv_compl (u : Fin (n+1) → Bool) :
      deriv (fun i => !(u i)) = deriv u := by
    funext i
    change ((!u i.castSucc) ^^ (!u i.succ)) = (u i.castSucc ^^ u i.succ)
    cases u i.castSucc <;> cases u i.succ <;> rfl

  have eq_or_compl {u v : Fin (n+1) → Bool} (hf : deriv u = deriv v) :
      v=u ∨ v = fun i => !(u i) := by
    by_cases hh : v 0 = u 0
    · exact Or.inl (eq_of_deriv_head hf.symm hh)
    · apply Or.inr
      apply eq_of_deriv_head (hf.symm.trans (deriv_compl u).symm)
      cases ha : u 0 <;> cases hb : v 0 <;> simp_all

  have deriv_shifts {u v : Fin (n+1) → Bool} (hs : shiftsTo u v) :
      shiftsTo (deriv u) (deriv v) := by
    intro i hi
    dsimp only [deriv]
    have h0 := hs i (by omega)
    have h1 := hs (i+1) (by omega)
    exact congrArg₂ Bool.xor h0 h1

  have shifts_of_deriv (hn : 0<n) {u v : Fin (n+1) → Bool}
      (hs : shiftsTo (deriv u) (deriv v)) (hh : u ⟨1,by omega⟩ = v 0) : shiftsTo u v := by
    intro j hj
    induction j with
    | zero => exact hh
    | succ j ih =>
      have hprev := ih (by omega)
      have hx := hs j (by omega)
      change Bool.xor (u ⟨j+1,by omega⟩) (u ⟨j+2,by omega⟩) =
        Bool.xor (v ⟨j,by omega⟩) (v ⟨j+1,by omega⟩) at hx
      rw [hprev] at hx
      exact xor_cancel_l' _ _ _ hx

  have lift_from (hn : 0<n) {u : Fin (n+1) → Bool} {y : Fin n → Bool}
      (hs : shiftsTo (deriv u) y) : ∃ v, deriv v = y ∧ shiftsTo u v := by
    refine ⟨liftWord y (u ⟨1,by omega⟩), deriv_lift _ _, shifts_of_deriv hn ?_ ?_⟩
    · simpa only [deriv_lift] using hs
    · simp only [lift_zero]

  have lift_to (hn : 0<n) {v : Fin (n+1) → Bool} {x : Fin n → Bool}
      (hs : shiftsTo x (deriv v)) : ∃ u, deriv u = x ∧ shiftsTo u v := by
    let i : Fin n := ⟨0,hn⟩
    let b := Bool.xor (x i) (v 0)
    refine ⟨liftWord x b, deriv_lift _ _, shifts_of_deriv hn ?_ ?_⟩
    · simpa only [deriv_lift] using hs
    · change liftWord x b i.succ = v 0
      rw [lift_next]
      change Bool.xor b (x i) = v 0
      dsimp [b]
      cases x i <;> cases v 0 <;> rfl

  have same_fiber_shift {u v : Fin (n+1) → Bool} (hne : u ≠ v)
      (hf : deriv u = deriv v) (hs : shiftsTo u v) : deriv u = fun _ => true := by
    rcases eq_or_compl hf with heq | heq
    · exact (hne heq.symm).elim
    · subst v
      funext i
      have hi := hs i.val (by have := i.isLt; omega)
      change u i.succ = !(u i.castSucc) at hi
      dsimp only [deriv]
      rw [hi]
      cases u i.castSucc <;> rfl

  have hd (x : Fin n → Bool) : liftWord x false ≠ liftWord x true := by
    intro eq
    exact Bool.false_ne_true (lift_inj x eq)
  have upper := upper_from_cover deriv liftWord deriv_lift hd (fun hs => deriv_shifts hs)
    (fun hu heq hs => same_fiber_shift hu heq hs)
  obtain ⟨T,hT,htcard,hclose,hmiss⟩ := h2 n hn he
  have full : ∀ u ∈ T, deriv u ≠ (fun _ => true) → ∀ v, deriv v = deriv u → v ∈ T := by
    intro u hu hnu v hv
    rcases eq_or_compl hv.symm with eq | eq
    · simpa only [eq] using hu
    · rw [eq]
      exact hclose u hu hnu
  obtain ⟨u,hu,hua,hm⟩ := hmiss
  have lower := lower_from_cover deriv liftWord deriv_lift hd
    (fun v => (fiber_iff _ _).mp rfl) (fun hs => lift_from (by omega) hs)
    (fun hs => lift_to (by omega) hs) T hT full
    ⟨u,hu,(fun i => !(u i)),hm,hua,deriv_compl _⟩
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a006946.main := by
  intro h1 h2 n hn
  refine ⟨h1 n hn,?_⟩
  intro he
  have heq := cover_equation h2 hn he
  have ho : Odd (n+1) := by rcases he with ⟨k,hk⟩; exact ⟨k,by omega⟩
  have hnext := h1 (n+1) (by omega) ho
  omega

end OMA.R_oeis_a006946_R2
