import OMAStatements.S_oeis_a376201

-- Problem: oeis-a376201
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a376201.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A376201
open OMA.S_oeis_a376201

/-- The reversed history at position n. -/
noncomputable def hist (n : ℕ) := terms (n - 2)

theorem terms_len (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih, Nat.add_assoc]

theorem value_step (k : ℕ) : a (k+3) = next (terms k) := by
  simp [a, terms, List.getD_eq_getElem?_getD, terms_len,
    Nat.add_assoc]

theorem hist_step {n : ℕ} (h : 2 ≤ n) : hist (n+1) = a (n+1) :: hist n := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  simp [hist, terms, value_step, Nat.add_assoc]

theorem value_next {n : ℕ} (h : 2 ≤ n) : a (n+1) = next (hist n) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  simpa [hist] using value_step k

theorem hist_head {n : ℕ} (h : 2 ≤ n) : (hist n).headD 0 = a n := by
  rcases eq_or_lt_of_le h with rfl | hh
  · rfl
  obtain ⟨k,hk,rfl⟩ : ∃ k, 2 ≤ k ∧ n = k+1 := ⟨n-1, by omega, by omega⟩
  simp [hist_step hk]

def Filled (n : ℕ) : Prop := ∀ x, x ∈ hist n ↔ 1 ≤ x ∧ x ≤ n

theorem outside_bound (l : List ℕ) : ∃ b : ℕ, ∀ x ∈ l, x ≤ b := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons v l ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨max v b, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (h _ hx).trans (le_max_right _ _)

theorem even_composite {v : ℕ} (hv : 2 < v) (he : Even v) : ¬v.Prime := by
  intro h
  obtain ⟨k,hk⟩ := h.odd_of_ne_two (by omega)
  obtain ⟨j,hj⟩ := he
  omega

theorem missing_prime (l : List ℕ) : (smp l).Prime ∧ smp l ∉ l := by
  obtain ⟨b,h⟩ := outside_bound l
  obtain ⟨v,hv,hp⟩ := Nat.exists_infinite_primes (b+1)
  exact Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ p ∉ l})
    ⟨v,hp,fun hm => by have := h v hm; omega⟩

theorem missing_comp (l : List ℕ) : 1 < smc l ∧ ¬(smc l).Prime ∧ smc l ∉ l := by
  obtain ⟨b,h⟩ := outside_bound l
  let v := 2*(b+2)
  have hv : 2 < v := by dsimp [v]; omega
  exact Nat.sInf_mem (s := {c : ℕ | 1 < c ∧ ¬c.Prime ∧ c ∉ l})
    ⟨v,by omega,even_composite hv ⟨b+2, by dsimp [v]; omega⟩,
      fun hm => by have := h v hm; dsimp [v] at *; omega⟩

theorem least_missing {P : ℕ → Prop} {l : List ℕ} {v : ℕ}
    (hm : let z := sInf {x : ℕ | P x ∧ x ∉ l}; P z ∧ z ∉ l)
    (hv : P v) (hn : v ∉ l) (hs : ∀ x < v, P x → x ∈ l) :
    sInf {x : ℕ | P x ∧ x ∉ l} = v := by
  apply le_antisymm (Nat.sInf_le (show v ∈ {x : ℕ | P x ∧ x ∉ l} from ⟨hv,hn⟩))
  exact le_of_not_gt (fun h => hm.2 (hs _ h hm.1))

theorem prime_pick {l : List ℕ} {v : ℕ} (hv : v.Prime) (hn : v ∉ l)
    (hs : ∀ x < v, x.Prime → x ∈ l) : smp l = v :=
  least_missing (P := Nat.Prime) (missing_prime l) hv hn hs

theorem comp_pick {l : List ℕ} {v : ℕ} (hv : 1 < v) (hp : ¬v.Prime)
    (hn : v ∉ l) (hs : ∀ x < v, 1 < x → ¬x.Prime → x ∈ l) : smc l = v := by
  let P := fun x : ℕ => 1 < x ∧ ¬x.Prime
  have eqs : {x : ℕ | P x ∧ x ∉ l} = {c : ℕ | 1 < c ∧ ¬c.Prime ∧ c ∉ l} := by
    ext x; simp [P, and_assoc]
  unfold smc
  rw [← eqs]
  have hm : let z := sInf {x : ℕ | P x ∧ x ∉ l}; P z ∧ z ∉ l := by
    rw [eqs]
    exact ⟨⟨(missing_comp l).1,(missing_comp l).2.1⟩,(missing_comp l).2.2⟩
  exact least_missing (P := P) hm ⟨hv,hp⟩ hn (fun x hx h => hs x hx h.1 h.2)

theorem filled_step {n : ℕ} (h : 2 ≤ n) (hf : Filled n)
    (hprev : (a n).Prime ∨ ¬(n+1).Prime) :
    a (n+1) = n+1 ∧ Filled (n+1) := by
  have hp := missing_prime (hist n)
  have hc := missing_comp (hist n)
  have ps := hp.1.two_le
  have pl : n < smp (hist n) := by
    by_contra! hh
    exact hp.2 ((hf _).2 ⟨by omega,hh⟩)
  have cl : n < smc (hist n) := by
    by_contra! hh
    exact hc.2.2 ((hf _).2 ⟨by omega,hh⟩)
  have val : a (n+1) = n+1 := by
    rw [value_next h, next, hist_head h]
    by_cases hn : (n+1).Prime
    · have eqp := prime_pick (l := hist n) hn (by simp [hf _])
          (fun x hx hx' => (hf _).2 ⟨hx'.one_lt.le,by omega⟩)
      have hlt : n+1 < smc (hist n) := by
        by_contra! bad
        exact hc.2.1 (by rwa [show smc (hist n) = n+1 by omega])
      simp [hprev.resolve_right (not_not_intro hn), eqp, hlt]
    · have eqc := comp_pick (l := hist n) (by omega : 1 < n+1) hn (by simp [hf _])
          (fun x hx hx' _ => (hf _).2 ⟨by omega,by omega⟩)
      have mem : a n ∈ hist n := by
        rw [← hist_head h]
        cases hl : hist n with
        | nil =>
          have := (hf 1).2 ⟨by omega,by omega⟩
          simp [hl] at this
        | cons => simp
      have bound := ((hf _).1 mem).2
      have skip : a n ≠ 2*smp (hist n) := by omega
      split
      · simp [eqc, show ¬ smp (hist n) < n+1 by omega]
      · simp [eqc]
  refine ⟨val, fun x => ?_⟩
  rw [hist_step h, val, List.mem_cons, hf x]
  omega

theorem base_two : Filled 2 := by
  intro x
  change x ∈ [2,1] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem base_three : a 3 = 3 ∧ Filled 3 :=
  filled_step (n := 2) (by decide) base_two (Or.inl (by change Nat.Prime 2; decide))

theorem base_four : a 4 = 4 ∧ Filled 4 :=
  filled_step (n := 3) (by decide) base_three.2 (Or.inr (by decide))

theorem initial_fixed (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 4) : a n = n := by
  interval_cases n
  · rfl
  · rfl
  · exact base_three.1
  · exact base_four.1

structure Start (p : ℕ) : Prop where
  large : 5 ≤ p
  prime : p.Prime
  full : Filled (p-1)
  last : a (p-1) = p-1
  comp : ¬(a (p-1)).Prime

theorem seed : Start 5 :=
  ⟨by decide, by decide, base_four.2, base_four.1, by rw [show 5-1 = 4 by decide,base_four.1]; decide⟩

theorem history_read {n : ℕ} (hn : 2 ≤ n) (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
    (hist n).reverse.getD (i-1) 0 = a i := by
  induction n, hn using Nat.le_induction with
  | base =>
    interval_cases i <;> rfl
  | succ n hn ih =>
    have len : (hist n).length = n := by
      unfold hist; rw [terms_len]; omega
    rw [hist_step hn, List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append]
    simp only [List.length_reverse, len]
    split
    · rw [← List.getD_eq_getElem?_getD]
      exact ih (by omega)
    · have eq : i = n+1 := by omega
      subst i
      simp

def compCount (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if (p+k).Prime then compCount p k else compCount p k + 1

theorem count_le (p k : ℕ) : compCount p k ≤ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [compCount]; split <;> omega

theorem count_mono (p : ℕ) : Monotone (compCount p) := by
  apply monotone_nat_of_le_succ
  intro k
  simp only [compCount]
  split <;> omega

theorem count_strict {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k) :
    compCount p k < k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simp [compCount, hp]
    · have := ih hk'
      simp only [compCount]
      split <;> omega

/-- Position reached after scanning k candidates for composites. -/
def cpos (p k : ℕ) := p-1 + compCount p k

def CSeen (p k x : ℕ) : Prop :=
  1 ≤ x ∧ (x < p ∨ (x < p+k ∧ ¬x.Prime))

structure CompState (p k : ℕ) : Prop where
  seen : ∀ x, x ∈ hist (cpos p k) ↔ CSeen p k x
  comp : ¬(a (cpos p k)).Prime
  bound : a (cpos p k) < p+k
  last : k = p+1 → a (cpos p k) = 2*p
  values : ∀ n, p ≤ n → n ≤ cpos p k → n < a n ∧ ¬(a n).Prime

theorem comp_scan {p : ℕ} (hs : Start p) (k : ℕ) (hk : k ≤ p+1) :
    CompState p k := by
  have hl := hs.large
  have pp := hs.prime
  have endc : ¬(2*p).Prime := even_composite (by omega) ⟨p,by omega⟩
  induction k with
  | zero =>
    have h0 : cpos p 0 = p-1 := rfl
    constructor
    · intro x
      rw [h0,hs.full]
      simp only [CSeen, Nat.add_zero]
      omega
    · rw [h0]; exact hs.comp
    · rw [h0,hs.last]; omega
    · omega
    · intros; dsimp [cpos,compCount] at *; omega
  | succ k ih =>
    have old := ih (by omega)
    have key : 2 ≤ cpos p k := by dsimp [cpos]; omega
    have km : k ≤ p := by omega
    by_cases pr : (p+k).Prime
    · have pos : cpos p (k+1) = cpos p k := by simp [cpos, compCount, pr]
      constructor
      · intro x
        rw [pos, old.seen]
        unfold CSeen
        by_cases ex : x = p+k
        · subst x; simp [pr]
        · by_cases hx : x.Prime <;> simp [hx]
          omega
      · rw [pos]; exact old.comp
      · rw [pos]; have := old.bound; omega
      · intro he
        exact (endc (by rwa [show 2*p=p+k by omega])).elim
      · rw [pos]; exact old.values
    · have pos : cpos p (k+1) = cpos p k+1 := by simp [cpos, compCount, pr,Nat.add_assoc]
      have ps : smp (hist (cpos p k)) = p := by
        apply prime_pick pp
        · rw [old.seen]; simp [CSeen,pp]
        · intro x hx px
          exact (old.seen x).2 ⟨px.one_lt.le,Or.inl hx⟩
      have cs : smc (hist (cpos p k)) = p+k := by
        apply comp_pick (by omega) pr
        · rw [old.seen]; simp [CSeen]
        · intro x hx h1 hnp
          exact (old.seen x).2 ⟨by omega,Or.inr ⟨hx,hnp⟩⟩
      have aval : a (cpos p k+1) = p+k := by
        rw [value_next key, next, hist_head key]
        have := old.bound
        simp [old.comp,ps,cs,show a (cpos p k) ≠ 2*p by omega]
      have kpos : 0 < k := by
        by_contra! h
        have : k = 0 := by omega
        simp [this, pp] at pr
      have ct := count_strict pp kpos
      constructor
      · intro x
        rw [pos,hist_step key,aval,List.mem_cons, old.seen]
        unfold CSeen
        by_cases ex : x = p+k
        · subst x; simp [pr]; omega
        · by_cases hx : x.Prime <;> simp [hx] <;> omega
      · simpa [pos,aval] using pr
      · rw [pos,aval]; omega
      · intro eq
        rw [pos,aval]; omega
      · intro n hn hh
        rw [pos] at hh
        rcases eq_or_lt_of_le hh with rfl | earlier
        · rw [aval]; exact ⟨by dsimp [cpos]; omega,pr⟩
        · exact old.values n hn (by omega)

def splitPos (p : ℕ) := cpos p (p+1)

/-- Position reached after the composite scan and k candidates of the prime scan. -/
def ppos (p k : ℕ) := splitPos p + (k-compCount p k)

def PSeen (p k x : ℕ) : Prop :=
  1 ≤ x ∧ (x < p+k ∨ (x ≤ 2*p ∧ ¬x.Prime))

structure PrimeState (p k : ℕ) : Prop where
  seen : ∀ x, x ∈ hist (ppos p k) ↔ PSeen p k x
  prime : 0 < k → (a (ppos p k)).Prime
  values : ∀ n, splitPos p < n → n ≤ ppos p k →
    a n < n ∧ (a n).Prime ∧ (¬(a (n-1)).Prime → a n = p)

theorem prime_scan {p : ℕ} (hs : Start p) (cc : CompState p (p+1))
    (k : ℕ) (hk : k ≤ p+1) : PrimeState p k := by
  have hl := hs.large
  have pp := hs.prime
  have endc : ¬(2*p).Prime := even_composite (by omega) ⟨p,by omega⟩
  have epos : ppos p 0 = splitPos p := by simp [ppos,compCount]
  induction k with
  | zero =>
    constructor
    · intro x
      rw [epos]
      change x ∈ hist (cpos p (p+1)) ↔ _
      rw [cc.seen]
      unfold CSeen PSeen
      by_cases hx : x.Prime <;> simp [hx]
      omega
    · omega
    · rw [epos]; omega
  | succ k ih =>
    have old := ih (by omega)
    have key : 2 ≤ ppos p k := by dsimp [ppos,splitPos,cpos]; omega
    have ck := count_le p k
    have km : k ≤ p := by omega
    by_cases pr : (p+k).Prime
    · have pos : ppos p (k+1) = ppos p k+1 := by
        simp only [ppos, compCount, if_pos pr]; omega
      have ps : smp (hist (ppos p k)) = p+k := by
        apply prime_pick pr
        · rw [old.seen]; simp [PSeen,pr]
        · intro x hx px
          exact (old.seen x).2 ⟨px.one_lt.le,Or.inl hx⟩
      have hc := missing_comp (hist (ppos p k))
      have cb : 2*p < smc (hist (ppos p k)) := by
        by_contra! bad
        exact hc.2.2 ((old.seen _).2 ⟨by omega,Or.inr ⟨bad,hc.2.1⟩⟩)
      have aval : a (ppos p k+1) = p+k := by
        rw [value_next key, next, hist_head key,ps]
        cases k with
        | zero =>
          have last : a (ppos p 0) = 2*p := by rw [epos]; exact cc.last rfl
          simp [last,endc]
        | succ j =>
          simp [old.prime (by omega),show p+(j+1) < smc (hist (ppos p (j+1))) by omega]
      have ct := count_mono p km
      have more : compCount p (p+1) = compCount p p+1 := by
        simp [compCount,show ¬(p+p).Prime by simpa [two_mul] using endc]
      constructor
      · intro x
        rw [pos,hist_step key,aval,List.mem_cons,old.seen]
        unfold PSeen
        by_cases ex : x = p+k
        · subst x; simp; omega
        · by_cases hx : x.Prime <;> simp [hx] <;> omega
      · intro _; rwa [pos,aval]
      · intro n hn hh
        rw [pos] at hh
        rcases eq_or_lt_of_le hh with rfl | earlier
        · rw [aval]
          refine ⟨?_,pr,?_⟩
          · dsimp [ppos,splitPos,cpos]; omega
          · intro hnpr
            simp only [Nat.add_sub_cancel] at hnpr
            rcases Nat.eq_zero_or_pos k with rfl | hk'
            · omega
            · exact (hnpr (old.prime hk')).elim
        · exact old.values n hn (by omega)
    · have pos : ppos p (k+1) = ppos p k := by
        simp [ppos,compCount,pr]
      constructor
      · intro x
        rw [pos,old.seen]
        unfold PSeen
        by_cases ex : x = p+k
        · subst x; simp [pr]; omega
        · by_cases hx : x.Prime <;> simp [hx] <;> omega
      · intro _
        rw [pos]; apply old.prime
        by_contra! h
        have : k=0 := by omega
        simp [this,pp] at pr
      · rw [pos]; exact old.values

theorem end_pos {p : ℕ} (hs : Start p) : ppos p (p+1) = 2*p := by
  have := hs.large
  have := count_le p (p+1)
  dsimp [ppos,splitPos,cpos]
  omega

/-- The two scans exhaust the interval and determine its unique prime-run start. -/
theorem block {p : ℕ} (hs : Start p) :
    Filled (2*p) ∧ (a (2*p)).Prime ∧
    (∀ n, p ≤ n → n ≤ 2*p → a n ≠ n) ∧
    (∃ n, p ≤ n ∧ n ≤ 2*p ∧ (a n).Prime ∧ ¬(a (n-1)).Prime ∧ a n = p) ∧
    (∀ n, p ≤ n → n ≤ 2*p → (a n).Prime → ¬(a (n-1)).Prime → a n = p) := by
  have cc := comp_scan hs (p+1) (by omega)
  have pc := prime_scan hs cc (p+1) (by omega)
  have ep := end_pos hs
  have hl := hs.large
  have pp := hs.prime
  have low : p-1 ≤ splitPos p := by dsimp [splitPos,cpos]; omega
  have high : splitPos p < 2*p := by
    have := count_strict pp (k := p+1) (by omega)
    dsimp [splitPos,cpos]; omega
  have prim := pc.values
  rw [ep] at prim
  refine ⟨?_,ep ▸ pc.prime (by omega),?_,?_,?_⟩
  · intro x
    rw [← ep,pc.seen,ep]
    unfold PSeen
    omega
  · intro n h1 h2
    by_cases h : n ≤ splitPos p
    · exact (cc.values n h1 h).1.ne'
    · exact (prim n (by omega) h2).1.ne
  · have v := prim (splitPos p+1) (by omega) (by omega)
    have prev : ¬(a (splitPos p+1-1)).Prime := by
      simpa only [Nat.add_sub_cancel,splitPos] using cc.comp
    exact ⟨_,by omega,by omega,v.2.1,prev,v.2.2 prev⟩
  · intro n h1 h2 hn hh
    by_cases h : n ≤ splitPos p
    · exact ((cc.values n h1 h).2 hn).elim
    · exact (prim n (by omega) h2).2.2 hh

/-- Fixed positions after the block, up to the next prime block start. -/
theorem fixed_tail {p : ℕ} (hs : Start p) (hf : Filled (2*p)) (hp : (a (2*p)).Prime) :
    ∃ q, Start q ∧ 2*p+3 ≤ q ∧ Odd q ∧
      (∀ n, 2*p < n → n < q → a n = n) ∧
      (∀ n, 2*p < n → n < q → (a n).Prime → (a (n-1)).Prime) := by
  classical
  have hlarge := hs.large
  have hex : ∃ n : ℕ, 2*p+3 ≤ n ∧ n.Prime := Nat.exists_infinite_primes _
  let q := Nat.find hex
  obtain ⟨hgap, hprime⟩ : 2*p+3 ≤ q ∧ q.Prime := Nat.find_spec hex
  have no_prime : ∀ n, 2*p+2 ≤ n → n < q → ¬ n.Prime := by
    intro n hn hnq
    by_cases heq : n = 2*p+2
    · exact even_composite (by omega) ⟨p+1, by omega⟩
    · intro hnpr
      have hmin : q ≤ n := Nat.find_min' hex ⟨by omega, hnpr⟩
      omega
  have advance : ∀ n, 2*p < n → n < q → a n = n ∧ Filled n := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro hn hnq
      by_cases heq : n = 2*p
      · subst n
        exact filled_step (by omega) hf (Or.inl hp)
      · obtain ⟨_, hfull⟩ := ih (by omega) (by omega)
        exact filled_step (by omega) hfull (Or.inr (no_prime _ (by omega) hnq))
  obtain ⟨hend, hfull⟩ := advance (q-1) (by omega) (by omega)
  have hs' : Start q := ⟨by omega, hprime, hfull, hend, by
    rw [hend]
    exact no_prime _ (by omega) (by omega)⟩
  refine ⟨q, hs', hgap, hprime.odd_of_ne_two (by omega), fun n hn hq =>
    (advance n hn hq).1, ?_⟩
  intro n hn hq hnpr
  rw [(advance n hn hq).1] at hnpr
  have heq : n = 2*p+1 := by
    by_contra h
    exact no_prime n (by omega) hq hnpr
  rw [show n-1 = 2*p by omega]
  exact hp

theorem cycle (p : ℕ) (h : Start p) :
    ∃ q, Start q ∧ 5 ≤ p ∧ 2*p+3 ≤ q ∧ Odd q ∧ Odd p ∧
      (∀ n, p ≤ n → n ≤ 2*p → a n ≠ n) ∧
      (∀ n, 2*p < n → n < q → a n = n) ∧
      (∃ n, p ≤ n ∧ n ≤ 2*p ∧ (a n).Prime ∧ ¬ (a (n-1)).Prime ∧ a n = p) ∧
      (∀ n, p ≤ n → n < q → (a n).Prime → ¬ (a (n-1)).Prime → a n = p) := by
  obtain ⟨full, last, moves, jump, only⟩ := block h
  obtain ⟨q, hq, gap, oq, stays, prev⟩ := fixed_tail h full last
  have hl := h.large
  refine ⟨q,hq,hl,gap,oq,h.prime.odd_of_ne_two (by omega),moves,stays,jump,?_⟩
  intro n hn hnq hp hc
  rcases le_or_gt n (2*p) with hm | hm
  · exact only n hn hm hp hc
  · exact (hc (prev n hm hnq hp)).elim

private structure CycleSummary (S : ℕ → Prop) (p q : ℕ) : Prop where
  next_start : S q
  from_five : 5 ≤ p
  gap : 2*p+3 ≤ q
  next_odd : Odd q
  start_odd : Odd p
  moves : ∀ n, p ≤ n → n ≤ 2*p → a n ≠ n
  stays : ∀ n, 2*p < n → n < q → a n = n
  transition : ∃ n, p ≤ n ∧ n ≤ 2*p ∧ (a n).Prime ∧ ¬ (a (n-1)).Prime ∧ a n = p
  only_start : ∀ n, p ≤ n → n < q → (a n).Prime → ¬ (a (n-1)).Prime → a n = p

/-- Translate a covering by consecutive cycles into the two fixed-point claims. -/
theorem final_from_blocks (S : ℕ → Prop) (seed : S 5)
    (initial_fixed : ∀ n : ℕ, 1 ≤ n → n ≤ 4 → a n = n)
    (cycle : ∀ p, S p → ∃ q, S q ∧ 5 ≤ p ∧ 2*p+3 ≤ q ∧ Odd q ∧ Odd p ∧
      (∀ n, p ≤ n → n ≤ 2*p → a n ≠ n) ∧
      (∀ n, 2*p < n → n < q → a n = n) ∧
      (∃ n, p ≤ n ∧ n ≤ 2*p ∧ (a n).Prime ∧ ¬ (a (n-1)).Prime ∧ a n = p) ∧
      (∀ n, p ≤ n → n < q → (a n).Prime → ¬ (a (n-1)).Prime → a n = p)) :
    type_of% @OMA.S_oeis_a376201.main := by
  have step : ∀ p, S p → ∃ q, CycleSummary S p q := by
    intro p hp
    obtain ⟨q, hq, hp5, hgap, hqo, hpo, hm, hf, hex, hu⟩ := cycle p hp
    exact ⟨q, ⟨hq, hp5, hgap, hqo, hpo, hm, hf, hex, hu⟩⟩
  have cover : ∀ n, 5 ≤ n → ∃ p q, p ≤ n ∧ n < q ∧ a (p-1) = p-1 ∧
      CycleSummary S p q := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro hn
      by_cases h5 : n+1 = 5
      · obtain ⟨q, b⟩ := step 5 seed
        have := b.gap
        exact ⟨5, q, hn, by omega, initial_fixed 4 (by decide) (by decide), b⟩
      · obtain ⟨p, q, hp, hq, hprev, b⟩ := ih (by omega)
        by_cases hstay : n+1 < q
        · exact ⟨p, q, by omega, hstay, hprev, b⟩
        · have hborder : n+1 = q := by omega
          obtain ⟨r, c⟩ := step q b.next_start
          have := b.gap
          have := c.gap
          exact ⟨q, r, by omega, by omega, b.stays (q-1) (by omega) (by omega), c⟩
  have endpoint : ∀ e, 1 ≤ e → a e = e → a (e+1) ≠ e+1 → S (e+1) := by
    intro e he hfix hmove
    by_cases hsmall : e < 5
    · have hfour : e = 4 := by
        by_contra h
        exact hmove (initial_fixed (e+1) (by omega) (by omega))
      simpa only [hfour] using seed
    · obtain ⟨p, q, hp, hq, _, b⟩ := cover e (by omega)
      have hfar : 2*p < e := lt_of_not_ge fun h => b.moves e hp h hfix
      have hborder : e+1 = q := by
        by_contra h
        exact hmove (b.stays (e+1) (by omega) (by omega))
      rw [hborder]
      exact b.next_start
  constructor
  · intro i j hi hij hfixed hprev hnext
    have hfix_i := hfixed i (Finset.mem_Icc.mpr ⟨le_rfl, hij⟩)
    have hfix_j := hfixed j (Finset.mem_Icc.mpr ⟨hij, le_rfl⟩)
    obtain ⟨q, b⟩ := step (j+1) (endpoint j (by omega) hfix_j hnext)
    have hodd : Odd i := by
      by_cases hone : i = 1
      · exact ⟨0, by omega⟩
      have hmove := hprev.resolve_left hone
      by_cases hsmall : i < 5
      · exact (hmove (initial_fixed (i-1) (by omega) (by omega))).elim
      obtain ⟨p, r, hp, hr, _, c⟩ := cover i (by omega)
      have hfar : 2*p < i := lt_of_not_ge fun h => c.moves i hp h hfix_i
      have heq : i = 2*p+1 := by
        by_contra h
        exact hmove (c.stays (i-1) (by omega) (by omega))
      exact ⟨p, heq⟩
    obtain ⟨k, hk⟩ := b.start_odd
    obtain ⟨l, hl⟩ := hodd
    exact ⟨k-l, by omega⟩
  · ext e
    change (1 ≤ e ∧ a e = e ∧ a (e+1) ≠ e+1) ↔
      ∃ n, 2 ≤ n ∧ (a n).Prime ∧ ¬ (a (n-1)).Prime ∧ 3 ≤ a n ∧ e = a n - 1
    constructor
    · rintro ⟨he, hfix, hmove⟩
      obtain ⟨q, b⟩ := step (e+1) (endpoint e he hfix hmove)
      obtain ⟨n, hn, _, hpr, hnot, hv⟩ := b.transition
      have := b.from_five
      exact ⟨n, by omega, hpr, hnot, by omega, by omega⟩
    · rintro ⟨n, hn, hpr, hnot, hv3, he⟩
      by_cases hsmall : n < 5
      · have hv := initial_fixed n (by omega) (by omega)
        have hn3 : 3 ≤ n := by omega
        have hprev_prime : (n-1).Prime := by interval_cases n <;> decide
        rw [initial_fixed (n-1) (by omega) (by omega)] at hnot
        exact (hnot hprev_prime).elim
      · obtain ⟨p, q, hp, hq, hprev, b⟩ := cover n (by omega)
        have hv := b.only_start n hp hq hpr hnot
        rw [hv] at he
        subst e
        have := b.from_five
        refine ⟨by omega, hprev, ?_⟩
        rw [show p-1+1 = p by omega]
        exact b.moves p le_rfl (by omega)

end A376201

theorem OMA.solution : type_of% @OMA.S_oeis_a376201.main :=
  A376201.final_from_blocks A376201.Start A376201.seed A376201.initial_fixed A376201.cycle
