import OMAStatements.S_oeis_a214792

/-!
# The only nonprime terms of the Fibonacci first-hit union

For an odd modulus, the available Fibonacci periods restrict first hits to
at most two prime bases. No prime cube can divide a term, and 3 and 13 are
the only primes which can repeat. Distinct semiprimes have an earlier hit.
The remaining squared cofactors are checked by modular periods and
explicit square-root certificates. The even branches isolate 10 and 26.

Source: https://oeis.org/A214792
Credit: @jh005479-sudo. The period-reflection observation of @perturbedmuffin
in the A214792 desk discussion is used in the even argument.
-/


-- Match the modular power operation used by the Lean arithmetic checker.
local instance (priority := 2000) (n : Nat) [NeZero n] : HPow (Fin n) Nat (Fin n) :=
  Lean.Grind.Fin.instHPowFinNatOfNeZero
local instance (priority := 2000) (n : Nat) [NeZero n] : Pow (Fin n) Nat :=
  Lean.Grind.Fin.instPowFinNatOfNeZero

namespace A214791PrimePowers

def pair : Nat → Nat × Nat
  | 0 => (0,1)
  | i+1 => let (a,b) := pair i; (b,a+b)

/-- Adjacent Fibonacci residues, with reduction after each addition. -/
def state (m : Nat) : Nat → Nat × Nat
  | 0 => (0,1%m)
  | i+1 => let (a,b) := state m i; (b,(a+b)%m)

theorem state_spec (m i : Nat) :
    state m i = ((pair i).1%m, (pair i).2%m) := by
  induction i with
  | zero => simp [state,pair]
  | succ i ih =>
    simp only [state, pair, ih, Nat.add_mod_mod, Nat.mod_add_mod]

private theorem shift (m T : Nat) (eq : state m T = state m 0) (i : Nat) :
    state m (T+i) = state m i := by
  induction i with
  | zero => exact eq
  | succ i ih =>
    exact congrArg (fun v : Nat × Nat => (v.2,(v.1+v.2)%m)) ih

theorem index_mod (m T : Nat) (hT : 0 < T) (eq : state m T = state m 0) (i : Nat) :
    state m i = state m (i%T) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i < T
    · rw [Nat.mod_eq_of_lt small]
    · have split : i = T+(i-T) := by omega
      have hm : i%T = (i-T)%T := by
        calc _ = (T+(i-T))%T := congrArg (· % T) split
             _ = _ := Nat.add_mod_left _ _
      calc
        _ = state m (i-T) := by conv => lhs; rw [split, shift m T eq]
        _ = _ := by rw [hm]; exact ih _ (by omega)

private theorem divides_hit {n m i : Nat} (hm : m ∣ n) (hit : n ∣ (pair i).1+8) :
    ((state m i).1+8)%m=0 := by
  rw [state_spec, Nat.mod_add_mod]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hm hit)

private theorem pow_period (base modulus step start : Nat)
    (anchor : base^(start+step)%modulus = base^start%modulus) (k : Nat) :
    base^(start+step+k)%modulus = base^(start+k)%modulus := by
  rw [Nat.pow_add base (start+step) k, Nat.pow_add base start k, Nat.mul_mod, anchor, ← Nat.mul_mod]

private theorem pow_residues (p T e : Nat) (h : p^(e+2)%T=p^e%T) (j : Nat) :
    p^(e+j)%T=p^e%T ∨ p^(e+j)%T=p^(e+1)%T := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    match j with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr rfl
    | j+2 =>
      have eq := pow_period p T 2 e h j
      rw [show e+(j+2)=e+2+j by omega, eq]
      exact ih j (by omega)

private theorem mod_hit_from_phase {n m T : Nat} (hT : 0 < T) (ret : state m T=state m 0)
    (hm : m ∣ n) (hit : n ∣ (pair (n+7)).1+8) :
    ((state m ((n%T+7)%T)).1+8)%m=0 := by
  have witness := divides_hit hm hit
  rw [index_mod m T hT ret (n+7), ← Nat.mod_add_mod n T 7] at witness
  exact witness

set_option maxRecDepth 6000 in
/-- Powers 2^e, 3^e and 13^e with e ≥ 2 fail even the congruence required at the proposed index. -/
theorem exception_primes (p e : Nat) (hp : p=2 ∨ p=3 ∨ p=13) (he : 2 ≤ e) :
    ¬ p^e ∣ (pair (p^e+7)).1+8 := by
  obtain ⟨j,rfl⟩ : ∃ j, e=2+j := ⟨e-2,by omega⟩
  intro hit
  rcases hp with rfl | rfl | rfl
  · have hm : 4 ∣ 2^(2+j) := ⟨2^j,Nat.pow_add 2 2 j⟩
    have h := mod_hit_from_phase (T:=6) (by decide) (by decide) hm hit
    rcases pow_residues 2 6 2 (by decide) j with r|r <;> rw [r] at h <;> revert h <;> decide
  · cases j with
    | zero => revert hit; decide
    | succ j =>
      have hm : 27 ∣ 3^(2+(j+1)) := ⟨3^j,by rw [show 2+(j+1)=3+j by omega, Nat.pow_add]⟩
      have h := mod_hit_from_phase (T:=72) (by decide) (by decide) hm hit
      have rs := pow_residues 3 72 3 (by decide) j
      rw [show 2+(j+1)=3+j by omega] at h
      rcases rs with r|r <;> rw [r] at h <;> revert h <;> decide
  · have hm : 169 ∣ 13^(2+j) := ⟨13^j,Nat.pow_add 13 2 j⟩
    have h := mod_hit_from_phase (T:=364) (by decide) (by decide) hm hit
    rcases pow_residues 13 364 2 (by decide) j with r|r <;> rw [r] at h <;> revert h <;> decide

private def disc (v : Nat × Nat) : Int :=
  (v.2:Int)^(2 : Nat) - (v.1:Int)*v.2 - (v.1:Int)^(2 : Nat)

theorem cassini (j : Nat) : disc (pair (2*j)) = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ, pair, pair]
    simp only [disc, Int.natCast_add] at *
    grind

/-- For an odd candidate n, the neighboring Fibonacci number z satisfies
    (z−5)(z+13) ≡ 0 modulo n. The roots differ by exactly 18. -/
theorem root_constraint (n : Nat) (odd : n%2=1) (hit : n ∣ (pair (n+7)).1+8) :
    let z := ((pair (n+7)).2 : Int)
    (n:Int) ∣ (z-5)*(z+13) := by
  let f := ((pair (n+7)).1 : Int)
  let z := ((pair (n+7)).2 : Int)
  have cass := cassini ((n+7)/2)
  rw [show 2*((n+7)/2)=n+7 by omega] at cass
  change z^(2 : Nat) - f*z - f^(2 : Nat) = 1 at cass
  obtain ⟨u,hu⟩ := hit
  have e : f+8 = (n:Int)*u := by
    change ((pair (n+7)).1 : Int) + (8:Nat) = (n:Int)*(u:Int)
    rw [← Int.natCast_add, ← Int.natCast_mul, hu]
  refine ⟨(u:Int)*(z+f-8),?_⟩
  change (z-5)*(z+13) = _
  calc _ = (f+8)*(z+f-8) := by grind
       _ = _ := by rw [e, Int.mul_assoc]


private def next (v : Int × Int) : Int × Int := (v.2,v.1+v.2)
private def prev (v : Int × Int) : Int × Int := (v.2-v.1,v.1)
private def minus (v : Int × Int) : Int × Int := (-v.1,-v.2)
private def walk (k : Nat) (v : Int × Int) : Int × Int :=
  match k with
  | 0 => v
  | j+1 => next (walk j v)

private def EqMod (m : Nat) (a b : Int × Int) : Prop :=
  (m:Int) ∣ a.1-b.1 ∧ (m:Int) ∣ a.2-b.2

private theorem eq_trans {m : Nat} {a b c : Int × Int} (h : EqMod m a b) (g : EqMod m b c) :
    EqMod m a c := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  obtain ⟨⟨w,hw⟩,⟨z,hz⟩⟩ := g
  exact ⟨⟨u+w,by grind⟩,⟨v+z,by grind⟩⟩

private theorem next_mod {m : Nat} {a b : Int × Int} (h : EqMod m a b) :
    EqMod m (next a) (next b) := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  exact ⟨⟨v,hv⟩,⟨u+v,by dsimp [next]; grind⟩⟩

private theorem prev_mod {m : Nat} {a b : Int × Int} (h : EqMod m a b) :
    EqMod m (prev a) (prev b) := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  exact ⟨⟨v-u,by dsimp [prev]; grind⟩,⟨u,hu⟩⟩

private theorem walk_add (a b : Nat) (v : Int × Int) : walk (a+b) v = walk b (walk a v) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg next ih

private theorem walk_mod {a b : Int × Int} {m : Nat} (k : Nat) :
    EqMod m (walk k a) (walk k b) ↔ EqMod m a b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    constructor
    · intro h
      have cancel (v : Int × Int) : prev (next v) = v := by
        cases v; simp [prev,next]
      apply ih.mp
      have e := prev_mod h
      change EqMod m (prev (next (walk k a))) (prev (next (walk k b))) at e
      rwa [cancel,cancel] at e
    · intro h
      exact next_mod (ih.mpr h)

private theorem walk_minus (k : Nat) (a : Int × Int) : walk k (minus a) = minus (walk k a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change next (walk k (minus a)) = minus (next (walk k a))
    rw [ih]
    simp [minus,next] <;> omega

private theorem minus_mod {m : Nat} {a b : Int × Int} (h : EqMod m a b) :
    EqMod m (minus a) (minus b) := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  exact ⟨⟨-u,by dsimp [minus]; grind⟩,⟨-v,by dsimp [minus]; grind⟩⟩

private theorem walk_nat (k : Nat) :
    walk k (0,1) = (((pair k).1:Int),((pair k).2:Int)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [walk, next, ih, pair, Int.natCast_add]

/-- Return of the consecutive Fibonacci residues to (0,1). -/
def Returns (m T : Nat) : Prop :=
  (m:Int) ∣ ((pair T).1:Int) ∧ (m:Int) ∣ ((pair T).2:Int)-1

private theorem ret_iff (m T : Nat) : EqMod m (walk T (0,1)) (0,1) ↔ Returns m T := by
  simp [EqMod,walk_nat,Returns]

/-- At index s+6 the two roots for the neighboring residue give return times
    s+12 or 2s. This implication is valid for every modulus m. -/
theorem phase_returns (m s : Nat)
    (hit : (m:Int) ∣ ((pair (s+6)).1:Int)+8)
    (root : (m:Int) ∣ ((pair (s+6)).2:Int)-5 ∨ (m:Int) ∣ ((pair (s+6)).2:Int)+13) :
    Returns m (s+12) ∨ Returns m (2*s) := by
  rcases root with plus | neg
  · have h : EqMod m (walk (s+6) (0,1)) (-8,5) := by
      rw [walk_nat]
      exact ⟨by simpa using hit,plus⟩
    have e := (walk_mod 6).mpr h
    rw [← walk_add] at e
    exact Or.inl ((ret_iff m _).mp e)
  · have h : EqMod m (walk (s+6) (0,1)) (walk 6 (minus (0,1))) := by
      rw [walk_nat]
      change EqMod m _ (-8,-13)
      exact ⟨by simpa using hit,by simpa using neg⟩
    rw [walk_add] at h
    have half := (walk_mod 6).mp h
    have e := (walk_mod s).mpr half
    rw [walk_minus] at e
    have both := eq_trans e (minus_mod half)
    rw [← walk_add] at both
    apply Or.inr
    rw [Nat.two_mul]
    exact (ret_iff m _).mp (by simpa [minus] using both)


theorem cancel_power (p a : Int) (nz : p ≠ 0)
    (prime : ∀ x y : Int, p ∣ x*y → p ∣ x ∨ p ∣ y) (unit : ¬p ∣ a)
    (e : Nat) (b : Int) (h : p^e ∣ a*b) : p^e ∣ b := by
  induction e generalizing b with
  | zero => simp
  | succ e ih =>
    obtain ⟨k,hk⟩ := h
    rw [Int.pow_succ] at hk
    have hb := (prime a b ⟨p^e*k, by rw [hk]; ac_rfl⟩).resolve_left unit
    obtain ⟨w,rfl⟩ := hb
    have hcancel : a*w = p^e*k := Int.eq_of_mul_eq_mul_left nz (by
      calc p*(a*w) = a*(p*w) := by ac_rfl
           _ = _ := hk
           _ = _ := by ac_rfl)
    obtain ⟨v,hv⟩ := ih w ⟨k,hcancel⟩
    exact ⟨v,by rw [hv,Int.pow_succ]; ac_rfl⟩

/-- For each prime power dividing an odd candidate, away from 2 and 3, one of
    the two explicit times is a period. The prime hypothesis is Euclid's lemma. -/
theorem prime_power_returns (p e n : Nat) (nz : (p:Int) ≠ 0)
    (prime : ∀ x y : Int, (p:Int) ∣ x*y → (p:Int) ∣ x ∨ (p:Int) ∣ y)
    (away : ¬ (p:Int) ∣ 18) (divides : p^e ∣ n)
    (odd : n%2=1) (hit : n ∣ (pair (n+7)).1+8) :
    Returns (p^e) (n+13) ∨ Returns (p^e) (2*(n+1)) := by
  let z := ((pair (n+7)).2:Int)
  have iq := Int.ofNat_dvd.mpr divides
  have factors := Int.dvd_trans iq (root_constraint n odd hit)
  have ihit := Int.ofNat_dvd.mpr (Nat.dvd_trans divides hit)
  rw [Int.natCast_add] at ihit
  have roots : (↑(p^e):Int) ∣ z-5 ∨ (↑(p^e):Int) ∣ z+13 := by
    rw [Int.natCast_pow] at factors ⊢
    change (p:Int)^e ∣ (z-5)*(z+13) at factors
    by_cases h : (p:Int) ∣ z-5
    · have h' : ¬ (p:Int) ∣ z+13 := by
        intro hh
        have diff := Int.dvd_sub hh h
        rw [show z+13-(z-5)=18 by omega] at diff
        exact away diff
      rw [Int.mul_comm] at factors
      exact Or.inl (cancel_power _ _ nz prime h' e _ factors)
    · exact Or.inr (cancel_power _ _ nz prime h e _ factors)
  exact phase_returns (p^e) (n+1) ihit roots


/-- The two columns of the Fibonacci transfer matrix are determined by its
    second column. This identity works over the integers without reduction. -/
private theorem walk_formula (r : Nat) (v : Int × Int) :
    walk r v =
      ((((pair r).2:Int) - (pair r).1)*v.1 + (pair r).1*v.2,
       ((pair r).1:Int)*v.1 + (pair r).2*v.2) := by
  induction r with
  | zero => simp [walk,pair]
  | succ r ih =>
    simp only [walk,next,ih,pair,Int.natCast_add]
    apply Prod.ext <;> dsimp <;> grind

/-- First-order expansion of a power of a matrix congruent to the identity.
    Both discarded coordinates are explicitly multiples of d². -/
private theorem linearized (r : Nat) (d u v : Int)
    (ha : ((pair r).1:Int) = d*u) (hb : ((pair r).2:Int) = 1+d*v) (t : Nat) :
    ∃ c b : Int, ((pair (r*t)).1:Int) = (t:Int)*d*u + d*d*c ∧
      ((pair (r*t)).2:Int) = 1+(t:Int)*d*v+d*d*b := by
  induction t with
  | zero => exact ⟨0,0,by simp [pair],by simp [pair]⟩
  | succ t ih =>
    obtain ⟨c,b,hc,hb'⟩ := ih
    have h := walk_add (r*t) r (0,1)
    rw [walk_nat,walk_nat,walk_formula,ha,hb,hc,hb'] at h
    refine ⟨c+(v-u)*((t:Int)*u+d*c)+u*((t:Int)*v+d*b),
      b+u*((t:Int)*u+d*c)+v*((t:Int)*v+d*b), ?_, ?_⟩
    · have h' := congrArg Prod.fst h
      dsimp at h'
      rw [Nat.mul_succ,Int.natCast_succ,h']
      grind
    · have h' := congrArg Prod.snd h
      dsimp at h'
      rw [Nat.mul_succ,Int.natCast_succ,h']
      grind

private theorem returns_multiple {m T : Nat} (h : Returns m T) (r : Nat) :
    Returns m (T*r) := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  obtain ⟨c,b,hc,hb⟩ := linearized T m u v hu (by omega) r
  exact ⟨⟨(r:Int)*u+m*c,by grind⟩,⟨(r:Int)*v+m*b,by grind⟩⟩

private theorem reduce_return {m n t : Nat} (dvd : m ∣ n) (h : Returns n t) : Returns m t :=
  ⟨Int.dvd_trans (Int.ofNat_dvd.mpr dvd) h.1, Int.dvd_trans (Int.ofNat_dvd.mpr dvd) h.2⟩

private theorem lift_coordinate {p d T u coeff z : Int} (nz : d ≠ 0)
    (prime : ∀ x y : Int, p ∣ x*y → p ∣ x ∨ p ∣ y) (cop : ¬ p ∣ T)
    (pd : p ∣ d) (dz : p*d ∣ z) (eq : z = T*d*u+d*d*coeff) : p ∣ u := by
  obtain ⟨k,hk⟩ := dz
  obtain ⟨w,hw⟩ := pd
  apply (Or.resolve_left · cop)
  apply prime T u
  refine ⟨k-w*coeff,?_⟩
  apply Int.eq_of_mul_eq_mul_left nz
  calc d*(T*u) = z-d*d*coeff := by rw [eq]; grind
       _ = d*(p*(k-w*coeff)) := by rw [hk,hw]; grind

/-- A return time prime to p at p^e makes every return at p lift unchanged.
    The prime hypothesis is Euclid's lemma for p. -/
theorem lift_return (p e T r : Nat) (pos : 0 < p)
    (prime : ∀ x y : Int, (p:Int) ∣ x*y → (p:Int) ∣ x ∨ (p:Int) ∣ y)
    (cop : ¬ (p:Int) ∣ (T:Int)) (high : Returns (p^e) T) (base : Returns p r) :
    Returns (p^e) r := by
  cases e with
  | zero => exact ⟨Int.one_dvd _,Int.one_dvd _⟩
  | succ e =>
    induction e with
    | zero => simpa using base
    | succ e ih =>
      let d := p^(e+1)
      have dd : d ∣ p^(e+1+1) := ⟨p,Nat.pow_succ _ _⟩
      obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ih (reduce_return dd high)
      change ((pair r).1:Int) = (d:Int)*u at hu
      change ((pair r).2:Int)-1 = (d:Int)*v at hv
      have nz : (d:Int) ≠ 0 := by
        have hd : 0 < d := Nat.pow_pos pos
        exact Int.natCast_ne_zero_iff_pos.mpr hd
      have pd : (p:Int) ∣ (d:Int) := Int.ofNat_dvd.mpr
        ⟨p^e,by dsimp [d]; rw [Nat.pow_succ,Nat.mul_comm]⟩
      have h := returns_multiple high r
      rw [Nat.mul_comm T r] at h
      obtain ⟨c,b,hc,hb⟩ := linearized r d u v hu (by omega) T
      change (↑(p^(e+1+1)):Int) ∣ _ ∧ (↑(p^(e+1+1)):Int) ∣ _ at h ⊢
      have cast : (↑(p^(e+1+1)):Int) = (p:Int)*d := by
        rw [Nat.pow_succ,Int.natCast_mul,Int.mul_comm]
      rw [cast] at h ⊢
      obtain ⟨k,hk⟩ := lift_coordinate nz prime cop pd h.1 hc
      obtain ⟨w,hw⟩ := lift_coordinate (u:=v) (coeff:=b) nz prime cop pd h.2 (by omega)
      exact ⟨⟨k,by rw [hu,hk]; ac_rfl⟩,⟨w,by rw [hv,hw]; ac_rfl⟩⟩


private theorem equal_states (m i j : Nat) :
    EqMod m (walk i (0,1)) (walk j (0,1)) ↔ state m i = state m j := by
  have coord (x y : Nat) : ((m:Int) ∣ (x:Int)-y) ↔ x%m=y%m := by
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      ← Int.natCast_emod, ← Int.natCast_emod]
    exact Int.ofNat_inj
  simp only [EqMod, walk_nat,state_spec,Prod.mk.injEq,coord]

private theorem bounded_return (p : Nat) (hp : 0 < p) :
    ∃ r, 0 < r ∧ r ≤ p*p ∧ Returns p r := by
  let box := (List.range p).flatMap fun a => (List.range p).map (a, ·)
  have size : box.length = p*p := by
    simp [box, List.length_flatMap, List.map_const', List.sum_replicate_nat]
  have inside (i : Nat) : state p i ∈ box := by
    simp only [box,state_spec,List.mem_flatMap,List.mem_map,List.mem_range]
    exact ⟨_,Nat.mod_lt _ hp,_,Nat.mod_lt _ hp,rfl⟩
  suffices dup : ∃ i j, i < j ∧ j ≤ p*p ∧ state p j=state p i by
    obtain ⟨i,j,lt,le,eq⟩ := dup
    have e := (equal_states p j i).mpr eq
    rw [show j = (j-i)+i by omega,walk_add] at e
    exact ⟨j-i,by omega,by omega,(ret_iff _ _).mp ((walk_mod i).mp e)⟩
  apply Classical.byContradiction
  intro none
  let indices := List.range (p*p+1)
  have nd : (indices.map (state p)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ hj lt eq
    exact none ⟨i,j,lt,by have := List.mem_range.mp hj; omega,eq.symm⟩
  have subset : indices.map (state p) ⊆ box := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact inside i
  have bound := nd.length_le_of_subset subset
  simp only [indices,List.length_map,List.length_range,size] at bound
  omega

private theorem earlier_hit {n r : Nat} (pos : 0 < r) (small : r ≤ n) (ret : Returns n r)
    (hit : n ∣ (pair (n+7)).1+8) :
    ∃ i, 0 < i ∧ i < n+7 ∧ n ∣ (pair i).1+8 := by
  let i := n+7-r
  have back : r+i=n+7 := by dsimp [i]; omega
  have e := shift n r ((equal_states n r 0).mp ((ret_iff n r).mpr ret)) i
  rw [back] at e
  have h := divides_hit (Nat.dvd_refl n) hit
  rw [e, state_spec, Nat.mod_add_mod] at h
  exact ⟨i,by dsimp [i];omega,by dsimp [i];omega,Nat.dvd_of_mod_eq_zero h⟩


theorem euclid (p : Nat) (divisors : ∀ d, d ∣ p → d=1 ∨ d=p)
    (x y : Int) (h : (p:Int) ∣ x*y) : (p:Int) ∣ x ∨ (p:Int) ∣ y := by
  rw [Int.ofNat_dvd_left,Int.natAbs_mul] at h
  rw [Int.ofNat_dvd_left,Int.ofNat_dvd_left]
  rcases divisors _ (Nat.gcd_dvd_left p x.natAbs) with h1 | h2
  · exact Or.inr ((Nat.coprime_iff_gcd_eq_one.mpr h1).dvd_of_dvd_mul_left h)
  · exact Or.inl (h2 ▸ Nat.gcd_dvd_right p x.natAbs)

theorem prime_conditions (p : Nat) (hp : 1 < p) (ne : ¬ (p=2 ∨ p=3 ∨ p=13))
    (divisors : ∀ d, d ∣ p → d=1 ∨ d=p) :
    p%2=1 ∧ ¬ (p:Int) ∣ 18 ∧ ¬ p ∣ 13 := by
  have odd : p%2=1 := by
    by_cases h : p%2=0
    · rcases divisors 2 (Nat.dvd_of_mod_eq_zero h) with bad|e <;> omega
    · omega
  refine ⟨odd,?_,?_⟩
  · intro h
    have hd : p ∣ 18 := Int.ofNat_dvd.mp h
    have possible := (by decide : ∀ x < 19, x ∣ 18 →
      x=1 ∨ x=2 ∨ x=3 ∨ x=6 ∨ x=9 ∨ x=18) p (by have := Nat.le_of_dvd (by decide) hd; omega) hd
    rcases possible with h|h|h|h|h|h <;> subst p <;> simp_all
    have := divisors 3 (by decide)
    omega
  · intro h
    have := (by decide : ∀ x < 14, x ∣ 13 → x=1 ∨ x=13) p
      (by have := Nat.le_of_dvd (by decide) h; omega) h
    omega

/-- A prime power dividing an odd congruence candidate has the same return
    times as its base prime, provided p is outside {2,3,13}. -/
theorem unchanged_returns (p e n r : Nat) (hp : 1 < p)
    (divisors : ∀ d, d ∣ p → d=1 ∨ d=p) (ne : ¬ (p=2 ∨ p=3 ∨ p=13))
    (pd : p ∣ n) (qd : p^e ∣ n) (odd : n%2=1) (hit : n ∣ (pair (n+7)).1+8)
    (base : Returns p r) : Returns (p^e) r := by
  obtain ⟨_,away,not13⟩ := prime_conditions p hp ne divisors
  have prime := euclid p divisors
  rcases prime_power_returns p e n (Int.natCast_ne_zero_iff_pos.mpr (by omega))
    prime away qd odd hit with pos | neg
  · apply lift_return p e (n+13) r (by omega) prime _ pos base
    intro h
    exact not13 ((Nat.dvd_add_iff_right pd).mpr (Int.ofNat_dvd.mp h))
  · apply lift_return p e (2*(n+1)) r (by omega) prime _ neg base
    intro h
    rw [Int.natCast_mul] at h
    rcases prime _ _ h with h2 | h1
    · have := Nat.le_of_dvd (by decide : 0 < 2) (Int.ofNat_dvd.mp h2)
      omega
    · have := Nat.dvd_one.mp ((Nat.dvd_add_iff_right pd).mpr (Int.ofNat_dvd.mp h1))
      omega

/-- No composite prime power has its first positive Fibonacci hit of −8 at
    index p^e+7. If it is a hit at all, a strictly earlier positive hit exists. -/
theorem prime_power_excluded (p e : Nat) (hp : 1 < p) (he : 2 ≤ e)
    (divisors : ∀ d, d ∣ p → d=1 ∨ d=p) (hit : p^e ∣ (pair (p^e+7)).1+8) :
    ∃ i, 0 < i ∧ i < p^e+7 ∧ p^e ∣ (pair i).1+8 := by
  by_cases special : p=2 ∨ p=3 ∨ p=13
  · exact False.elim (exception_primes p e special he hit)
  obtain ⟨r,pos,bound,base⟩ := bounded_return p (by omega)
  have pd : p ∣ p^e := by
    obtain ⟨k,rfl⟩ : ∃ k, e=k+1 := ⟨e-1,by omega⟩
    exact ⟨p^k,by rw [Nat.pow_succ,Nat.mul_comm]⟩
  have odd := (prime_conditions p hp special divisors).1
  have lifted := unchanged_returns p e (p^e) r hp divisors special pd (Nat.dvd_refl _)
    (by rw [Nat.pow_mod,odd]; simp) hit base
  apply earlier_hit pos _ lifted hit
  exact Nat.le_trans bound ((show p^(2 : Nat) = p*p by simp [Nat.pow_succ]) ▸
    Nat.pow_le_pow_right (n:=p) (by omega) he)

end A214791PrimePowers

namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib n + fib (n+1)

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1,k+1 => choose n k + choose n (k+1)

private theorem above (n k : Nat) (h : n < k) : choose n k=0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [choose]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose,ih k (by omega),ih (k+1) (by omega)]

private theorem diagonal (n : Nat) : choose n n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose,ih,above n (n+1) (by omega)]

private theorem weighted (n k : Nat) :
    (k+1)*choose (n+1) (k+1)=(n+1)*choose n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      have step:=ih 0
      simp only [choose, Nat.zero_add, Nat.one_mul, Nat.mul_one] at step ⊢
      omega
    | succ k =>
      have left:=ih k
      have right:=ih (k+1)
      have mid : choose (n+1) (k+1) = choose n k + choose n (k+1) := rfl
      rw [show choose (n+2) (k+2) = choose (n+1) (k+1)+choose (n+1) (k+2) from rfl]
      grind only

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => total f k+f k

private theorem sum_add (f g : Nat → Nat) (n : Nat) :
    total (fun k => f k+g k) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih];omega

private theorem drop (f : Nat → Nat) (n : Nat) :
    total f (n+1) = f 0 + total (fun k => f (k+1)) n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [show total f (n+2)=total f (n+1)+f (n+1) from rfl,ih,total];omega

def binomialFib (n t : Nat) := total (fun k => choose n k * fib (t+k)) (n+1)

private theorem sum_succ (n t : Nat) : binomialFib (n+1) t = binomialFib n t + binomialFib n (t+1) := by
  let left (k : Nat) := choose n k * fib (t+1+k)
  let right (k : Nat) := choose n (k+1) * fib (t+(k+1))
  have split (k : Nat) : choose (n+1) (k+1)*fib (t+(k+1)) = left k+right k := by
    simp [left,right,choose,Nat.add_assoc,Nat.add_mul,Nat.add_comm 1 k]
  have all : (fun k => choose (n+1) (k+1)*fib (t+(k+1)))=(fun k => left k+right k) := funext split
  have last : right n = 0 := by simp [right,above n (n+1) (by omega)]
  have middle : binomialFib n t=fib t+total right n := by
    unfold binomialFib;rw [drop];simp [right,choose]
  change total _ (n+2)=_
  rw [drop,all,sum_add,show total right (n+1)=total right n+right n from rfl,last,middle]
  change 1*fib (t+0)+(total left (n+1)+(total right n+0)) = fib t+total right n+total left (n+1)
  simp only [Nat.add_zero,Nat.one_mul]
  omega

theorem convolution (n t : Nat) : binomialFib n t = fib (2*n+t) := by
  induction n generalizing t with
  | zero => simp [binomialFib,total,choose]
  | succ n ih =>
    rw [sum_succ,ih,ih]
    have arg : 2*(n+1)+t=(2*n+t)+2 := by omega
    rw [arg,fib]
    simp [Nat.add_assoc]

def PrimeFactor (p : Nat) := 1 < p ∧ ∀ x y : Nat, p∣x*y → p∣x ∨ p∣y

private theorem interior {p : Nat} (hp : PrimeFactor p) (k : Nat) (hk : 0 < k) (lt : k < p) :
    p ∣ choose p k := by
  have w:=weighted (p-1) (k-1)
  rw [show p-1+1=p by omega,show k-1+1=k by omega] at w
  have h : p∣k*choose p k := ⟨choose (p-1) (k-1),w⟩
  rcases hp.2 _ _ h with bad|good
  · have := Nat.le_of_dvd hk bad;omega
  · exact good

private theorem middle_divides {p : Nat} (hp : PrimeFactor p) (t m : Nat) (hm : m < p) :
    p ∣ total (fun k => choose p (k+1)*fib (t+(k+1))) m := by
  induction m with
  | zero => exact Nat.dvd_zero p
  | succ m ih =>
    apply Nat.dvd_add (ih (by omega))
    exact Nat.dvd_mul_right_of_dvd (interior hp (m+1) (by omega) hm) _

/-- The congruence F_(2p+t) ≡ F_t + F_(p+t) for every prime p. -/
theorem frobenius {p : Nat} (hp : PrimeFactor p) (t : Nat) :
    fib (2*p+t)%p = (fib t+fib (p+t))%p := by
  rw [← convolution]
  unfold binomialFib
  rw [total,diagonal]
  have n := hp.1
  have split:=drop (fun k=>choose p k*fib (t+k)) (p-1)
  rw [show p-1+1=p by omega] at split
  rw [split]
  have hm:=middle_divides hp t (p-1) (by omega)
  rcases hm with ⟨u,hu⟩
  simp only [choose,Nat.add_zero,Nat.one_mul] at *
  rw [hu,Nat.add_comm t p]
  rw [Nat.add_right_comm, Nat.add_mul_mod_self_left]

def power : Nat → Nat × Nat
  | 0 => (1,0)
  | n+1 => let (a,b):=power n; (b,a+b)

theorem fib_power (n : Nat) : (power n).2 = fib n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 =>
    change (power n).2+(power (n+1)).2=fib n+fib (n+1)
    rw [fib_power n,fib_power (n+1)]

def product (x y : Nat × Nat) : Nat × Nat :=
  (x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1+x.2*y.2)

theorem power_add (i j : Nat) : power (i+j) = product (power i) (power j) := by
  induction j with
  | zero => simp [power,product]
  | succ j ih =>
    rw [Nat.add_succ]
    change ((power (i+j)).2,(power (i+j)).1+(power (i+j)).2)=_
    rw [ih]
    simp only [product,power]
    congr 1 <;> grobner

theorem det_sq (p : Nat) [NeZero p] (n : Nat) :
    let a : Fin p := (power n).1
    let b : Fin p := (power n).2
    (a^(2 : Nat)+a*b-b^(2 : Nat))^(2 : Nat)=1 := by
  induction n with
  | zero => change (((1:Fin p)^(2 : Nat)+1*0-0^(2 : Nat))^(2 : Nat))=1; grobner
  | succ n ih =>
    dsimp only [power] at *
    have eq : (((power n).1+(power n).2 : Nat):Fin p)=
      ((power n).1:Fin p)+((power n).2:Fin p) := natCast_add ..
    rw [eq]
    grobner

theorem zero_product {p : Nat} [NeZero p] (hp : PrimeFactor p) (x y : Fin p)
    (eq : x*y=0) : x=0 ∨ y=0 := by
  have val := congrArg Fin.val eq
  have h : p ∣ x.val*y.val := Nat.dvd_of_mod_eq_zero (by simpa [Fin.val_mul] using val)
  rcases hp.2 _ _ h with h|h
  · exact Or.inl (Fin.ext (by simpa [Nat.mod_eq_of_lt x.isLt] using Nat.mod_eq_zero_of_dvd h))
  · exact Or.inr (Fin.ext (by simpa [Nat.mod_eq_of_lt y.isLt] using Nat.mod_eq_zero_of_dvd h))

theorem cast_frobenius {p : Nat} [NeZero p] (hp : PrimeFactor p) (t : Nat) :
    (fib (2*p+t):Fin p)=(fib t:Fin p)+(fib (p+t):Fin p) := by
  rw [← natCast_add]
  apply Fin.ext
  exact frobenius hp t

private theorem algebra {p : Nat} [NeZero p] (hp : PrimeFactor p) (a b : Fin p)
    (u : a^(2 : Nat)+b^(2 : Nat)=a+1) (v : 2*a*b+b^(2 : Nat)=b)
    (det : (a^(2 : Nat)+a*b-b^(2 : Nat))^(2 : Nat)=1) (hit : 13*a+21*b+21=0) :
    (5:Fin p)=0 ∨ (13:Fin p)=0 ∨ (42:Fin p)=0 := by
  have prod : b*(2*a+b-1)=0 := by clear u det hit hp; grobner
  rcases zero_product hp _ _ prod with hb|trace
  · left
    subst b
    have eq : a^(2 : Nat)=a+1 := by clear det hit v prod hp; grobner
    have sq : (a^(2 : Nat))^(2 : Nat)=1 := by clear hit v prod hp u eq; grobner
    clear det hit u v prod hp
    rw [eq] at sq
    have lin : 3*a+1=0 := by grobner
    have k : (3*a)^(2 : Nat)=1 := by clear eq sq; grobner
    clear sq
    grobner
  · clear det prod v
    have prod : (5:Fin p)*(a*(a-1))=0 := by clear hp hit; grobner
    rcases zero_product hp _ _ prod with h|h
    · exact Or.inl h
    rcases zero_product hp _ _ h with zero|one
    · exact Or.inr (Or.inr (by clear u prod hp; grobner))
    · exact Or.inr (Or.inl (by clear u prod hp; grobner))

private theorem fib_succ (j : Nat) : fib (j+1)=(power j).1+(power j).2 := (fib_power (j+1)).symm

private theorem fib_seven (j : Nat) : fib (j+7)=13*(power j).1+21*(power j).2 := by
  rw [← fib_power,power_add,show power 7=(8,13) from rfl]
  simp only [product]
  grobner

theorem cast_zero {p : Nat} [NeZero p] {x : Nat} (h : p∣x) : (x : Fin p)=0 :=
  Fin.ext (Nat.mod_eq_zero_of_dvd h)

theorem divides_cast {p : Nat} [NeZero p] (x : Nat) (h : (x:Fin p)=0) : p∣x :=
  Nat.dvd_of_mod_eq_zero (congrArg Fin.val h)

private theorem possible {p : Nat} (hp : PrimeFactor p) (hit : 2*p∣fib (2*p+7)+8) :
    p∣5 ∨ p∣13 ∨ p∣42 := by
  have hp1:=hp.1
  letI : NeZero p := ⟨by omega⟩
  let a : Fin p := (power p).1
  let b : Fin p := (power p).2
  have dbl : power (2*p) = product (power p) (power p) := by
    rw [show 2*p=p+p by omega,power_add]
  have h0 := cast_frobenius hp 0
  simp only [Nat.add_zero,← fib_power,dbl,show power 0=(1,0) from rfl,
    product,natCast_add,natCast_mul,natCast_zero] at h0
  have v : 2*a*b+b^(2 : Nat)=b := by dsimp [a,b]; grobner
  have h1 := cast_frobenius hp 1
  simp only [fib_succ,dbl,show power 0=(1,0) from rfl,product,natCast_add,natCast_mul,natCast_one,natCast_zero] at h1
  have u : a^(2 : Nat)+b^(2 : Nat)=a+1 := by dsimp [a,b] at *; grobner
  have h7 := cast_frobenius hp 7
  have h := cast_zero (p:=p) (Nat.dvd_trans (show p∣2*p from Nat.dvd_mul_left p 2) hit)
  rw [natCast_add] at h
  rw [h7,show fib 7=13 from rfl,fib_seven] at h
  simp only [natCast_add,natCast_mul] at h
  have line : 13*a+21*b+21=0 := by dsimp [a,b]; grobner
  rcases algebra hp a b u v (det_sq p p) line with h|h|h
  · exact Or.inl (divides_cast _ h)
  · exact Or.inr (Or.inl (divides_cast _ h))
  · exact Or.inr (Or.inr (divides_cast _ h))

/-- The necessary Fibonacci congruence alone forces p=13; first-hit minimality is unnecessary. -/
theorem twice_prime {p : Nat} (hp : PrimeFactor p) (hit : 2*p∣fib (2*p+7)+8) : p=13 := by
  have upper : p ≤ 42 := by
    rcases possible hp hit with h|h|h
    · have := Nat.le_of_dvd (by decide : 0 < 5) h; omega
    · have := Nat.le_of_dvd (by decide : 0 < 13) h; omega
    · exact Nat.le_of_dvd (by decide : 0 < 42) h
  have small : ∀ i : Fin 43, 1 < i.val → 2*i.val ∣ (power (2*i.val+7)).2+8 → i.val=13 :=
    by decide +kernel
  apply small ⟨p,by omega⟩ hp.1
  simpa only [fib_power] using hit

end A214791TwicePrime

namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

def phase (m : Nat) [NeZero m] (k : Nat) : Fin m × Fin m :=
  ((power k).1,(power k).2)

def mul {m : Nat} (x y : Fin m × Fin m) :=
  (x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1+x.2*y.2)

theorem ph_add (m : Nat) [NeZero m] (i j : Nat) :
    phase m (i+j)=mul (phase m i) (phase m j) := by
  simp only [phase,power_add,product,mul,natCast_add,natCast_mul]

theorem period {m T : Nat} [NeZero m] (ret : phase m T=(1,0)) (k j : Nat) :
    phase m (T*k+j)=phase m j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show T*(k+1)+j=T+(T*k+j) by grobner,ph_add,ret,ih]
    apply Prod.ext <;> simp only [mul] <;> grobner

theorem index_mod {m T : Nat} [NeZero m] (ret : phase m T=(1,0)) (j : Nat) :
    phase m j = phase m (j%T) := by
  conv => lhs; rw [← Nat.div_add_mod j T]
  exact period ret (j/T) (j%T)

theorem roots {p : Nat} (hp : PrimeFactor p) [NeZero p] :
    p∣5 ∨ phase p p=(0,1) ∨ phase p p=(1,-1) := by
  let a : Fin p := (power p).1
  let b : Fin p := (power p).2
  have dbl : power (2*p) = product (power p) (power p) := by
    rw [show 2*p=p+p by omega,power_add]
  have h0 := cast_frobenius hp 0
  simp only [Nat.add_zero,← fib_power,dbl,show power 0=(1,0) from rfl,
    product,natCast_add,natCast_mul,natCast_zero] at h0
  have v : 2*a*b+b^(2 : Nat)=b := by dsimp [a,b]; grobner
  have h1 := cast_frobenius hp 1
  have fs (j : Nat) : fib (j+1)=(power j).1+(power j).2 := (fib_power (j+1)).symm
  simp only [fs,dbl,show power 0=(1,0) from rfl,product,natCast_add,natCast_mul,natCast_one,natCast_zero] at h1
  have u : a^(2 : Nat)+b^(2 : Nat)=a+1 := by dsimp [a,b] at *; grobner
  have det : (a^(2 : Nat)+a*b-b^(2 : Nat))^(2 : Nat)=1 := det_sq p p
  change p∣5 ∨ (a,b)=(0,1) ∨ (a,b)=(1,-1)
  clear h0 h1 dbl fs
  have split : b*(2*a+b-1)=0 := by clear det u hp; grobner
  rcases zero_product hp _ _ split with hb|ht
  · apply Or.inl
    apply divides_cast 5
    have eq : a^(2 : Nat)=a+1 := by clear det v split hp; grobner
    have sq : (a^(2 : Nat))^(2 : Nat)=1 := by clear u v split hp eq; grobner
    clear det u v split hp hb
    rw [eq] at sq
    have lin : 3*a+1=0 := by grobner
    have k : (3*a)^(2 : Nat)=1 := by clear eq sq; grobner
    clear sq
    grobner
  · clear det split v
    have q : (5:Fin p)*(a*(a-1))=0 := by clear hp; grobner
    rcases zero_product hp _ _ q with h|h
    · exact Or.inl (divides_cast 5 h)
    rcases zero_product hp _ _ h with ha|ha
    · apply Or.inr;apply Or.inl;apply Prod.ext
      · exact ha
      · change b=1;clear u q hp h; grobner
    · apply Or.inr;apply Or.inr;apply Prod.ext
      · change a=1;clear u q hp h;grobner
      · change b= -1;clear u q hp h;grobner

theorem split_period {p : Nat} [NeZero p] (pos : 1 < p) (r : phase p p=(0,1)) :
    phase p (p-1)=(1,0) := by
  have step := ph_add p (p-1) 1
  rw [show p-1+1=p by omega,r,show phase p 1=(0,1) from rfl] at step
  have f:=congrArg Prod.fst step
  have g:=congrArg Prod.snd step
  apply Prod.ext <;> dsimp [mul] at * <;> grobner

theorem inert_period {p : Nat} [NeZero p] (r : phase p p=(1,-1)) :
    phase p (2*(p+1))=(1,0) := by
  have half : phase p (p+1)=(-1,0) := by
    rw [ph_add,r,show phase p 1=(0,1) from rfl]
    apply Prod.ext <;> dsimp [mul] <;> grobner
  rw [show 2*(p+1)=(p+1)+(p+1) by omega,ph_add,half]
  apply Prod.ext <;> dsimp [mul] <;> grobner

theorem split_index {p : Nat} (pos : 1 < p) (e : Nat) : ∃ u, p^e=(p-1)*u+1 := by
  have eq : p=(p-1)+1 := by omega
  induction e with
  | zero => exact ⟨0,by simp⟩
  | succ e ih => obtain ⟨u,hu⟩:=ih;exact ⟨u*p+1,by rw [Nat.pow_succ,hu];grobner⟩

theorem inert_index {p : Nat} (pos : 1 < p) (e : Nat) :
    (∃ u, p^e=(p+1)*u+1) ∨ (∃ u, p^e=(p+1)*u+p) := by
  have eq : p=(p-1)+1 := by omega
  induction e with
  | zero => exact Or.inl ⟨0,by simp⟩
  | succ e ih =>
    rw [Nat.pow_succ]
    rcases ih with ⟨u,hu⟩|⟨u,hu⟩
    · exact Or.inr ⟨u*p,by rw [hu];grobner⟩
    · exact Or.inl ⟨u*p+(p-1),by rw [hu];grobner⟩

/-- A candidate prime divides 5, 13 or 42, uniformly in the exponent. -/
theorem restrict_prime {p : Nat} (hp : PrimeFactor p) (e : Nat)
    (hit : p∣fib (2*p^e+7)+8) : p∣5 ∨ p∣13 ∨ p∣42 := by
  have pos:=hp.1
  letI : NeZero p := ⟨by omega⟩
  have lift (j : Nat) (h : phase p (2*p^e+7)=phase p j) : p∣fib j+8 := by
    apply divides_cast (fib j+8)
    have eq := congrArg Prod.snd h
    change ((power (2*p^e+7)).2:Fin p)=((power j).2:Fin p) at eq
    rw [fib_power,fib_power] at eq
    have z := cast_zero hit
    rw [natCast_add,eq] at z
    simpa only [natCast_add] using z
  rcases roots hp with hp5|split|inert
  · exact Or.inl hp5
  · obtain ⟨u,hu⟩:=split_index pos e
    have idx : 2*p^e+7=(p-1)*(2*u)+9 := by rw [hu];grobner
    exact Or.inr (Or.inr (lift 9 (by rw [idx,period (split_period pos split)])))
  · have ret:=inert_period inert
    rcases inert_index pos e with ⟨u,hu⟩|⟨u,hu⟩
    · have idx : 2*p^e+7=2*(p+1)*u+9 := by rw [hu];grobner
      exact Or.inr (Or.inr (lift 9 (by rw [idx,period ret])))
    · have idx : 2*p^e+7=2*(p+1)*(u+1)+5 := by rw [hu];grobner
      exact Or.inr (Or.inl (lift 5 (by rw [idx,period ret])))


private theorem high_residues (p T k : Nat) (cycle : p^(4 : Nat)%T=p^(2 : Nat)%T) :
    p^(2+k)%T = p^(2 : Nat)%T ∨ p^(2+k)%T=p^(3 : Nat)%T := by
  match k with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | k+2 =>
    have recurs : p^(2+(k+2))%T=p^(2+k)%T := by
      rw [show 2+(k+2)=4+k by omega,Nat.pow_add p 4 k,Nat.mul_mod,cycle,← Nat.mul_mod,← Nat.pow_add]
    rw [recurs]
    exact high_residues p T k cycle

private theorem small_power (p m T : Nat) [NeZero m] (k : Nat)
    (ret : phase m T=(1,0)) (cycle : p^(4 : Nat)%T=p^(2 : Nat)%T)
    (fail2 : (phase m ((2*(p^(2 : Nat)%T)+7)%T)).2+8≠0)
    (fail3 : (phase m ((2*(p^(3 : Nat)%T)+7)%T)).2+8≠0) :
    ¬ m∣fib (2*p^(2+k)+7)+8 := by
  intro hit
  have z:=cast_zero hit
  rw [natCast_add,← fib_power] at z
  change (phase m (2*p^(2+k)+7)).2+8=0 at z
  rw [index_mod ret] at z
  have rem : (2*p^(2+k)+7)%T=(2*(p^(2+k)%T)+7)%T := by
    rw [Nat.add_mod (2*p^(2+k)),Nat.add_mod (2*(p^(2+k)%T)),
      Nat.mul_mod 2 (p^(2+k)),Nat.mul_mod 2 (p^(2+k)%T),Nat.mod_mod]
  rw [rem] at z
  rcases high_residues p T k cycle with h|h
  · rw [h] at z; exact fail2 z
  · rw [h] at z; exact fail3 z

private theorem sq_div (p k : Nat) : p^(2 : Nat) ∣ 2*p^(2+k) :=
  ⟨2*p^k,by rw [Nat.pow_add];grobner⟩

private theorem local_exclusion (p k : Nat) (options : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=13) :
    ¬ 2*p^(2+k)∣fib (2*p^(2+k)+7)+8 := by
  intro hit
  have square := Nat.dvd_trans (sq_div p k) hit
  rcases options with h|h|h|h|h <;> subst p
  · exact small_power 2 4 6 k (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) square
  · have even := Nat.dvd_trans (Nat.dvd_mul_right 2 (3^(2+k))) hit
    exact small_power 3 2 3 k (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) even
  · exact small_power 5 25 100 k (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) square
  · exact small_power 7 49 112 k (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) square
  · exact small_power 13 169 364 k (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) square

/-- Among twice prime powers, only 2*13^(1 : Nat) passes the necessary Fibonacci congruence. -/
theorem twice_prime_power {p e : Nat} (hp : PrimeFactor p) (positive : 0 < e)
    (hit : 2*p^e ∣ fib (2*p^e+7)+8) : p=13 ∧ e=1 := by
  cases e with
  | zero => omega
  | succ k =>
    cases k with
    | zero => exact ⟨twice_prime hp (by simpa using hit),rfl⟩
    | succ k =>
      have changeExp : k+1+1=2+k := by omega
      rw [changeExp] at hit
      have divides : p∣2*p^(2+k) := ⟨2*p^(1+k),by rw [show 2+k=(1+k)+1 by omega,Nat.pow_succ];grobner⟩
      have bound := restrict_prime hp (2+k) (Nat.dvd_trans divides hit)
      have picks : p∣2 ∨ p∣3 ∨ p∣5 ∨ p∣7 ∨ p∣13 := by
        rcases bound with h|h|h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        rcases hp.2 2 21 h with two|rest
        · exact Or.inl two
        rcases hp.2 3 7 rest with three|seven
        · exact Or.inr (Or.inl three)
        · exact Or.inr (Or.inr (Or.inr (Or.inl seven)))
      have upper : p ≤ 13 := by
        rcases picks with h|h|h|h|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
      have table : ∀ i : Fin 14, 1 < i.val →
          (i.val∣2 ∨ i.val∣3 ∨ i.val∣5 ∨ i.val∣7 ∨ i.val∣13) →
          i.val=2 ∨ i.val=3 ∨ i.val=5 ∨ i.val=7 ∨ i.val=13 := by decide +kernel
      exact False.elim (local_exclusion p k (table ⟨p,by omega⟩ hp.1 picks) hit)

end A214791TwicePrime

namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

private def det {m : Nat} [NeZero m] (v : Fin m × Fin m) :=
  v.1^(2 : Nat)+v.1*v.2-v.2^(2 : Nat)

private theorem odd_det (m : Nat) [NeZero m] (j : Nat) : det (phase m (2*j+1))= -1 := by
  induction j with
  | zero => change det ((0,1):Fin m × Fin m)= -1; dsimp [det];grobner
  | succ j ih =>
    rw [show 2*(j+1)+1=(2*j+1)+2 by omega,ph_add,show phase m 2=(1,1) from rfl]
    dsimp [mul,det] at *;grobner

theorem inverse_odd {m : Nat} [NeZero m] (i j : Nat) (odd : j%2=1)
    (ret : phase m (i+j)=(1,0)) : (phase m i).2=(phase m j).2 := by
  rw [ph_add] at ret
  have u:=congrArg Prod.fst ret
  have v:=congrArg Prod.snd ret
  have d:=odd_det m (j/2)
  rw [show 2*(j/2)+1=j by omega] at d
  dsimp [mul,det] at u v d
  grobner

/-- A fixed even cofactor gives a finite list of primes that applies at all exponents. -/
theorem even_cofactor {p : Nat} (hp : PrimeFactor p) (c e : Nat)
    (hit : p∣fib ((2*c)*p^e+7)+8) :
    p∣5 ∨ p∣fib (2*c+7)+8 ∨ p∣fib (if 2*c ≤ 7 then 7-2*c else 2*c-7)+8 := by
  have pos:=hp.1
  letI : NeZero p := ⟨by omega⟩
  let i:=(2*c)*p^e+7
  have lift (j : Nat) (h : (phase p i).2=(phase p j).2) : p∣fib j+8 := by
    apply divides_cast (fib j+8)
    change ((power i).2:Fin p)=((power j).2:Fin p) at h
    rw [fib_power,fib_power] at h
    have z:=cast_zero hit
    change ((fib i+8:Nat):Fin p)=0 at z
    rw [natCast_add,h] at z
    simpa only [natCast_add] using z
  rcases roots hp with five|split|inert
  · exact Or.inl five
  · obtain ⟨u,hu⟩:=split_index pos e
    have idx : i=(p-1)*(2*c*u)+(2*c+7) := by dsimp [i];rw [hu];grobner
    exact Or.inr (Or.inl (lift _ (by rw [idx,period (split_period pos split)])))
  · have ret:=inert_period inert
    rcases inert_index pos e with ⟨u,hu⟩|⟨u,hu⟩
    · have idx : i=(2*(p+1))*(c*u)+(2*c+7) := by dsimp [i];rw [hu];grobner
      exact Or.inr (Or.inl (lift _ (by rw [idx,period ret])))
    · apply Or.inr;apply Or.inr
      by_cases short : 2*c ≤ 7
      · rw [if_pos short]
        have diff : 7-2*c+2*c=7 := by omega
        have idx : i=(2*(p+1))*(c*u+c)+(7-2*c) := by dsimp [i];rw [hu];grobner
        exact lift _ (by rw [idx,period ret])
      · rw [if_neg short]
        have diff : 2*c-7+7=2*c := by omega
        have idx : i+(2*c-7)=(2*(p+1))*(c*u+c)+0 := by dsimp [i];rw [hu];grobner
        exact lift _ (inverse_odd i _ (by omega) (by rw [idx,period ret];rfl))


private def primeTable : List Nat → Prop
  | [] => True
  | q::qs => (∀ i : Fin (q+1), 1 < i.val → i.val∣q → i.val=q) ∧ primeTable qs

private theorem prime_from_small (q cut : Nat) (big : q < (cut+1)^(2 : Nat))
    (trial : ∀ i : Fin (cut+1), 1 < i.val → ¬ i.val∣q) :
    ∀ i : Fin (q+1), 1 < i.val → i.val∣q → i.val=q := by
  intro i hi ⟨j,hj⟩
  by_cases one : j=1
  · simpa [one] using hj.symm
  have pos : 1 < j := by
    by_cases zero : j=0
    · simp [zero] at hj;omega
    · omega
  have a : cut < i.val := by
    by_cases small : i.val ≤ cut
    · exact False.elim (trial ⟨i.val,Nat.lt_succ_of_le small⟩ hi ⟨j,hj⟩)
    · omega
  have b : cut < j := by
    by_cases small : j ≤ cut
    · exact False.elim (trial ⟨j,Nat.lt_succ_of_le small⟩ pos ⟨i.val,hj.trans (Nat.mul_comm _ _)⟩)
    · omega
  have lower:=Nat.mul_le_mul (show cut+1 ≤ i.val by omega) (show cut+1 ≤ j by omega)
  rw [hj,Nat.pow_two] at big
  omega

private theorem factor_mem {p : Nat} (hp : PrimeFactor p) (qs : List Nat)
    (tab : primeTable qs) (h : p∣qs.prod) (pos : ∀ q∈qs, 0 < q) : p∈qs := by
  induction qs with
  | nil =>
    have hl:=hp.1;have bad:=Nat.le_of_dvd (by decide : 0 < 1) (show p∣1 from h)
    omega
  | cons q qs ih =>
    rcases hp.2 q qs.prod h with a|b
    · have bound := Nat.le_of_dvd (pos q (by simp)) a
      have heq := tab.1 ⟨p,by omega⟩ hp.1 a
      exact List.mem_cons.mpr (Or.inl heq)
    · exact List.mem_cons.mpr (Or.inr (ih tab.2 b (by intro r hr; exact pos r (List.mem_cons_of_mem _ hr))))

private theorem prime_candidates {p : Nat} (hp : PrimeFactor p) (c j : Nat)
    (left right : List Nat) (ltab : primeTable left) (rtab : primeTable right)
    (positive : ∀ q∈left++right, 0 < q)
    (lprod : fib (2*c+7)+8=left.prod)
    (rprod : fib (if 2*c ≤ 7 then 7-2*c else 2*c-7)+8=right.prod)
    (hit : (2*c)*p^(j+1) ∣ fib ((2*c)*p^(j+1)+7)+8) : p=5 ∨ p∈left ∨ p∈right := by
  have pd : p∣(2*c)*p^(j+1) := ⟨(2*c)*p^j,by rw [Nat.pow_succ]; grobner⟩
  rcases even_cofactor hp c (j+1) (Nat.dvd_trans pd hit) with h|h|h
  · have hm:=factor_mem hp [5] (by simp only [primeTable];decide +kernel) h (by simp)
    exact Or.inl (by simpa using hm)
  · rw [lprod] at h
    exact Or.inr (Or.inl (factor_mem hp left ltab h (by intro q hq;exact positive q (by simp [hq]))))
  · rw [rprod] at h
    exact Or.inr (Or.inr (factor_mem hp right rtab h (by intro q hq;exact positive q (by simp [hq]))))

/-- A certified cycle of exponent residues modulo a Fibonacci period. -/
private theorem orbit_exclusion (k p m T : Nat) [NeZero m] (rs : List Nat) (j : Nat)
    (positive : 0 < T) (md : m∣k*p) (ret : phase m T=(1,0)) (seed : p%T∈rs)
    (closed : ∀ i : Fin T, i.val∈rs → (i.val*p)%T∈rs)
    (excluded : ∀ i : Fin T, i.val∈rs → (phase m ((k*i.val+7)%T)).2+8≠0) :
    ¬ k*p^(j+1)∣fib (k*p^(j+1)+7)+8 := by
  have reach (b : Nat) : p^(b+1)%T∈rs := by
    induction b with
    | zero => simpa using seed
    | succ b ih =>
      rw [Nat.pow_succ]
      have c:=closed ⟨p^(b+1)%T,Nat.mod_lt _ positive⟩ ih
      simpa only [Nat.mod_mul_mod] using c
  intro hit
  have hdiv : k*p∣k*p^(j+1) := ⟨p^j,by rw [Nat.pow_succ];grobner⟩
  have z := cast_zero (Nat.dvd_trans (Nat.dvd_trans md hdiv) hit)
  rw [natCast_add,← fib_power] at z
  change (phase m (k*p^(j+1)+7)).2+8=0 at z
  rw [index_mod ret] at z
  have rem : (k*p^(j+1)+7)%T=(k*(p^(j+1)%T)+7)%T := by
    rw [Nat.add_mod (k*p^(j+1)),Nat.add_mod (k*(p^(j+1)%T)),
        Nat.mul_mod k (p^(j+1)),Nat.mul_mod k (p^(j+1)%T),Nat.mod_mod]
  rw [rem] at z
  exact excluded ⟨_,Nat.mod_lt _ positive⟩ (reach j) z

set_option maxRecDepth 50000 in
/-- No power of a prime works with cofactor 10. -/
theorem cofactor10 {p : Nat} (hp : PrimeFactor p) (j : Nat) :
    ¬ 10*p^(j+1) ∣ fib (10*p^(j+1)+7)+8 := by
  intro hit
  have cases := prime_candidates hp 5 j [3, 5, 107] [2, 5]
    ⟨prime_from_small 3 1 (by decide) (by decide +kernel),prime_from_small 5 2 (by decide) (by decide +kernel),prime_from_small 107 10 (by decide) (by decide +kernel),True.intro⟩
    ⟨prime_from_small 2 1 (by decide) (by decide +kernel),prime_from_small 5 2 (by decide) (by decide +kernel),True.intro⟩
    (by simp)
    (by rw [← fib_power]; decide +kernel)
    (by rw [← fib_power]; decide +kernel) hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with h|(h|h|h)|(h|h) <;> subst p
  · exact orbit_exclusion 10 5 25 100 [5, 25] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
  · exact orbit_exclusion 10 3 2 3 [0] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
  · exact orbit_exclusion 10 5 25 100 [5, 25] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
  · exact orbit_exclusion 10 107 214 72 [35, 1] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
  · exact orbit_exclusion 10 2 4 6 [2, 4] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
  · exact orbit_exclusion 10 5 25 100 [5, 25] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit

end A214791TwicePrime

namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

def ReturnsN (m t : Nat) : Prop :=
  ∃ a b : Nat, (power t).1=1+m*a ∧ (power t).2=m*b

theorem ret_of_phase {m t : Nat} [NeZero m] (hm : 1 < m) (ret : phase m t=(1,0)) : ReturnsN m t := by
  have x:=congrArg (fun z : Fin m × Fin m => z.1.val) ret
  have y:=congrArg (fun z : Fin m × Fin m => z.2.val) ret
  change (power t).1%m=1%m at x
  change (power t).2%m=0%m at y
  rw [Nat.mod_eq_of_lt hm] at x
  rw [Nat.zero_mod] at y
  refine ⟨(power t).1/m,(power t).2/m,?_,?_⟩
  · have h:=Nat.div_add_mod (power t).1 m;rw [x] at h;omega
  · have h:=Nat.div_add_mod (power t).2 m;rw [y] at h;omega

theorem phase_of_ret {m t : Nat} [NeZero m] (ret : ReturnsN m t) : phase m t=(1,0) := by
  obtain ⟨a,b,h,g⟩:=ret
  apply Prod.ext <;> apply Fin.ext
  · change (power t).1%m=1%m
    rw [h,Nat.add_mul_mod_self_left]
  · change (power t).2%m=0%m
    simp [g]

private theorem expand {m T a b : Nat} (ha : (power T).1=1+m*a) (hb : (power T).2=m*b) (k : Nat) :
    ∃ c d, (power (T*k)).1=1+k*m*a+m*m*c ∧ (power (T*k)).2=k*m*b+m*m*d := by
  induction k with
  | zero => exact ⟨0,0,by simp [power],by simp [power]⟩
  | succ k ih =>
    obtain ⟨c,d,hu,hv⟩:=ih
    refine ⟨c+a*(k*a+m*c)+b*(k*b+m*d),d+b*(k*a+m*c)+(a+b)*(k*b+m*d),?_,?_⟩
    all_goals rw [Nat.mul_succ,power_add];dsimp [product];rw [ha,hb,hu,hv];grobner

theorem ret_multiple {m T : Nat} (r : ReturnsN m T) (k : Nat) : ReturnsN m (T*k) := by
  obtain ⟨a,b,ha,hb⟩:=r
  obtain ⟨c,d,hu,hv⟩:=expand ha hb k
  exact ⟨k*a+m*c,k*b+m*d,by grobner,by grobner⟩

theorem lift {m p T : Nat} (r : ReturnsN m T) (div : p∣m) : ReturnsN (m*p) (T*p) := by
  obtain ⟨a,b,ha,hb⟩:=r
  obtain ⟨c,d,hu,hv⟩:=expand ha hb p
  obtain ⟨s,hs⟩:=div
  exact ⟨a+s*c,b+s*d,by grobner,by grobner⟩

theorem coprime_ret {a b T : Nat} (cop : a.Coprime b) (ra : ReturnsN a T) (rb : ReturnsN b T) :
    ReturnsN (a*b) T := by
  obtain ⟨u,v,h,g⟩:=ra
  obtain ⟨w,z,hb,gb⟩:=rb
  have adm : a ∣ (power T).1-1 := ⟨u,by omega⟩
  have bdm : b ∣ (power T).1-1 := ⟨w,by omega⟩
  obtain ⟨r,hr⟩:=cop.mul_dvd_of_dvd_of_dvd adm bdm
  obtain ⟨s,hs⟩:=cop.mul_dvd_of_dvd_of_dvd (show a∣(power T).2 from ⟨v,g⟩) (show b∣(power T).2 from ⟨z,gb⟩)
  exact ⟨r,s,by omega,hs⟩

def IsPrimeN (p : Nat) : Prop := 1 < p ∧ ∀ d : Nat, d∣p → d=1 ∨ d=p

theorem choose_prime (m : Nat) (hm : 1 < m) : ∃ p, IsPrimeN p ∧ p∣m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases reducible : ∃ d : Nat, d∣m ∧ 1 < d ∧ d < m
    · obtain ⟨d,hd,lo,lt⟩:=reducible
      obtain ⟨p,hp,pd⟩:=ih d lt lo
      exact ⟨p,hp,Nat.dvd_trans pd hd⟩
    · refine ⟨m,⟨hm,?_⟩,Nat.dvd_refl _⟩
      intro d hd
      have lt:=Nat.le_of_dvd (show 0 < m by omega) hd
      by_cases a : 1 < d
      · by_cases b : d < m
        · exact False.elim (reducible ⟨d,hd,a,b⟩)
        · exact Or.inr (by omega)
      · by_cases z : d=0
        · subst d;simp at hd;omega
        · exact Or.inl (by omega)

theorem cp_of_prime {p m : Nat} (prime : IsPrimeN p) (nd : ¬p∣m) : p.Coprime m := by
  rcases prime.2 _ (Nat.gcd_dvd_left p m) with h|h
  · exact h
  · exact False.elim (nd (h ▸ Nat.gcd_dvd_right p m))

theorem euclid {p : Nat} (prime : IsPrimeN p) : PrimeFactor p := by
  refine ⟨prime.1,?_⟩
  intro x y h
  by_cases hx : p∣x
  · exact Or.inl hx
  · exact Or.inr ((cp_of_prime prime hx).dvd_of_dvd_mul_left h)

theorem peel {p : Nat} (hp : 1 < p) (m : Nat) (hm : 0 < m) :
    ∃ e r, m=p^e*r ∧ ¬p∣r := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases div : p∣m
    · obtain ⟨q,hq⟩:=div
      have pos : 0 < q := by by_cases z:q=0 <;> simp_all <;> omega
      have lt : q < m := by
        have h:=Nat.mul_lt_mul_of_pos_right hp pos;simpa [hq] using h
      obtain ⟨e,r,g,nr⟩:=ih q lt pos
      exact ⟨e+1,r,by rw [hq,g,Nat.pow_succ];grobner,nr⟩
    · exact ⟨0,m,by simp,div⟩

def Clean (m : Nat) := ¬2∣m ∧ ¬3∣m ∧ ¬5∣m

theorem clean_div {m r : Nat} (ok : Clean m) (d : r∣m) : Clean r :=
  ⟨fun h=>ok.1 (Nat.dvd_trans h d), fun h=>ok.2.1 (Nat.dvd_trans h d),
    fun h=>ok.2.2 (Nat.dvd_trans h d)⟩

private theorem large_period {p : Nat} (prime : IsPrimeN p) (ok : Clean p) :
    ∃ h, 0 < h ∧ ReturnsN p (4*h) ∧ 7*h ≤ 4*p := by
  have pos:=prime.1
  obtain ⟨two,three,five⟩:=ok
  have large : 7 ≤ p := by
    by_cases sm : p < 7
    · have tab : ∀ i : Fin 7, 1 < i.val → 2∣i.val ∨ 3∣i.val ∨ 5∣i.val := by decide +kernel
      rcases tab ⟨p,sm⟩ pos with h|h|h <;> contradiction
    · omega
  letI : NeZero p := ⟨by omega⟩
  rcases roots (euclid prime) with div|split|inert
  · have := Nat.le_of_dvd (by decide : 0 < 5) div;omega
  · refine ⟨(p-1)/2,by omega,?_,by omega⟩
    have ret:=ret_multiple (ret_of_phase pos (split_period pos split)) 2
    rwa [show 4*((p-1)/2)=(p-1)*2 by omega]
  · refine ⟨(p+1)/2,by omega,?_,by omega⟩
    rw [show 4*((p+1)/2)=2*(p+1) by omega]
    exact ret_of_phase pos (inert_period inert)

theorem pp_period {p : Nat} (prime : IsPrimeN p) (ok : Clean p) (e : Nat) :
    ∃ h, 0 < h ∧ ReturnsN (p^(e+1)) (4*h) ∧ 7*h ≤ 4*p^(e+1) := by
  induction e with
  | zero => simpa using large_period prime ok
  | succ e ih =>
    obtain ⟨h,pos,r,bd⟩:=ih
    have div : p∣p^(e+1) := ⟨p^e,by rw [Nat.pow_succ,Nat.mul_comm]⟩
    have ret:=lift r div
    refine ⟨h*p,Nat.mul_pos pos (by have := prime.1;omega),?_,?_⟩
    · rwa [Nat.pow_succ p (e+1),← Nat.mul_assoc]
    · have ht:=Nat.mul_le_mul_right p bd
      rw [Nat.pow_succ p (e+1)]
      simpa only [Nat.mul_assoc] using ht

/-- A clean modulus is a prime power or has a substantially shorter period. -/
theorem clean_period (m : Nat) (hm : 1 < m) (ok : Clean m) :
    ∃ h, 0 < h ∧ ReturnsN m (4*h) ∧ 7*h ≤ 4*m ∧
      ((∃ p e, PrimeFactor p ∧ m=p^(e+1)) ∨ 49*h ≤ 16*m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    obtain ⟨p,prime,div⟩:=choose_prime m hm
    obtain ⟨e,r,eq,nd⟩:=peel prime.1 m (by omega)
    cases e with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at eq;exact False.elim (nd (eq ▸ div))
    | succ e =>
      let q:=p^(e+1)
      change m=q*r at eq
      have ph:=prime.1
      have qbig : 1 < q := by
        have a:=Nat.pow_pos (show 0 < p by omega) (n:=e)
        change 1 < p^(e+1);rw [Nat.pow_succ];have b:=Nat.mul_le_mul_right p (show 1 ≤ p^e by omega);omega
      have rpos : 0 < r := by by_cases z:r=0 <;> simp_all <;> omega
      obtain ⟨u,pu,ru,bu⟩:=pp_period prime (clean_div ok div) e
      change ReturnsN q (4*u) at ru
      change 7*u ≤ 4*q at bu
      by_cases one : r=1
      · have mq : m=q := by simpa [one] using eq
        rw [mq]
        exact ⟨u,pu,ru,bu,Or.inl ⟨p,e,euclid prime,rfl⟩⟩
      · have lt : r < m := by simpa [eq] using Nat.mul_lt_mul_of_pos_right qbig rpos
        have rd : r∣m := ⟨q,eq.trans (Nat.mul_comm _ _)⟩
        obtain ⟨v,pv,rv,bv,_⟩:=ih r lt (by omega) (clean_div ok rd)
        have cop:= (cp_of_prime prime nd).pow_left (e+1)
        have rqu:=ret_multiple ru v
        have rrv:=ret_multiple rv u
        rw [show 4*u*v=4*(u*v) by grobner] at rqu
        rw [show 4*v*u=4*(u*v) by grobner] at rrv
        have joined:= coprime_ret cop rqu rrv
        have product:=Nat.mul_le_mul bu bv
        have strong : 49*(u*v) ≤ 16*m := by
          rw [eq]; simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using product
        refine ⟨u*v,Nat.mul_pos pu pv,eq ▸ joined,by omega,Or.inr strong⟩

private theorem coprime_clean {m : Nat} (ok : Clean m) : Nat.Coprime 2 m ∧ Nat.Coprime 10 m := by
  have prime (p : Nat) (choice : p=2 ∨ p=5) : IsPrimeN p := by
    have pos : 1 < p := by rcases choice with h|h <;> omega
    refine ⟨pos,?_⟩
    intro d hd
    have bound:=Nat.le_of_dvd (show 0 < p by omega) hd
    have tab : ∀ i : Fin 6, ∀ j : Fin 6, (j.val=2 ∨ j.val=5) → i.val∣j.val → i.val=1 ∨ i.val=j.val := by decide +kernel
    have pp : p < 6 := by rcases choice with h|h <;> omega
    exact tab ⟨d,by omega⟩ ⟨p,pp⟩ choice hd
  have two:=cp_of_prime (prime 2 (Or.inl rfl)) ok.1
  have five:=cp_of_prime (prime 5 (Or.inr rfl)) ok.2.2
  exact ⟨two,two.mul_left five⟩

/-- For n equal to twice or ten times a clean m, the only exceptions to the
period bound are the single-prime-power cases. -/
theorem even_shape (base m : Nat) (b : base=2 ∨ base=10) (hm : 0 < m) (ok : Clean m) :
    m=1 ∨ (∃ p j, PrimeFactor p ∧ m=p^(j+1)) ∨
      ∃ T, 0 < T ∧ T%2=0 ∧ ReturnsN (base*m) T ∧ 49*T ≤ 96*(base*m) := by
  by_cases one : m=1
  · exact Or.inl one
  obtain ⟨h,pos,r,_,split⟩:=clean_period m (by omega) ok
  rcases split with oneprime|short
  · exact Or.inr (Or.inl oneprime)
  apply Or.inr;apply Or.inr
  have cp:=coprime_clean ok
  rcases b with b|b <;> subst base
  · refine ⟨12*h,by omega,by omega,?_,by omega⟩
    have two : ReturnsN 2 3 := ret_of_phase (by decide) (by decide +kernel)
    have a:=ret_multiple two (4*h)
    have z:=ret_multiple r 3
    rw [show 3*(4*h)=12*h by omega] at a
    rw [show 4*h*3=12*h by omega] at z
    exact coprime_ret cp.1 a z
  · refine ⟨60*h,by omega,by omega,?_,by omega⟩
    have ten : ReturnsN 10 60 := ret_of_phase (by decide) (by decide +kernel)
    have z:=ret_multiple r 15
    rw [show 4*h*15=60*h by omega] at z
    exact coprime_ret cp.2 (ret_multiple ten h) z

theorem residue_transfer {n t i : Nat} [NeZero n] (hit : n∣fib t+8)
    (same : (phase n t).2=(phase n i).2) : n∣fib i+8 := by
  have h:=cast_zero hit
  apply divides_cast (fib i+8)
  change ((power t).2:Fin n)=((power i).2:Fin n) at same
  rw [fib_power,fib_power] at same
  simpa only [natCast_add,same] using h

/-- Reflection in an even period P < 2t gives an earlier positive hit at an odd t. -/
theorem earlier_of_period {n t P : Nat} (nz : 0 < n) (odd : t%2=1) (pp : 0 < P)
    (even : P%2=0) (short : P < 2*t) (ret : ReturnsN n P) (hit : n∣fib t+8) :
    ∃ i, 0 < i ∧ i < t ∧ n∣fib i+8 := by
  letI : NeZero n := ⟨by omega⟩
  have rt:=phase_of_ret ret
  by_cases small : P ≤ t
  · have pos : 0 < t%P := by
      by_cases z : t%P=0
      · have d:=Nat.dvd_of_mod_eq_zero z
        have dt:=Nat.dvd_trans (Nat.dvd_of_mod_eq_zero even) d
        omega
      · omega
    exact ⟨t%P,pos,by have :=Nat.mod_lt t pp;omega,residue_transfer hit (congrArg Prod.snd (index_mod rt t))⟩
  · refine ⟨P-t,by omega,by omega,?_⟩
    apply residue_transfer hit
    exact inverse_odd t (P-t) (by omega) (by rw [show t+(P-t)=P by omega];exact rt)

private theorem modulus_check {n m T t : Nat} [NeZero m] (md : m∣n)
    (ret : phase m T=(1,0)) (hit : n∣fib t+8) :
    (phase m (t%T)).2+8=0 := by
  have h:=cast_zero (Nat.dvd_trans md hit)
  rw [natCast_add,← fib_power] at h
  change (phase m t).2+8=0 at h
  rwa [index_mod ret] at h

theorem plus_shape {n : Nat} (even : n%2=0) (hit : n∣fib (n+7)+8) :
    ∃ b m, (b=2 ∨ b=10) ∧ 0 < m ∧ Clean m ∧ n=b*m := by
  have h2:=modulus_check (Nat.dvd_of_mod_eq_zero even) (show phase 2 3=(1,0) by decide +kernel) hit
  have tab : ∀ i : Fin 3, (phase 2 i.val).2+8=0 → i.val=0 := by decide +kernel
  have t:=tab ⟨(n+7)%3,Nat.mod_lt _ (by decide)⟩ h2
  change (n+7)%3=0 at t
  have nn : ¬4∣n := by
    intro d
    have h:=modulus_check d (show phase 4 6=(1,0) by decide +kernel) hit
    have idx : (n+7)%6=3 := by omega
    rw [idx] at h
    exact (by decide +kernel : (phase 4 3).2+8≠0) h
  have n25 : ¬25∣n := by
    intro d
    have h:=modulus_check d (show phase 25 100=(1,0) by decide +kernel) hit
    have idx : (n+7)%100=57 := by omega
    rw [idx] at h
    exact (by decide +kernel : (phase 25 57).2+8≠0) h
  by_cases five : 5∣n
  · refine ⟨10,n/10,Or.inr rfl,by omega,⟨by omega,by omega,by omega⟩,by omega⟩
  · refine ⟨2,n/2,Or.inl rfl,by omega,⟨by omega,by omega,by omega⟩,by omega⟩

/-- Every even A214791 candidate other than 26 has an earlier positive hit. -/
theorem even_earlier (n : Nat) (even : n%2=0) (neq : n≠26) (hit : n∣fib (n+7)+8) :
    ∃ i, 0 < i ∧ i < n+7 ∧ n∣fib i+8 := by
  obtain ⟨b,m,bases,pos,ok,eq⟩:=plus_shape even hit
  rcases even_shape b m bases pos ok with one|⟨p,j,hp,hj⟩|⟨T,hT,ev,ret,short⟩
  · subst m;simp only [Nat.mul_one] at eq;subst n
    rcases bases with h|h <;> subst b
    · exact ⟨3,by decide,by decide,by decide +kernel⟩
    · exact False.elim ((by decide +kernel : ¬10∣fib (10+7)+8) hit)
  · subst m;subst n
    rcases bases with h|h <;> subst b
    · obtain ⟨h,e⟩:=twice_prime_power hp (by omega : 0 < j+1) hit
      rw [h,e] at neq
      contradiction
    · exact False.elim (cofactor10 hp j hit)
  · rw [←eq] at ret short
    exact earlier_of_period (by omega) (by omega) hT ev (by omega) ret hit

end A214791TwicePrime

namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

private theorem hit_mod {n m T t : Nat} [NeZero m] (d : m∣n) (ret : phase m T=(1,0))
    (hit : n∣fib t+8) : (phase m (t%T)).2+8=0 := by
  have z:=cast_zero (Nat.dvd_trans d hit)
  rw [natCast_add,← fib_power] at z
  change (phase m t).2+8=0 at z
  rwa [index_mod ret] at z

private theorem minus_shape {n : Nat} (hn : 8 ≤ n) (even : n%2=0) (hit : n∣fib (n-7)+8) :
    n%3=1 ∧ ∃ b m, (b=2 ∨ b=10) ∧ 0 < m ∧ Clean m ∧ n=b*m := by
  have h2:=hit_mod (Nat.dvd_of_mod_eq_zero even) (show phase 2 3=(1,0) by decide +kernel) hit
  have tab : ∀ i : Fin 3, (phase 2 i.val).2+8=0 → i.val=0 := by decide +kernel
  have t:=tab ⟨(n-7)%3,Nat.mod_lt _ (by decide)⟩ h2
  change (n-7)%3=0 at t
  have nn : ¬4∣n := by
    intro d
    have h:=hit_mod d (show phase 4 6=(1,0) by decide +kernel) hit
    rw [show (n-7)%6=3 by omega] at h
    exact (by decide +kernel : (phase 4 3).2+8≠0) h
  have n25 : ¬25∣n := by
    intro d
    have h:=hit_mod d (show phase 25 100=(1,0) by decide +kernel) hit
    rw [show (n-7)%100=43 by omega] at h
    exact (by decide +kernel : (phase 25 43).2+8≠0) h
  refine ⟨by omega,?_⟩
  by_cases five : 5∣n
  · exact ⟨10,n/10,Or.inr rfl,by omega,⟨by omega,by omega,by omega⟩,by omega⟩
  · exact ⟨2,n/2,Or.inl rfl,by omega,⟨by omega,by omega,by omega⟩,by omega⟩

theorem minus_cofactor {p : Nat} (hp : PrimeFactor p) (c e : Nat) (big : 7 ≤ 2*c*p^e)
    (hit : p∣fib (2*c*p^e-7)+8) :
    p∣5 ∨ p∣fib (2*c+7)+8 ∨ p∣fib (if 2*c ≤ 7 then 7-2*c else 2*c-7)+8 := by
  have pos:=hp.1
  letI : NeZero p := ⟨by omega⟩
  let i:=2*c*p^e-7
  have hi : i+7=2*c*p^e := by dsimp [i];omega
  have atpos (T u : Nat) (ret : phase p T=(1,0)) (eq : 2*c*p^e=T*u+2*c) :
      p∣fib (if 2*c ≤ 7 then 7-2*c else 2*c-7)+8 := by
    by_cases short : 2*c ≤ 7
    · rw [if_pos short]
      have idx : i+(7-2*c)=T*u+0 := by omega
      exact residue_transfer (t:=i) hit (inverse_odd i _ (by omega)
        (by rw [idx,period ret];rfl))
    · rw [if_neg short]
      have idx : i=T*u+(2*c-7) := by omega
      exact residue_transfer (t:=i) hit (by rw [idx,period ret])
  rcases roots hp with five|split|inert
  · exact Or.inl five
  · obtain ⟨u,hu⟩:=split_index pos e
    exact Or.inr (Or.inr (atpos (p-1) (2*c*u) (split_period pos split) (by rw [hu];grobner)))
  · have ret:=inert_period inert
    rcases inert_index pos e with ⟨u,hu⟩|⟨u,hu⟩
    · exact Or.inr (Or.inr (atpos _ (c*u) ret (by rw [hu];grobner)))
    · have eq : 2*c*p^e+2*c=2*(p+1)*(c*u+c) := by rw [hu];grobner
      have idx : i+(2*c+7)=2*(p+1)*(c*u+c)+0 := by omega
      exact Or.inr (Or.inl (residue_transfer (t:=i) hit (inverse_odd i _ (by omega)
        (by rw [idx,period ret];rfl))))

private theorem pow_one_mod3 (p j : Nat) (h : p%3=1) : p^j%3=1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.pow_succ,Nat.mul_mod,ih,h]

private theorem exceptional107 (j : Nat) (big : 7 ≤ 10*107^(j+1)) :
    ¬10*107^(j+1)∣fib (10*107^(j+1)-7)+8 := by
  intro hit
  have dv : 214∣10*107^(j+1) := ⟨5*107^j,by rw [Nat.pow_succ];grobner⟩
  have h:=hit_mod dv (show phase 214 72=(1,0) by decide +kernel) hit
  have r (k : Nat) : 107^(k+1)%72=35 ∨ 107^(k+1)%72=1 := by
    induction k with
    | zero => exact Or.inl (by decide)
    | succ k ih =>
      rw [Nat.pow_succ,Nat.mul_mod]
      rcases ih with a|a <;> rw [a] <;> decide
  have mods := r j
  have rem : (10*107^(j+1)-7)%72=55 ∨ (10*107^(j+1)-7)%72=3 := by omega
  rcases rem with k|k <;> rw [k] at h
  · exact (by decide +kernel : (phase 214 55).2+8≠0) h
  · exact (by decide +kernel : (phase 214 3).2+8≠0) h

private theorem smallprime_shape (b p j : Nat) (base : b=2 ∨ b=10) (hp : PrimeFactor p)
    (ok : Clean (p^(j+1))) (hn : 8 ≤ b*p^(j+1)) (mod3 : (b*p^(j+1))%3=1)
    (hit : b*p^(j+1)∣fib (b*p^(j+1)-7)+8) : False := by
  have pd : p∣p^(j+1) := ⟨p^j,by rw [Nat.pow_succ,Nat.mul_comm]⟩
  have cp : Clean p := ⟨fun h=>ok.1 (Nat.dvd_trans h pd),
    fun h=>ok.2.1 (Nat.dvd_trans h pd),fun h=>ok.2.2 (Nat.dvd_trans h pd)⟩
  have div := Nat.dvd_trans (Nat.dvd_mul_left_of_dvd pd b) hit
  rcases base with h|h <;> subst b
  · have opts:=minus_cofactor hp 1 (j+1) (by omega) div
    change p∣5 ∨ p∣42 ∨ p∣13 at opts
    have le : p ≤ 42 := by rcases opts with h|h|h <;> have :=Nat.le_of_dvd (by decide) h <;> omega
    have tbl : ∀ i : Fin 43, 1 < i.val → ¬2∣i.val → ¬3∣i.val → ¬5∣i.val →
        (i.val∣5 ∨ i.val∣42 ∨ i.val∣13) → i.val%3=1 := by decide +kernel
    have pr:=tbl ⟨p,by omega⟩ hp.1 cp.1 cp.2.1 cp.2.2 opts
    rw [Nat.mul_mod,pow_one_mod3 p (j+1) pr] at mod3
    contradiction
  · have opts:=minus_cofactor hp 5 (j+1) (by omega) div
    change p∣5 ∨ p∣1605 ∨ p∣10 at opts
    have sel : p∣2 ∨ p∣3 ∨ p∣5 ∨ p∣107 := by
      rcases opts with five|x|y
      · exact Or.inr (Or.inr (Or.inl five))
      · rcases hp.2 3 535 x with three|rest
        · exact Or.inr (Or.inl three)
        rcases hp.2 5 107 rest with five|larger
        · exact Or.inr (Or.inr (Or.inl five))
        · exact Or.inr (Or.inr (Or.inr larger))
      · rcases hp.2 2 5 y with two|five
        · exact Or.inl two
        · exact Or.inr (Or.inr (Or.inl five))
    have le : p ≤ 107 := by rcases sel with h|h|h|h <;> have :=Nat.le_of_dvd (by decide) h <;> omega
    have tbl : ∀ i : Fin 108, 1 < i.val → ¬2∣i.val → ¬3∣i.val → ¬5∣i.val →
        (i.val∣2 ∨ i.val∣3 ∨ i.val∣5 ∨ i.val∣107) → i.val=107 := by decide +kernel
    have fin:=tbl ⟨p,by omega⟩ hp.1 cp.1 cp.2.1 cp.2.2 sel
    change p=107 at fin
    subst p
    exact exceptional107 j (by omega) hit

/-- 10 is the only possible even A214790 term. -/
theorem minus_even_earlier (n : Nat) (start : 8 ≤ n) (even : n%2=0) (neq : n≠10)
    (hit : n∣fib (n-7)+8) : ∃ i, 0 < i ∧ i < n-7 ∧ n∣fib i+8 := by
  by_cases small : n ≤ 343
  · have tab : ∀ i : Fin 344, 8 ≤ i.val → i.val%2=0 →
        i.val∣(power (i.val-7)).2+8 → i.val=10 := by decide +kernel
    have eq:=tab ⟨n,by omega⟩ start even (by simpa only [fib_power] using hit)
    exact False.elim (neq eq)
  obtain ⟨mod3,b,m,base,pos,ok,eq⟩:=minus_shape start even hit
  rcases even_shape b m base pos ok with one|⟨p,j,hp,hj⟩|⟨T,positive,ev,ret,short⟩
  · subst m;rcases base with h|h <;> omega
  · subst m;subst n;exact False.elim (smallprime_shape b p j base hp ok start mod3 hit)
  · rw [←eq] at ret short
    exact earlier_of_period (by omega) (by omega) positive ev (by omega) ret hit

def firstHit (n t : Nat) : Prop := 0 < t ∧ n∣fib t+8 ∧ ∀ i, 0 < i → i < t → ¬ n∣fib i+8

theorem minus_even_iff (n : Nat) (start : 8 ≤ n) (even : n%2=0) : firstHit n (n-7) ↔ n=10 := by
  constructor
  · intro h
    by_cases good : n=10
    · exact good
    obtain ⟨i,hi,lt,d⟩:=minus_even_earlier n start even good h.2.1
    exact False.elim (h.2.2 i hi lt d)
  · rintro rfl
    refine ⟨by decide,by decide +kernel,?_⟩
    intro i hi lt
    have tab : ∀ k : Fin 3, 0 < k.val → ¬10∣(power k.val).2+8 := by decide +kernel
    simpa only [fib_power] using tab ⟨i,lt⟩ hi

theorem plus_even_iff (n : Nat) (even : n%2=0) : firstHit n (n+7) ↔ n=26 := by
  constructor
  · intro h
    by_cases good : n=26
    · exact good
    obtain ⟨i,hi,lt,d⟩:=even_earlier n even good h.2.1
    exact False.elim (h.2.2 i hi lt d)
  · rintro rfl
    refine ⟨by decide,by rw [←fib_power];decide +kernel,?_⟩
    intro i hi lt
    have tab : ∀ k : Fin 33, 0 < k.val → ¬26∣(power k.val).2+8 := by decide +kernel
    simpa only [fib_power] using tab ⟨i,lt⟩ hi

end A214791TwicePrime

namespace A214791TwicePrime

/-- One can omit a prime by setting its exponent to zero. -/
def twoBases (m : Nat) : Prop := ∃ p q a b : Nat, PrimeFactor p ∧ PrimeFactor q ∧ m=p^a*q^b

private theorem basePrime (p : Nat) (h : p=3 ∨ p=5) : IsPrimeN p := by
  have large : 1 < p := by rcases h with h|h <;> omega
  refine ⟨large,?_⟩
  intro d hd
  have bound:=Nat.le_of_dvd (show 0 < p by omega) hd
  have top : p < 6 := by rcases h with h|h <;> omega
  have tab : ∀ i j : Fin 6, (i.val=3 ∨ i.val=5) → j.val∣i.val → j.val=1 ∨ j.val=i.val := by decide +kernel
  exact tab ⟨p,top⟩ ⟨d,by omega⟩ h hd

private theorem one_base {p : Nat} (hp : PrimeFactor p) (e : Nat) : twoBases (p^e) :=
  ⟨p,p,e,0,hp,hp,by simp⟩

private theorem times_four {u v a b : Nat} (cop : Nat.Coprime a b)
    (ra : ReturnsN a (4*u)) (rb : ReturnsN b (4*v)) : ReturnsN (a*b) (4*(u*v)) := by
  apply coprime_ret cop
  · simpa only [Nat.mul_assoc] using ret_multiple ra v
  · have e : 4*v*u=4*(u*v) := by grobner
    simpa only [e] using ret_multiple rb u

private theorem three_clean (m : Nat) (hm : 1 < m) (ok : Clean m) :
    twoBases m ∨ ∃ h, 0 < h ∧ ReturnsN m (4*h) ∧ 343*h ≤ 64*m := by
  obtain ⟨p,prime,pd⟩:=choose_prime m hm
  obtain ⟨e,r,eq,nd⟩:=peel prime.1 m (by omega)
  cases e with
  | zero => simp only [Nat.pow_zero,Nat.one_mul] at eq;exact False.elim (nd (eq ▸ pd))
  | succ e =>
    have pp:=prime.1
    have pr : 0 < r := by by_cases z:r=0 <;> simp_all <;> omega
    by_cases one : r=1
    · left;rw [eq,one,Nat.mul_one];exact one_base (euclid prime) _
    have rd : r∣m := ⟨p^(e+1),eq.trans (Nat.mul_comm _ _)⟩
    obtain ⟨v,pv,rv,_,shape⟩:=clean_period r (by omega) (clean_div ok rd)
    rcases shape with ⟨q,j,hq,hj⟩|small
    · exact Or.inl ⟨p,q,e+1,j+1,euclid prime,hq,by rw [eq,hj]⟩
    · obtain ⟨u,pu,ru,bu⟩:=pp_period prime (clean_div ok pd) e
      have comb:=times_four ((cp_of_prime prime nd).pow_left (e+1)) ru rv
      have bound:=Nat.mul_le_mul bu small
      refine Or.inr ⟨u*v,Nat.mul_pos pu pv,eq ▸ comb,?_⟩
      rw [eq]
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using bound

private theorem seed_lift (p h : Nat) (r : ReturnsN p (4*h)) (e : Nat) :
    ReturnsN (p^(e+1)) (4*(h*p^e)) := by
  induction e with
  | zero => simpa using r
  | succ e ih =>
    have pdiv : p∣p^(e+1) := ⟨p^e,by rw [Nat.pow_succ,Nat.mul_comm]⟩
    have l:=lift ih pdiv
    rw [Nat.pow_succ p (e+1),Nat.pow_succ p e]
    rw [Nat.pow_succ p e] at l
    simpa only [Nat.mul_assoc] using l

private theorem strip_three (m : Nat) (pos : 0 < m) (odd : ¬2∣m) (five : ¬5∣m) :
    twoBases m ∨ ∃ h, 0 < h ∧ ReturnsN m (4*h) ∧ 147*h ≤ 32*m := by
  have p3:=basePrime 3 (Or.inl rfl)
  obtain ⟨a,s,eq,nd⟩:=peel p3.1 m pos
  have sd : s∣m := ⟨3^a,eq.trans (Nat.mul_comm _ _)⟩
  have ps : 0 < s := by by_cases z:s=0 <;> simp_all <;> omega
  have clean : Clean s := ⟨fun d=>odd (Nat.dvd_trans d sd),nd,fun d=>five (Nat.dvd_trans d sd)⟩
  by_cases one : s=1
  · left;rw [eq,one,Nat.mul_one];exact one_base (euclid p3) _
  cases a with
  | zero =>
    have same : m=s := by simpa using eq
    rw [same]
    rcases three_clean s (by omega) clean with two|⟨h,ph,ret,small⟩
    · exact Or.inl two
    · exact Or.inr ⟨h,ph,ret,by omega⟩
  | succ a =>
    obtain ⟨v,pv,rv,_,sh⟩:=clean_period s (by omega) clean
    rcases sh with ⟨q,j,hq,hj⟩|short
    · exact Or.inl ⟨3,q,a+1,j+1,euclid p3,hq,by rw [eq,hj]⟩
    · have rt : ReturnsN 3 (4*2) := ret_of_phase (by decide) (by decide +kernel)
      have combined:=times_four ((cp_of_prime p3 nd).pow_left (a+1)) (seed_lift 3 2 rt a) rv
      have pa:=Nat.pow_pos (by decide : 0 < 3) (n:=a)
      refine Or.inr ⟨(2*3^a)*v,Nat.mul_pos (by omega) pv,eq ▸ combined,?_⟩
      rw [eq,Nat.pow_succ]
      calc
        _ = (6*3^a)*(49*v) := by grobner
        _ ≤ (6*3^a)*(16*s) := Nat.mul_le_mul_left _ short
        _ = _ := by grobner

/-- An odd modulus outside the two-base family (after removing powers of 5)
has a uniformly short Fibonacci period. -/
theorem odd_shape (n : Nat) (pos : 0 < n) (odd : n%2=1) :
    (∃ a m, n=5^a*m ∧ twoBases m) ∨ ∃ T, 0 < T ∧ ReturnsN n T ∧ 147*T ≤ 128*n := by
  have p5:=basePrime 5 (Or.inr rfl)
  obtain ⟨a,m,eq,nd⟩:=peel p5.1 n pos
  have md : m∣n := ⟨5^a,eq.trans (Nat.mul_comm _ _)⟩
  have mpos : 0 < m := by by_cases z:m=0 <;> simp_all <;> omega
  have modd : ¬2∣m := by intro h;have d:=Nat.dvd_trans h md;omega
  rcases strip_three m mpos modd nd with two|⟨h,ph,r,bd⟩
  · exact Or.inl ⟨a,m,eq,two⟩
  · cases a with
    | zero =>
      have same : n=m := by simpa using eq
      rw [same]
      exact Or.inr ⟨4*h,by omega,r,by omega⟩
    | succ a =>
      have rt : ReturnsN 5 (4*5) := ret_of_phase (by decide) (by decide +kernel)
      have joined:=times_four ((cp_of_prime p5 nd).pow_left (a+1)) (seed_lift 5 5 rt a) r
      have pf:=Nat.pow_pos (by decide : 0 < 5) (n:=a)
      refine Or.inr ⟨4*((5*5^a)*h),Nat.mul_pos (by decide) (Nat.mul_pos (by omega) ph),eq ▸ joined,?_⟩
      rw [eq,Nat.pow_succ]
      calc
        _ = (4*5*5^a)*(147*h) := by grobner
        _ ≤ (4*5*5^a)*(32*m) := Nat.mul_le_mul_left _ bd
        _ = _ := by grobner

private def smallPrimes : List Nat := [3,7,11,13,17,19,23,29,31,37,41,43,47,53]

private theorem small_prime {p : Nat} (h : p∈smallPrimes) : PrimeFactor p := by
  have size : 1 < p ∧ p < 54 := by
    simp [smallPrimes] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
  apply euclid
  refine ⟨size.1,?_⟩
  intro d hd
  have dsmall:=Nat.le_of_dvd (show 0 < p by omega) hd
  have tab : ∀ i j : Fin 54, j.val∈smallPrimes → i.val∣j.val → i.val=1 ∨ i.val=j.val := by decide +kernel
  exact tab ⟨d,by omega⟩ ⟨p,size.2⟩ h hd

private theorem small_shapes (n : Nat) (odd : n%2=1) (small : n < 55) :
    ∃ a m, n=5^a*m ∧ twoBases m := by
  let data : List (Nat × Nat × Nat × Nat × Nat) := [
    (0,3,0,3,0), (0,3,1,3,0), (1,3,0,3,0), (0,7,1,3,0),
    (0,3,2,3,0), (0,11,1,3,0), (0,13,1,3,0), (1,3,1,3,0),
    (0,17,1,3,0), (0,19,1,3,0), (0,3,1,7,1), (0,23,1,3,0),
    (2,3,0,3,0), (0,3,3,3,0), (0,29,1,3,0), (0,31,1,3,0),
    (0,3,1,11,1), (1,7,1,3,0), (0,37,1,3,0), (0,3,1,13,1),
    (0,41,1,3,0), (0,43,1,3,0), (1,3,2,3,0), (0,47,1,3,0),
    (0,7,2,3,0), (0,3,1,17,1), (0,53,1,3,0)]
  let row (i : Nat) := data[i/2]?.getD (0,3,0,3,0)
  have tab : ∀ i : Fin 55, i.val%2=1 →
      let (a,p,b,q,c):=row i.val
      p∈smallPrimes ∧ q∈smallPrimes ∧ i.val=5^a*(p^b*q^c) := by decide +kernel
  have result := tab ⟨n,small⟩ odd
  obtain ⟨a,p,b,q,c,h⟩ : ∃ a p b q c, row n=(a,p,b,q,c) := by
    obtain ⟨a,p,b,q,c⟩:=row n
    exact ⟨_,_,_,_,_,rfl⟩
  change (let (a,p,b,q,c):=row n; p∈smallPrimes ∧ q∈smallPrimes ∧ n=5^a*(p^b*q^c)) at result
  rw [h] at result
  exact ⟨a,p^b*q^c,result.2.2,p,q,b,c,small_prime result.1,small_prime result.2.1,rfl⟩

/-- Every odd term of either sequence has at most two prime bases apart from 5. -/
theorem odd_first_hit_shape (n : Nat) (odd : n%2=1)
    (first : firstHit n (n+7) ∨ firstHit n (n-7)) :
    ∃ a p q b c : Nat, PrimeFactor p ∧ PrimeFactor q ∧ n=5^a*(p^b*q^c) := by
  suffices shaped : ∃ a m, n=5^a*m ∧ twoBases m by
    obtain ⟨a,m,eq,p,q,b,c,hp,hq,fac⟩:=shaped
    exact ⟨a,p,q,b,c,hp,hq,by rw [eq,fac]⟩
  by_cases small : n < 55
  · exact small_shapes n odd small
  have pos : 0 < n := by omega
  letI : NeZero n := ⟨by omega⟩
  rcases odd_shape n pos odd with done|⟨T,pt,ret,short⟩
  · exact done
  have impossible (i : Nat) (firstHitAt : firstHit n i) (bound : T < i) : False := by
    have hit:=residue_transfer firstHitAt.2.1 (congrArg Prod.snd (index_mod (phase_of_ret ret) i))
    have nz : 0 < i%T := by
      by_cases z : i%T=0
      · rw [z,show fib 0=0 from rfl,Nat.zero_add] at hit
        have l:=Nat.le_of_dvd (by decide : 0 < 8) hit;omega
      · omega
    exact firstHitAt.2.2 _ nz (by have :=Nat.mod_lt i pt;omega) hit
  rcases first with h|h <;> exact False.elim (impossible _ h (by omega))

end A214791TwicePrime

namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

theorem ord_min {m : Nat} [NeZero m] (B : Nat) (pos : 0 < B) (ret : phase m B=(1,0)) :
    ∃ d, 0 < d ∧ phase m d=(1,0) ∧ ∀ j, 0 < j → phase m j=(1,0) → d ≤ j := by
  induction B using Nat.strongRecOn with
  | ind B ih =>
    by_cases smaller : ∃ j, 0 < j ∧ j < B ∧ phase m j=(1,0)
    · obtain ⟨j,pj,lt,r⟩:=smaller;exact ih j lt pj r
    · refine ⟨B,pos,ret,?_⟩
      intro j pj r
      by_cases lt : j < B
      · exact False.elim (smaller ⟨j,pj,lt,r⟩)
      · omega

theorem ord_divides {m d : Nat} [NeZero m] (pos : 0 < d) (r : phase m d=(1,0))
    (least : ∀ j,0 < j → phase m j=(1,0) → d ≤ j) {a : Nat} (ha : phase m a=(1,0)) :
    d∣a := by
  apply Nat.dvd_of_mod_eq_zero
  by_cases z : a%d=0
  · exact z
  · have lt:=Nat.mod_lt a pos
    have h : phase m (a%d)=(1,0) := (index_mod r a).symm.trans ha
    have bad:=least (a%d) (by omega) h
    omega

theorem cancel_prefix (m : Nat) [NeZero m] (k i j : Nat)
    (eq : phase m (k+i)=phase m (k+j)) : phase m i=phase m j := by
  induction k with
  | zero => simpa using eq
  | succ k ih =>
    apply ih
    rw [show k+1+i=(k+i)+1 by omega,show k+1+j=(k+j)+1 by omega,ph_add m (k+i) 1,ph_add m (k+j) 1,
        show phase m 1=(0,1) from rfl] at eq
    have x:=congrArg Prod.fst eq
    have y:=congrArg Prod.snd eq
    apply Prod.ext <;> dsimp only [mul] at x y ⊢ <;> grobner

theorem early {n t T : Nat} (big : 8 < n) (pos : 0 < T) (lt : T < t) (r : ReturnsN n T)
    (hit : n∣fib t+8) : ∃ i,0 < i ∧ i < t ∧ n∣fib i+8 := by
  letI : NeZero n := ⟨by omega⟩
  have d:=residue_transfer hit (congrArg Prod.snd (index_mod (phase_of_ret r) t))
  have nz : 0 < t%T := by
    by_cases z : t%T=0
    · rw [z,show fib 0=0 from rfl,Nat.zero_add] at d
      have :=Nat.le_of_dvd (by decide : 0 < 8) d;omega
    · omega
  exact ⟨t%T,nz,by have:=Nat.mod_lt t pos;omega,d⟩

theorem positive_det (m : Nat) [NeZero m] (j : Nat) :
    let (a,b):=phase m (2*j)
    a^(2 : Nat)+a*b-b^(2 : Nat)=1 := by
  induction j with
  | zero => change (1:Fin m)^(2 : Nat)+1*0-0^(2 : Nat)=1;grobner
  | succ j ih =>
    rw [show 2*(j+1)=2*j+2 by omega,ph_add,show phase m 2=(1,1) from rfl]
    dsimp only [mul] at ih ⊢
    grobner

private theorem across_split {p q : Nat} [NeZero p] [NeZero q] (hq : 1 < q)
    (inert : phase p p=(1,-1)) (split : phase q q=(0,1)) (cp : p.Coprime q)
    (pp : 1 < p) (hit : p*q∣fib (p*q+7)+8) :
    ∃ i,0 < i ∧ i < p*q+7 ∧ p*q∣fib i+8 := by
  have hp : p∣fib (p+7)+8 := by
    apply divides_cast (fib (p+7)+8)
    rw [natCast_add,←fib_power]
    change (phase p (p+7)).2+(8:Fin p)=0
    rw [ph_add,inert,show phase p 7=(8,13) from rfl]
    dsimp [mul];grobner
  have hqhit := Nat.dvd_trans (Nat.dvd_mul_left q p) hit
  have eq : p*q+7=(q-1)*p+(p+7) := by
    have eq : q-1+1=q := by omega
    grobner
  have qh : q∣fib (p+7)+8 := residue_transfer hqhit (by rw [eq,period (split_period hq split)])
  have gt := Nat.mul_lt_mul_of_pos_left hq (show 0 < p by omega)
  exact ⟨p+7,by omega,by simpa using gt,cp.mul_dvd_of_dvd_of_dvd hp qh⟩

private theorem inert_other {p q : Nat} [NeZero q] (prime : IsPrimeN q)
    (odd : p%2=1) (inert : phase q q=(1,-1)) (hit : q∣fib (p*q+7)+8) (qodd : q%2=1) :
    phase q p=(0,1) ∨ phase q p=(-(144:Fin q),-(233:Fin q)) := by
  let t:=p*q+7
  let a:=(phase q t).1
  let b:=(phase q t).2
  let c:=(phase q p).1
  let d:=(phase q p).2
  have tEven : t%2=0 := by
    have r:=Nat.mul_mod p q 2
    rw [odd,qodd] at r
    dsimp [t];omega
  have det:=positive_det q (t/2)
  rw [show 2*(t/2)=t by omega] at det
  change a^(2 : Nat)+a*b-b^(2 : Nat)=1 at det
  have y:=cast_zero hit
  rw [natCast_add,← fib_power] at y
  change b+8=0 at y
  have z : (a-13)*(a+5)=0 := by grobner
  have half : phase q (q+1)=(-1,0) := by
    rw [ph_add,inert,show phase q 1=(0,1) from rfl]
    apply Prod.ext <;> dsimp [mul] <;> grobner
  have idx : t+p=2*(q+1)*(p/2)+(q+1+7) := by
    have ps : p=2*(p/2)+1 := by omega
    dsimp [t];grobner
  have composite := ph_add q t p
  rw [idx,period (inert_period inert),ph_add q (q+1) 7,half,
        show phase q 7=(8,13) from rfl] at composite
  have x:=congrArg Prod.fst composite
  have v:=congrArg Prod.snd composite
  change (-1:Fin q)*8+0*13=a*c+b*d at x
  change (-1:Fin q)*13+0*8+0*13=a*d+b*c+b*d at v
  have hb : b= -8 := by grobner
  rcases zero_product (euclid prime) _ _ z with h|h
  · have ha : a=13 := by grobner
    rw [ha,hb] at x v
    have solve (c d : Fin q) (x : -8=13*c+(-8)*d) (v : -13=13*d+(-8)*c+(-8)*d) : c= -144 ∧ d= -233 := by
      constructor
      · calc
          c = 5*(13*c+(-8)*d)+8*(13*d+(-8)*c+(-8)*d) := by grobner
          _ = -144 := by rw [← x,← v];grobner
      · calc
          d = 8*(13*c+(-8)*d)+13*(13*d+(-8)*c+(-8)*d) := by grobner
          _ = -233 := by rw [← x,← v];grobner
    obtain ⟨cc,dd⟩:=solve c d (by grobner) (by grobner)
    exact Or.inr (Prod.ext cc dd)
  · have ha : a= -5 := by grobner
    rw [ha,hb] at x v
    have solve (c d : Fin q) (x : -8=(-5)*c+(-8)*d) (v : -13=(-5)*d+(-8)*c+(-8)*d) : c=0 ∧ d=1 := by
      constructor
      · calc
          c = (-13)*((-5)*c+(-8)*d)+8*((-5)*d+(-8)*c+(-8)*d) := by grobner
          _ = 0 := by rw [← x,← v];grobner
      · calc
          d = 8*((-5)*c+(-8)*d)+(-5)*((-5)*d+(-8)*c+(-8)*d) := by grobner
          _ = 1 := by rw [← x,← v];grobner
    obtain ⟨cc,dd⟩:=solve c d (by grobner) (by grobner)
    exact Or.inl (Prod.ext cc dd)

private theorem shortened_product {p q S : Nat} [NeZero p] [NeZero q] (big : 8 < p*q)
    (pp : 2 < p) (qq : 2 < q) (po : p%2=1) (qo : q%2=1) (cp : p.Coprime q)
    (pr : phase p p=(1,-1)) (qr : phase q q=(1,-1))
    (sp : 0 < S) (short : S < 2*(q+1)) (sr : phase q S=(1,0))
    (hit : p*q∣fib (p*q+7)+8) : ∃ i,0 < i ∧ i < p*q+7 ∧ p*q∣fib i+8 := by
  obtain ⟨d,dp,dr,minimal⟩:=ord_min S sp sr
  have ds:=minimal S sp sr
  obtain ⟨k,eq⟩:=ord_divides dp dr minimal (inert_period qr)
  have half : phase q (q+1)=(-1,0) := by
    rw [ph_add,qr,show phase q 1=(0,1) from rfl]
    apply Prod.ext <;> dsimp [mul] <;> grobner
  have nodiv : ¬ d∣q+1 := by
    rintro ⟨l,hl⟩
    have pos := period dr l 0
    rw [Nat.add_zero,← hl,half] at pos
    have imposs := congrArg Prod.fst pos
    change -(1:Fin q)=1 at imposs
    have z : (2:Fin q)=0 := by grobner
    have b:=Nat.le_of_dvd (by decide : 0 < 2) (divides_cast 2 z)
    omega
  have ko : k%2=1 := by
    by_cases ev:k%2=0
    · have ks : k=2*(k/2) := by omega
      apply False.elim;apply nodiv;refine ⟨k/2,?_⟩
      have doubled : 2*(q+1)=2*(d*(k/2)) := by rw [eq,ks];grobner
      omega
    · omega
  have kbig : 3 ≤ k := by
    by_cases one:k=1
    · rw [one,Nat.mul_one] at eq;omega
    · omega
  have mod4 : d%4=0 := by
    have j : (2*(q+1))%4=0 := by omega
    rw [eq,Nat.mul_mod] at j
    have ko' : k%4%2=1 := by omega
    have tab : ∀ i j : Fin 4, j.val%2=1 → (i.val*j.val)%4=0 → i.val=0 := by decide +kernel
    exact tab ⟨d%4,Nat.mod_lt _ (by decide)⟩ ⟨k%4,Nat.mod_lt _ (by decide)⟩ ko' j
  let P := ((p+1)/2)*d
  have rp : ReturnsN p P := by
    have pe : (p+1)=2*((p+1)/2) := by omega
    have de : d=4*(d/4) := by omega
    have e : P=2*(p+1)*(d/4) := by dsimp only [P];grobner
    rw [e];exact ret_multiple (ret_of_phase (by omega) (inert_period pr)) _
  have rq : ReturnsN q P := by
    dsimp only [P];rw [Nat.mul_comm];exact ret_multiple (ret_of_phase (by omega) dr) _
  have triple : 3*d ≤ 2*(q+1) := by
    rw [eq,Nat.mul_comm d k];exact Nat.mul_le_mul_right _ kbig
  have bound:=Nat.mul_le_mul_left ((p+1)/2) triple
  have pe : 2*((p+1)/2)=p+1 := by omega
  have b : 3*P ≤ (p+1)*(q+1) := by
    dsimp only [P];conv => rhs;rw [←pe]
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using bound
  have pq : p ≤ p*q := Nat.le_mul_of_pos_right _ (by omega)
  have qq' : q ≤ p*q := Nat.le_mul_of_pos_left _ (by omega)
  have exp : (p+1)*(q+1)=p*q+p+q+1 := by grobner
  exact early big (Nat.mul_pos (by omega) dp) (by omega) (coprime_ret cp rp rq) hit

private theorem inert_short {p q : Nat} [NeZero q] (lt : p < q) (pp : 2 < p) (qq : 10 < q)
    (choice : phase q p=(0,1) ∨ phase q p=(-(144:Fin q),-(233:Fin q))) :
    ∃ S,0 < S ∧ S < 2*(q+1) ∧ phase q S=(1,0) := by
  rcases choice with one|neg
  · refine ⟨p-1,by omega,by omega,?_⟩
    apply cancel_prefix q 1 (p-1) 0
    rw [show 1+(p-1)=p by omega];exact one
  have sq : phase q (2*p)=phase q 26 := by
    rw [show 2*p=p+p by omega,ph_add q p p,neg,show 26=13+13 by decide,ph_add q 13 13,
        show phase q 13=(144,233) from rfl]
    apply Prod.ext <;> dsimp only [mul] <;> grobner
  by_cases small : p < 13
  · refine ⟨26-2*p,by omega,by omega,?_⟩
    apply cancel_prefix q (2*p) (26-2*p) 0
    rw [show 2*p+(26-2*p)=26 by omega,Nat.add_zero];exact sq.symm
  by_cases equal : p=13
  · rw [equal,show phase q 13=(144,233) from rfl] at neg
    have x:=congrArg Prod.fst neg
    have y:=congrArg Prod.snd neg
    change (144:Fin q)= -144 at x
    change (233:Fin q)= -233 at y
    have z : (2:Fin q)=0 := by grobner
    have bad:=Nat.le_of_dvd (by decide : 0 < 2) (divides_cast 2 z)
    omega
  · refine ⟨2*p-26,by omega,by omega,?_⟩
    apply cancel_prefix q 26 (2*p-26) 0
    rw [show 26+(2*p-26)=2*p by omega,Nat.add_zero];exact sq

private theorem five_other {r : Nat} [NeZero r] (pr : IsPrimeN r) (odd : r%2=1) (notFive : r≠5) :
    ¬5*r∣fib (5*r+7)+8 := by
  intro hit
  have hr:=Nat.dvd_trans (Nat.dvd_mul_left r 5) hit
  have pos:=pr.1
  rcases roots (euclid pr) with div|split|inert
  · have lim:=Nat.le_of_dvd (by decide : 0 < 5) div
    have tab : ∀ i : Fin 6,1 < i.val → i.val∣5 → i.val=5 := by decide +kernel
    exact notFive (tab ⟨r,by omega⟩ pos div)
  · have idx : 5*r+7=(r-1)*5+12 := by omega
    have h : r∣fib 12+8 := residue_transfer hr (by rw [idx,period (split_period pos split)])
    change r∣152 at h
    have lim:=Nat.le_of_dvd (by decide : 0 < 152) h
    have tab : ∀ i : Fin 153,1 < i.val → i.val%2=1 → i.val∣152 → i.val=19 := by decide +kernel
    have e:=tab ⟨r,by omega⟩ pos odd h
    change r=19 at e
    subst r;exact (by rw [←fib_power];decide +kernel : ¬5*19∣fib (5*19+7)+8) hit
  · have eq:=cast_zero hr
    rw [natCast_add,← fib_power] at eq
    change (phase r (5*r+7)).2+8=0 at eq
    have half : phase r (r+1)=(-1,0) := by
      rw [ph_add,inert,show phase r 1=(0,1) from rfl]
      apply Prod.ext <;> dsimp only [mul] <;> grobner
    rw [show 5*r+7=2*(r+1)*2+(r+1+2) by omega,period (inert_period inert),
      ph_add r (r+1) 2,half,show phase r 2=(1,1) from rfl] at eq
    dsimp only [mul] at eq
    have rd : r∣7 := divides_cast 7 (by grobner)
    have lim:=Nat.le_of_dvd (by decide : 0 < 7) rd
    have tab : ∀ i : Fin 8,1 < i.val → i.val∣7 → i.val=7 := by decide +kernel
    have e:=tab ⟨r,by omega⟩ pos rd
    change r=7 at e
    subst r;exact (by rw [←fib_power];decide +kernel : ¬5*7∣fib (5*7+7)+8) hit

/-- A product of two different odd primes cannot have its first positive hit at n+7. -/
theorem odd_semiprime_earlier {p q : Nat} (lt : p < q) (hp : IsPrimeN p) (hq : IsPrimeN q)
    (po : p%2=1) (qo : q%2=1) (hit : p*q∣fib (p*q+7)+8) :
    ∃ i,0 < i ∧ i < p*q+7 ∧ p*q∣fib i+8 := by
  have pp:=hp.1;have qq:=hq.1
  letI : NeZero p := ⟨by omega⟩
  letI : NeZero q := ⟨by omega⟩
  have cop : p.Coprime q := cp_of_prime hp (fun d => by rcases hq.2 p d with e|e <;> omega)
  have big : 8 < p*q := by have :=Nat.mul_le_mul (show 3 ≤ p by omega) (show 3 ≤ q by omega);omega
  by_cases pf:p=5
  · subst p;exact False.elim (five_other hq qo (by omega) hit)
  by_cases qf:q=5
  · subst q;rw [Nat.mul_comm p 5] at hit;exact False.elim (five_other hp po (by omega) hit)
  have nofive (u : Nat) (pr : 1 < u) (nf : u≠5) : ¬u∣5 := by
    intro d;have lim:=Nat.le_of_dvd (by decide : 0 < 5) d
    have tab : ∀ i : Fin 6,1 < i.val → i.val∣5 → i.val=5 := by decide +kernel
    exact nf (tab ⟨u,by omega⟩ pr d)
  rcases roots (euclid hp) with d|ps|pi
  · exact False.elim (nofive p pp pf d)
  · rcases roots (euclid hq) with d|qs|qi
    · exact False.elim (nofive q qq qf d)
    · let T:=(p-1)*(q-1)
      have a : ReturnsN p T := ret_multiple (ret_of_phase pp (split_period pp ps)) _
      have b : ReturnsN q T := by
        dsimp only [T];rw [Nat.mul_comm];exact ret_multiple (ret_of_phase qq (split_period qq qs)) _
      have bd:=Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le q 1)
      exact early big (Nat.mul_pos (by omega) (by omega)) (by omega) (coprime_ret cop a b) hit
    · rw [Nat.mul_comm p q] at hit ⊢
      exact across_split pp qi ps cop.symm qq hit
  · rcases roots (euclid hq) with d|qs|qi
    · exact False.elim (nofive q qq qf d)
    · exact across_split qq pi qs cop pp hit
    · by_cases small:q ≤ 10
      · have tab : ∀ i j : Fin 11,2 < i.val → i.val < j.val → i.val%2=1 → j.val%2=1 →
            i.val≠5 → j.val≠5 → i.val*j.val∣(power (i.val*j.val+7)).2+8 →
            ∃ k : Fin 80,0 < k.val ∧ k.val < i.val*j.val+7 ∧ i.val*j.val∣(power k.val).2+8 := by decide +kernel
        obtain ⟨k,pk,bk,dk⟩:=tab ⟨p,by omega⟩ ⟨q,by omega⟩ (show 2 < p by omega) lt po qo pf qf (by simpa only [fib_power] using hit)
        exact ⟨k.val,pk,bk,by simpa only [fib_power] using dk⟩
      · have choice:=inert_other hq po qi (Nat.dvd_trans (Nat.dvd_mul_left q p) hit) qo
        obtain ⟨S,sp,short,r⟩:=inert_short lt (by omega) (by omega) choice
        exact shortened_product big (by omega) (by omega) po qo cop pi qi sp short r hit

end A214791TwicePrime

namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

theorem pair_ident (t : Nat) :
    A214791PrimePowers.pair t=((power t).2,(power t).1+(power t).2) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [A214791PrimePowers.pair,power,ih]

theorem to_pair_return {m t : Nat} (r : ReturnsN m t) : A214791PrimePowers.Returns m t := by
  obtain ⟨a,b,x,y⟩:=r
  unfold A214791PrimePowers.Returns
  rw [pair_ident]
  constructor
  · exact Int.ofNat_dvd.mpr ⟨b,y⟩
  · refine ⟨(a:Int)+(b:Int),?_⟩
    rw [x,y];push_cast;grobner

theorem from_pair_return {m t : Nat} (ht : 2 ≤ t) (r : A214791PrimePowers.Returns m t) :
    ReturnsN m t := by
  unfold A214791PrimePowers.Returns at r
  rw [pair_ident] at r
  have y : m∣(power t).2 := Int.ofNat_dvd.mp r.1
  have pos (s : Nat) : 0 < (power (s+1)).2 := by
    induction s with
    | zero => decide
    | succ s ih => change 0 < (power (s+1)).1+(power (s+1)).2;omega
  have one : 1 ≤ (power t).1 := by
    obtain ⟨s,rfl⟩ : ∃ s,t=s+2 := ⟨t-2,by omega⟩
    exact pos s
  have first : (m:Int)∣((power t).1:Int)-1 := by
    have z:=Int.dvd_sub r.2 r.1
    change (m:Int)∣(((power t).1+(power t).2:Nat):Int)-1-((power t).2:Int) at z
    rw [Int.natCast_add] at z
    rwa [show ((power t).1:Int)+(power t).2-1-(power t).2=((power t).1:Int)-1 by omega] at z
  have z : m∣(power t).1-1 := Int.ofNat_dvd.mp (by rw [Int.natCast_sub one];exact first)
  obtain ⟨a,ha⟩:=z;obtain ⟨b,hb⟩:=y
  exact ⟨a,b,by omega,hb⟩

theorem base_period {p : Nat} (pr : IsPrimeN p) (odd : ¬2∣p) :
    ∃ h,0 < h ∧ h ≤ p ∧ ReturnsN p (4*h) := by
  by_cases three:p=3
  · subst p;exact ⟨2,by decide,by decide,ret_of_phase (by decide) (by decide +kernel)⟩
  by_cases five:p=5
  · subst p;exact ⟨5,by decide,by decide,ret_of_phase (by decide) (by decide +kernel)⟩
  have clean : Clean p := ⟨odd,fun d=>by rcases pr.2 3 d with e|e <;> omega,
    fun d=>by rcases pr.2 5 d with e|e <;> omega⟩
  obtain ⟨h,pos,ret,bound⟩:=pp_period pr clean 0
  have boundp : 7*h ≤ 4*p := by simpa using bound
  have retp : ReturnsN p (4*h) := by simpa using ret
  exact ⟨h,pos,by omega,retp⟩

theorem all_periods (n : Nat) (nz : 0 < n) (odd : ¬2∣n) :
    ∃ h,0 < h ∧ h ≤ n ∧ ReturnsN n (4*h) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases one:n=1
    · subst n;exact ⟨1,by decide,by decide,1,3,by decide,by decide⟩
    obtain ⟨p,pr,pd⟩:=choose_prime n (by omega)
    obtain ⟨e,m,eq,nd⟩:=peel pr.1 n nz
    cases e with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at eq;exact False.elim (nd (eq ▸ pd))
    | succ e =>
      obtain ⟨u,pu,bu,ru⟩:=base_period pr (fun z=>odd (Nat.dvd_trans z pd))
      have lifted (e : Nat) : ReturnsN (p^(e+1)) (4*(u*p^e)) := by
        induction e with
        | zero => simpa using ru
        | succ e h =>
          have z:=lift h (show p∣p^(e+1) from ⟨p^e,by rw [Nat.pow_succ,Nat.mul_comm]⟩)
          rw [Nat.pow_succ p (e+1),Nat.pow_succ p e]
          rw [Nat.pow_succ p e] at z
          simpa only [Nat.mul_assoc] using z
      have pm : 0 < m := by by_cases z:m=0 <;> simp_all <;> omega
      have exp : 1 < p^(e+1) := Nat.one_lt_pow (by omega) pr.1
      have lt : m < n := by rw [eq];simpa using Nat.mul_lt_mul_of_pos_right exp pm
      have md : m∣n := ⟨p^(e+1),eq.trans (Nat.mul_comm _ _)⟩
      obtain ⟨v,pv,bv,rv⟩:=ih m lt pm (fun z=>odd (Nat.dvd_trans z md))
      have cop:=(cp_of_prime pr nd).pow_left (e+1)
      have holder:=ret_multiple (lifted e) v
      have other:=ret_multiple rv (u*p^e)
      rw [show 4*v*(u*p^e)=4*((u*p^e)*v) by grobner] at other
      rw [Nat.mul_assoc] at holder
      have bound:=Nat.mul_le_mul (Nat.mul_le_mul_right (p^e) bu) bv
      refine ⟨u*p^e*v,Nat.mul_pos (Nat.mul_pos pu (Nat.pow_pos (by have:=pr.1;omega))) pv,?_,eq ▸ coprime_ret cop holder other⟩
      rw [eq,Nat.pow_succ,Nat.mul_comm (p^e) p];exact bound

/-- An odd first-hit term has no repeated prime factor other than 3 or 13. -/
theorem odd_square_divisor_earlier {p n : Nat} (pr : IsPrimeN p) (away : p≠3 ∧ p≠13)
    (odd : n%2=1) (square : p^(2 : Nat)∣n) (hit : n∣fib (n+7)+8) :
    ∃ i,0 < i ∧ i < n+7 ∧ n∣fib i+8 := by
  have nz : 0 < n := by omega
  have p2 : p∣p^(2 : Nat) := ⟨p,by rw [Nat.pow_succ,Nat.pow_one]⟩
  have pd:=Nat.dvd_trans p2 square
  have no2 : ¬2∣n := by omega
  have oddp : ¬2∣p := fun d=>no2 (Nat.dvd_trans d pd)
  have large : 4 < p := by have:=pr.1;omega
  obtain ⟨e,m,eq,nd⟩:=peel pr.1 n nz
  have e2 : 2 ≤ e := by
    cases e with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at eq;exact False.elim (nd (eq ▸ pd))
    | succ e =>
      cases e with
      | zero =>
        rw [Nat.pow_one] at eq
        rw [eq,show p^(2 : Nat)=p*p by rw [Nat.pow_succ,Nat.pow_one]] at square
        exact False.elim (nd (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < p) square))
      | succ e => omega
  have md : m∣n := ⟨p^e,eq.trans (Nat.mul_comm _ _)⟩
  have qd : p^e∣n := ⟨m,eq⟩
  have pm : 0 < m := by by_cases z:m=0 <;> simp_all <;> omega
  obtain ⟨u,pu,bu,ru⟩:=base_period pr oddp
  obtain ⟨v,pv,bv,rv⟩:=all_periods m pm (fun d=>no2 (Nat.dvd_trans d md))
  have hit' : n∣(A214791PrimePowers.pair (n+7)).1+8 := by simpa only [pair_ident,fib_power] using hit
  have kept:=A214791PrimePowers.unchanged_returns p e n (4*u) pr.1 pr.2 (by omega) pd qd odd hit' (to_pair_return ru)
  have lift:=from_pair_return (by omega) kept
  have a:=ret_multiple lift v
  have b:=ret_multiple rv u
  rw [Nat.mul_assoc] at a
  rw [show 4*v*u=4*(u*v) by grobner] at b
  have r : ReturnsN n (4*(u*v)) := eq ▸ coprime_ret ((cp_of_prime pr nd).pow_left e) a b
  have pbound : 4*p ≤ p^e := by
    have b:=Nat.mul_le_mul_right p (show 4 ≤ p by omega)
    have c:=Nat.pow_le_pow_right (n:=p) (by omega) e2
    rw [Nat.pow_succ p 1,Nat.pow_one] at c;omega
  have bd : 4*(u*v) ≤ n := by
    rw [eq,←Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.le_trans (Nat.mul_le_mul_left 4 bu) pbound) bv
  have big : 8 < n := by
    have bound:=Nat.le_of_dvd nz square
    have pp:=Nat.mul_le_mul (show 5 ≤ p by omega) (show 5 ≤ p by omega)
    rw [Nat.pow_succ,Nat.pow_one] at bound;omega
  letI : NeZero n := ⟨by omega⟩
  let T:=4*(u*v)
  have pos : 0 < T := Nat.mul_pos (by decide) (Nat.mul_pos pu pv)
  have z:=residue_transfer hit (congrArg Prod.snd (index_mod (phase_of_ret r) (n+7)))
  have gt : 0 < (n+7)%T := by
    by_cases zero : (n+7)%T=0
    · change n∣fib ((n+7)%T)+8 at z
      rw [zero,show fib 0=0 from rfl,Nat.zero_add] at z
      have :=Nat.le_of_dvd (by decide : 0 < 8) z;omega
    · omega
  exact ⟨(n+7)%T,gt,by have :=Nat.mod_lt (n+7) pos;dsimp only [T] at *;omega,z⟩

end A214791TwicePrime

namespace A214791TwicePrime
open A214791PrimePowers (state state_spec pair)
private theorem cube_pair_ident (t : Nat) : pair t=((power t).2,(power t).1+(power t).2) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [pair,power,ih]

theorem terminal_residue {n m P t : Nat} (div : m∣n) (hit : n∣fib t+8)
    (pos : 0 < P) (r : state m P=state m 0) : ((state m (t%P)).1+8)%m=0 := by
  rw [←A214791PrimePowers.index_mod m P pos r t,state_spec,cube_pair_ident,fib_power]
  simpa only [Nat.mod_add_mod] using Nat.mod_eq_zero_of_dvd (Nat.dvd_trans div hit)

set_option maxRecDepth 12000 in
private theorem cycle13 : state 2197 4732=state 2197 0 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem checks13 : ∀ i : Fin 28,
    ((state 2197 (169*i.val+7)).1+8)%2197≠0 ∧
    ((state 2197 (169*i.val+162)).1+8)%2197≠0 := by decide +kernel

/-- Neither terminal congruence is possible for odd multiples of 27 or 2197. -/
theorem cubic_obstruction {n t : Nat} (odd : n%2=1) (side : t=n+7 ∨ (7 ≤ n ∧ t=n-7))
    (hit : n∣fib t+8) : ¬27∣n ∧ ¬2197∣n := by
  constructor
  · intro d
    have h:=terminal_residue d hit (by decide : 0 < 72) (by decide +kernel)
    have tab : ∀ i : Fin 72, i.val%2=0 → (i.val%9=7 ∨ i.val%9=2) →
        ((state 27 i.val).1+8)%27≠0 := by decide +kernel
    apply tab ⟨t%72,Nat.mod_lt _ (by decide)⟩ _ _ h
    · change t%72%2=0;rcases side with e|⟨big,e⟩ <;> omega
    · change t%72%9=7 ∨ t%72%9=2;rcases side with e|⟨big,e⟩ <;> omega
  · intro d
    have h:=terminal_residue d hit (by decide : 0 < 4732) cycle13
    let k:=(t%4732)/169
    have small : k < 28 := by dsimp only [k];omega
    have tab:=checks13 ⟨k,small⟩
    rcases side with e|⟨big,e⟩
    · have red : t%4732=169*k+7 := by dsimp only [k];omega
      rw [red] at h;exact tab.1 h
    · have red : t%4732=169*k+162 := by dsimp only [k];omega
      rw [red] at h;exact tab.2 h

/-- Every odd term of A214791 is cube-free, even at 3 and 13. -/
theorem odd_first_hit_cube_free (n : Nat) (odd : n%2=1) (first : firstHit n (n+7)) :
    ∀ p,IsPrimeN p → ¬p^(3 : Nat)∣n := by
  intro p pr d
  have obs:=cubic_obstruction odd (Or.inl rfl) first.2.1
  by_cases three:p=3
  · subst p;exact obs.1 d
  by_cases thirteen:p=13
  · subst p;exact obs.2 d
  have sq : p^(2 : Nat)∣n := Nat.dvd_trans (show p^(2 : Nat)∣p^(3 : Nat) from ⟨p,by rw [Nat.pow_succ]⟩) d
  obtain ⟨i,pos,lt,hit⟩:=odd_square_divisor_earlier pr ⟨three,thirteen⟩ odd sq first.2.1
  exact first.2.2 i pos lt hit

end A214791TwicePrime

namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

private theorem bAbove (n k : Nat) (h : n < k) : choose n k=0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [choose]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose,ih k (by omega),ih (k+1) (by omega)]

private theorem bDiagonal (n : Nat) : choose n n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose,ih,bAbove n (n+1) (by omega)]

private theorem bWeighted (n k : Nat) :
    (k+1)*choose (n+1) (k+1)=(n+1)*choose n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      have step:=ih 0
      simp only [choose, Nat.zero_add, Nat.one_mul, Nat.mul_one] at step ⊢
      omega
    | succ k =>
      have left:=ih k
      have right:=ih (k+1)
      have mid : choose (n+1) (k+1) = choose n k + choose n (k+1) := rfl
      rw [show choose (n+2) (k+2) = choose (n+1) (k+1)+choose (n+1) (k+2) from rfl]
      grind only


private theorem bSum_add (f g : Nat → Nat) (n : Nat) :
    total (fun k => f k+g k) n = total f n + total g n := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih];omega

private theorem bDrop (f : Nat → Nat) (n : Nat) :
    total f (n+1) = f 0 + total (fun k => f (k+1)) n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [show total f (n+2)=total f (n+1)+f (n+1) from rfl,ih,total];omega


private theorem bInterior {p : Nat} (hp : PrimeFactor p) (k : Nat) (hk : 0 < k) (lt : k < p) :
    p ∣ choose p k := by
  have w:=bWeighted (p-1) (k-1)
  rw [show p-1+1=p by omega,show k-1+1=k by omega] at w
  have h : p∣k*choose p k := ⟨choose (p-1) (k-1),w⟩
  rcases hp.2 _ _ h with bad|good
  · have := Nat.le_of_dvd hk bad;omega
  · exact good


private theorem total_times (f : Nat→Nat) (n x : Nat) :
    total (fun k=>f k*x) n=total f n*x := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih,Nat.add_mul]

private def powersum (x n : Nat) := total (fun k=>choose n k*x^k) (n+1)
private theorem binomial_power (x n : Nat) : powersum x n=(1+x)^n := by
  induction n with
  | zero => simp [powersum,total,choose]
  | succ n ih =>
    let left (k : Nat) := choose n k*x^k*x
    let right (k : Nat) := choose n (k+1)*x^(k+1)
    have split (k : Nat) : choose (n+1) (k+1)*x^(k+1)=left k+right k := by
      simp only [left,right,choose,Nat.pow_succ,Nat.add_mul,Nat.mul_assoc]
    have all : (fun k=>choose (n+1) (k+1)*x^(k+1))=(fun k=>left k+right k) := funext split
    have last : right n = 0 := by simp [right,bAbove n (n+1) (by omega)]
    have middle : powersum x n=1+total right n := by
      unfold powersum;rw [bDrop];simp [right,choose]
    have l : total left (n+1)=powersum x n*x := total_times (fun k=>choose n k*x^k) (n+1) x
    change total _ (n+2)=_
    rw [bDrop,all,bSum_add,l,show total right (n+1)=total right n+right n from rfl,last,Nat.pow_succ,←ih,middle]
    change 1*1+((1+total right n)*x+(total right n+0))=(1+total right n)*(1+x)
    grobner

private theorem freshmen (p x : Nat) (pr : PrimeFactor p) :
    (1+x)^p%p=(1+x^p)%p := by
  rw [←binomial_power];unfold powersum;rw [total,bDiagonal]
  have mid (m : Nat) (lt : m < p) : p∣total (fun k=>choose p (k+1)*x^(k+1)) m := by
    induction m with
    | zero => exact Nat.dvd_zero p
    | succ m ih => exact Nat.dvd_add (ih (by omega)) (Nat.dvd_mul_right_of_dvd (bInterior pr (m+1) (by omega) lt) _)
  have pp:=pr.1
  have h:=bDrop (fun k=>choose p k*x^k) (p-1)
  rw [show p-1+1=p by omega] at h
  rw [h];obtain ⟨u,e⟩:=mid (p-1) (by omega)
  rw [e];simp only [choose,Nat.pow_zero,Nat.one_mul]
  rw [Nat.add_right_comm,Nat.add_mul_mod_self_left]

private theorem little_fermat (p x : Nat) (pr : PrimeFactor p) : x^p%p=x%p := by
  induction x with
  | zero => rw [Nat.zero_pow (by have:=pr.1;omega)]
  | succ x ih =>
    rw [Nat.add_comm x 1,freshmen p x pr,Nat.add_mod,ih,←Nat.add_mod]

/-- A prime equal to 3 modulo 4 cannot divide a number with a square root of -1. -/
theorem root_obstruction {q R x : Nat} (prime : PrimeFactor q) (three : q%4=3)
    (cert : R∣x^(2 : Nat)+1) : ¬q∣R := by
  intro qr
  have qq:=prime.1
  letI : NeZero q:=⟨by omega⟩
  have eq:=cast_zero (Nat.dvd_trans qr cert)
  rw [natCast_add,natCast_pow] at eq
  have ss : (x:Fin q)^(2 : Nat)= -1 := by grobner
  have fp : (x:Fin q)^q=(x:Fin q) := by
    rw [←natCast_pow];apply Fin.ext;exact little_fermat q x prime
  have four : (x:Fin q)^(4 : Nat)=1 := by grobner
  have f (k : Nat) : (x:Fin q)^(4*k)=1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [show 4*(k+1)=4*k+4 by omega,Lean.Grind.Semiring.pow_add,ih,four];grobner
  have idx := congrArg (fun e : Nat => (x:Fin q)^e) (show q=4*(q/4)+3 by omega)
  rw [Lean.Grind.Semiring.pow_add,f] at idx
  rw [idx] at fp
  have twox : (2:Fin q)*x=0 := by grobner
  rcases zero_product prime _ _ twox with bad|bad
  · have bd:=Nat.le_of_dvd (by decide : 0 < 2) (divides_cast 2 bad);omega
  · have one : (1:Fin q)=0 := by grobner
    have bd:=Nat.le_of_dvd (by decide : 0 < 1) (divides_cast 1 one);omega

private theorem no_five {n : Nat} (odd : n%2=1) (hit : n∣fib (n+7)+8) : ¬5∣n := by
  intro d
  have z:=terminal_residue d hit (by decide : 0 < 20) (by decide +kernel)
  have cases : (n+7)%20=2 ∨ (n+7)%20=12 := by omega
  rcases cases with x|x <;> rw [x] at z
  · exact (by decide +kernel : ((A214791PrimePowers.state 5 2).1+8)%5≠0) z
  · exact (by decide +kernel : ((A214791PrimePowers.state 5 12).1+8)%5≠0) z

theorem divisor_prime {p : Nat} (hp : PrimeFactor p) : IsPrimeN p := by
  refine ⟨hp.1,?_⟩
  rintro d ⟨k,e⟩
  have pp:=hp.1
  have dp : 0 < d := by by_cases z:d=0 <;> simp_all <;> omega
  have kp : 0 < k := by by_cases z:k=0 <;> simp_all <;> omega
  rcases hp.2 d k (by simpa only [← e] using Nat.dvd_refl p) with x|x
  · have a:=Nat.le_of_dvd dp x
    have b:=Nat.le_of_dvd (show 0 < p by omega) (show d∣p from ⟨k,e⟩)
    exact Or.inr (by omega)
  · have a:=Nat.le_of_dvd kp x
    have b:=Nat.le_of_dvd (show 0 < p by omega) (show k∣p from ⟨d,e.trans (Nat.mul_comm _ _)⟩)
    have same : k=p := by omega
    rw [same] at e
    exact Or.inl (Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) (by simpa only [Nat.one_mul] using e.symm : d*p=1*p))

private theorem inverse_algebra {q : Nat} [NeZero q] (a b u v : Fin q) : b*(u^(2 : Nat)+u*v-v^(2 : Nat))=u*(a*v+b*u+b*v)-v*(a*u+b*v) := by grobner

theorem even_inverse {q i j : Nat} [NeZero q] (even : j%2=0) (neg : phase q (i+j)=(-1,0)) :
    (phase q i).2=(phase q j).2 := by
  let a:=(phase q i).1;let b:=(phase q i).2
  let u:=(phase q j).1;let v:=(phase q j).2
  have det (t : Nat) : (phase q (2*t)).1^(2 : Nat)+(phase q (2*t)).1*(phase q (2*t)).2-(phase q (2*t)).2^(2 : Nat)=1 := by
    induction t with
    | zero => change (1:Fin q)^(2 : Nat)+1*0-0^(2 : Nat)=1;grobner
    | succ t ih =>
      rw [show 2*(t+1)=2*t+2 by omega,ph_add q (2*t) 2,show phase q 2=(1,1) from rfl]
      dsimp only [mul] at ih ⊢;grobner
  have e:=det (j/2);rw [show 2*(j/2)=j by omega] at e
  change u^(2 : Nat)+u*v-v^(2 : Nat)=1 at e
  rw [ph_add] at neg
  have f:=congrArg Prod.fst neg;have g:=congrArg Prod.snd neg
  change a*u+b*v= -1 at f
  change a*v+b*u+b*v=0 at g
  change b=v
  calc
    b = b*(u^(2 : Nat)+u*v-v^(2 : Nat)) := by rw [e];grobner
    _ = u*(a*v+b*u+b*v)-v*(a*u+b*v) := inverse_algebra a b u v
    _ = v := by rw [g,f];grobner

private theorem square_terminal {c q : Nat} [NeZero q] (cp : 7 ≤ c) (odd : c%2=1)
    (qp : 1 < q) (hit : q∣fib (c*q+7)+8) :
    (phase q q=(0,1) → q∣fib (c+7)+8) ∧ (phase q q=(1,-1) → q∣fib (c-7)+8) := by
  constructor
  · intro split
    have eq : c*q+7=(q-1)*c+(c+7) := by
      have h : q-1+1=q := by omega
      grobner
    exact residue_transfer hit (by rw [eq,period (split_period qp split)])
  · intro inert
    have half : phase q (q+1)=(-1,0) := by
      rw [ph_add,inert,show phase q 1=(0,1) from rfl];apply Prod.ext <;> dsimp only [mul] <;> grobner
    apply residue_transfer hit;apply even_inverse (by omega)
    have idx : c*q+7+(c-7)=2*(q+1)*(c/2)+(q+1) := by
      have cs : 2*(c/2)+1=c := by omega
      have diff : c-7+7=c := by omega
      grobner
    rw [idx,period (inert_period inert),half]

private theorem split211 : phase 211 211≠(1,-1) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem square_cofactor {p q : Nat} (choice : p=3 ∨ p=13) (hq : PrimeFactor q)
    (odd : q%2=1) (hit : p^(2 : Nat)*q∣fib (p^(2 : Nat)*q+7)+8) : False := by
  have qp:=hq.1
  letI : NeZero q:=⟨by omega⟩
  have hqhit:=Nat.dvd_trans (Nat.dvd_mul_left q (p^(2 : Nat))) hit
  have opts:=roots hq
  rcases choice with h|h <;> subst p
  · have mod9:=terminal_residue (Nat.dvd_mul_right 9 q) hit (by decide : 0 < 24) (by decide +kernel)
    change ((A214791PrimePowers.state 9 ((9*q+7)%24)).1+8)%9=0 at mod9
    rw [show (9*q+7)%24=(9*(q%8)+7)%24 by omega] at mod9
    have tab : ∀ i : Fin 8,i.val%2=1 → ((A214791PrimePowers.state 9 ((9*i.val+7)%24)).1+8)%9=0 → i.val=3 := by decide +kernel
    have res : q%8=3 := tab ⟨q%8,Nat.mod_lt _ (by decide)⟩ (by change q%8%2=1;omega) mod9
    have cases:=square_terminal (c:=9) (by decide) (by decide) qp hqhit
    have small : q∣5 ∨ q∣995 ∨ q∣9 := by
      rcases opts with d|s|i
      · exact Or.inl d
      · have z:=cases.1 s;rw [←fib_power] at z;exact Or.inr (Or.inl z)
      · have z:=cases.2 i;rw [←fib_power] at z;exact Or.inr (Or.inr z)
    have sel : q∣5 ∨ q∣199 ∨ q∣9 := by
      rcases small with d|d|d
      · exact Or.inl d
      · rcases hq.2 5 199 d with x|x
        · exact Or.inl x
        · exact Or.inr (Or.inl x)
      · exact Or.inr (Or.inr d)
    have bound : q ≤ 199 := by rcases sel with d|d|d <;> have :=Nat.le_of_dvd (by decide) d <;> omega
    have tab2 : ∀ i : Fin 200,1 < i.val → i.val%8=3 → (i.val∣5 ∨ i.val∣199 ∨ i.val∣9) → i.val=3 := by decide +kernel
    have eq:=tab2 ⟨q,by omega⟩ qp res sel
    change q=3 at eq;subst q
    exact (by rw [←fib_power];decide +kernel : ¬3^(2 : Nat)*3∣fib (3^(2 : Nat)*3+7)+8) hit
  · have mod169:=terminal_residue (Nat.dvd_mul_right 169 q) hit (by decide : 0 < 364) (by decide +kernel)
    change ((A214791PrimePowers.state 169 ((169*q+7)%364)).1+8)%169=0 at mod169
    rw [show (169*q+7)%364=(169*(q%28)+7)%364 by omega] at mod169
    have tab : ∀ i : Fin 28,i.val%2=1 → ((A214791PrimePowers.state 169 ((169*i.val+7)%364)).1+8)%169=0 → i.val=15 := by decide +kernel
    have res : q%28=15 := tab ⟨q%28,Nat.mod_lt _ (by decide)⟩ (by change q%28%2=1;omega) mod169
    have three : q%4=3 := by omega
    have cases:=square_terminal (c:=169) (by decide) (by decide) qp hqhit
    rcases opts with five|split|inert
    · have bd:=Nat.le_of_dvd (by decide : 0 < 5) five;omega
    · have z:=cases.1 split;rw [←fib_power] at z
      rw [show (power (169+7)).2+8=2706074082469569338358691163510069165 by decide +kernel] at z
      exact root_obstruction (x:=1047719875027619403942473736537962137) hq three (by decide +kernel) z
    · have z:=cases.2 inert;rw [←fib_power] at z
      rw [show (power (169-7)).2+8=64776804192*49555652667603397244917 by decide +kernel] at z
      rcases hq.2 _ _ z with small|large
      · change q∣2^(5 : Nat)*3^(4 : Nat)*83*211*1427 at small
        have primePow (x k : Nat) (d:q∣x^k) : q∣x := by
          induction k with
          | zero => exact False.elim (by have :=Nat.dvd_one.mp d;omega)
          | succ k ih =>
            rw [Nat.pow_succ] at d;rcases hq.2 _ _ d with dx|dx
            · exact ih dx
            · exact dx
        have factors : q∣2 ∨ q∣3 ∨ q∣83 ∨ q∣211 ∨ q∣1427 := by
          rcases hq.2 _ _ small with u|v
          · rcases hq.2 _ _ u with u|v
            · rcases hq.2 _ _ u with u|v
              · rcases hq.2 _ _ u with u|v
                · exact Or.inl (primePow 2 5 u)
                · exact Or.inr (Or.inl (primePow 3 4 v))
              · exact Or.inr (Or.inr (Or.inl v))
            · exact Or.inr (Or.inr (Or.inr (Or.inl v)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr v)))
        have bd : q ≤ 1427 := by rcases factors with d|d|d|d|d <;> have :=Nat.le_of_dvd (by decide) d <;> omega
        have only : ∀ i : Fin 1428, i.val%28=15 → (i.val∣2 ∨ i.val∣3 ∨ i.val∣83 ∨ i.val∣211 ∨ i.val∣1427) → i.val=211 := by decide +kernel
        have eq:=only ⟨q,by omega⟩ res factors;change q=211 at eq;subst q
        exact split211 inert
      · exact root_obstruction (x:=14305491317748295309159) hq three (by decide +kernel) large

private theorem pair_ident_final (t : Nat) : A214791PrimePowers.pair t=((power t).2,(power t).1+(power t).2) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [A214791PrimePowers.pair,power,ih]

theorem power_factor {p i j : Nat} (le : i ≤ j) : p^i∣p^j := by
  refine ⟨p^(j-i),?_⟩
  have eq : j=i+(j-i) := by omega
  exact (congrArg (fun k : Nat=>p^k) eq).trans (Nat.pow_add p i (j-i))

private theorem pure_term (p j : Nat) (prime : IsPrimeN p) (f : firstHit (p^j) (p^j+7)) :
    IsPrimeN (p^j) := by
  cases j with
  | zero =>
    exact False.elim (f.2.2 1 (by decide) (by simp) (Nat.one_dvd _))
  | succ j =>
    cases j with
    | zero => simpa using prime
    | succ j =>
      have h : p^(j+2)∣(A214791PrimePowers.pair (p^(j+2)+7)).1+8 := by simpa only [pair_ident_final,fib_power] using f.2.1
      obtain ⟨i,pi,lt,hit⟩:=A214791PrimePowers.prime_power_excluded p (j+2) prime.1 (by omega) prime.2 h
      exact False.elim (f.2.2 i pi lt (by simpa only [pair_ident_final,fib_power] using hit))

set_option maxRecDepth 10000 in
/-- On the odd branch the first positive Fibonacci hit at n+7 forces n to be prime. -/
theorem odd_first_implies_prime (n : Nat) (odd : n%2=1) (first : firstHit n (n+7)) : IsPrimeN n := by
  obtain ⟨a,p,q,b,c,hp,hq,eq⟩:=odd_first_hit_shape n odd (Or.inl first)
  have notfive:=no_five odd first.2.1
  cases a with
  | succ a =>
    exact False.elim (notfive (Nat.dvd_trans (show 5∣5^(a+1) from ⟨5^a,by rw [Nat.pow_succ,Nat.mul_comm]⟩)
      (show 5^(a+1)∣n from ⟨p^b*q^c,eq⟩)))
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at eq
    have primes := divisor_prime hp
    have primeq := divisor_prime hq
    by_cases same : p=q
    · subst q;rw [←Nat.pow_add] at eq;subst n;exact pure_term p _ primes first
    cases b with
    | zero =>
      simp only [Nat.pow_zero,Nat.one_mul] at eq
      subst n;exact pure_term q _ primeq first
    | succ b =>
      cases c with
      | zero =>
        simp only [Nat.pow_zero,Nat.mul_one] at eq
        subst n;exact pure_term p _ primes first
      | succ c =>
        have pb : p^(b+1)∣n := ⟨q^(c+1),eq⟩
        have qc : q^(c+1)∣n := ⟨p^(b+1),eq.trans (Nat.mul_comm _ _)⟩
        have pp : p∣n := Nat.dvd_trans (by simpa using power_factor (p:=p) (i:=1) (j:=b+1) (by omega)) pb
        have qq : q∣n := Nat.dvd_trans (by simpa using power_factor (p:=q) (i:=1) (j:=c+1) (by omega)) qc
        have oddbase (x : Nat) (d : x∣n) : x%2=1 := by
          by_cases ev:x%2=0
          · have bad:=Nat.dvd_trans (Nat.dvd_of_mod_eq_zero ev) d;omega
          · omega
        have po:=oddbase p pp;have qo:=oddbase q qq
        have cubes:=odd_first_hit_cube_free n odd first
        have small (r j : Nat) (pr : IsPrimeN r) (d : r^(j+1)∣n) : j=0 ∨ j=1 := by
          by_cases big : 3 ≤ j+1
          · exact False.elim (cubes r pr (Nat.dvd_trans (power_factor big) d))
          · omega
        have exception (r : Nat) (pr : IsPrimeN r) (d : r^(2 : Nat)∣n) : r=3 ∨ r=13 := by
          by_cases three:r=3
          · exact Or.inl three
          by_cases thirteen:r=13
          · exact Or.inr thirteen
          obtain ⟨i,pos,lt,h⟩:=odd_square_divisor_earlier pr ⟨three,thirteen⟩ odd d first.2.1
          exact False.elim (first.2.2 i pos lt h)
        rcases small p b primes pb with u|u <;> rcases small q c primeq qc with v|v <;> subst b <;> subst c
        · have finaleq : n=p*q := by simpa using eq
          clear eq;subst n
          by_cases lt : p < q
          · obtain ⟨i,pos,l,h⟩:=odd_semiprime_earlier lt primes primeq po qo first.2.1
            exact False.elim (first.2.2 i pos l h)
          · rw [Nat.mul_comm p q] at first
            obtain ⟨i,pos,l,h⟩:=odd_semiprime_earlier (p:=q) (q:=p) (by omega) primeq primes qo po first.2.1
            exact False.elim (first.2.2 i pos l h)
        · have finaleq : n=q^(2 : Nat)*p := by simpa using eq.trans (Nat.mul_comm _ _)
          clear eq;subst n
          exact False.elim (square_cofactor (exception q primeq qc) hp po first.2.1)
        · have finaleq : n=p^(2 : Nat)*q := by simpa using eq
          clear eq;subst n
          exact False.elim (square_cofactor (exception p primes pb) hq qo first.2.1)
        · have x:=exception p primes pb;have y:=exception q primeq qc
          rcases x with x|x <;> rcases y with y|y <;> subst p <;> subst q
          · exact False.elim (same rfl)
          · subst n;exact False.elim ((by rw [←fib_power];decide +kernel : ¬3^(2 : Nat)*13^(2 : Nat)∣fib (3^(2 : Nat)*13^(2 : Nat)+7)+8) first.2.1)
          · subst n;exact False.elim ((by rw [←fib_power];decide +kernel : ¬13^(2 : Nat)*3^(2 : Nat)∣fib (13^(2 : Nat)*3^(2 : Nat)+7)+8) first.2.1)
          · exact False.elim (same rfl)

end A214791TwicePrime

namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

private theorem minus_terminal {c q : Nat} [NeZero q] (cp : 7 ≤ c) (odd : c%2=1)
    (qp : 1 < q) (hit : q∣fib (c*q-7)+8) :
    (phase q q=(0,1) → q∣fib (c-7)+8) ∧ (phase q q=(1,-1) → q∣fib (c+7)+8) := by
  have hi : 7 ≤ c*q := Nat.le_trans cp (Nat.le_mul_of_pos_right _ (by omega))
  constructor
  · intro split
    have eq : c*q-7=(q-1)*c+(c-7) := by
      have h : q-1+1=q := by omega
      have sub : c*q-7+7=c*q := by omega
      have sub' : c-7+7=c := by omega
      grobner
    exact residue_transfer hit (by rw [eq,period (split_period qp split)])
  · intro inert
    have half : phase q (q+1)=(-1,0) := by
      rw [ph_add,inert,show phase q 1=(0,1) from rfl];apply Prod.ext <;> dsimp only [mul] <;> grobner
    apply residue_transfer hit;apply even_inverse (by omega)
    have idx : c*q-7+(c+7)=2*(q+1)*(c/2)+(q+1) := by
      have cs : 2*(c/2)+1=c := by omega
      have sub : c*q-7+7=c*q := by omega
      grobner
    rw [idx,period (inert_period inert),half]

private theorem inert83 : phase 83 83≠(0,1) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem inert1427 : phase 1427 1427≠(0,1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem minus_square_cofactor {p q : Nat} (choice : p=3 ∨ p=13) (hq : PrimeFactor q)
    (odd : q%2=1) (hit : p^(2 : Nat)*q∣fib (p^(2 : Nat)*q-7)+8) : False := by
  have qp:=hq.1
  letI : NeZero q:=⟨by omega⟩
  have hqhit:=Nat.dvd_trans (Nat.dvd_mul_left q (p^(2 : Nat))) hit
  have opts:=roots hq
  rcases choice with h|h <;> subst p
  · have mod9:=terminal_residue (Nat.dvd_mul_right 9 q) hit (by decide : 0 < 24) (by decide +kernel)
    change ((A214791PrimePowers.state 9 ((9*q-7)%24)).1+8)%9=0 at mod9
    rw [show (9*q-7)%24=(9*(q%8)-7)%24 by omega] at mod9
    have tab : ∀ i : Fin 8,i.val%2=1 → ((A214791PrimePowers.state 9 ((9*i.val-7)%24)).1+8)%9=0 → i.val=1 := by decide +kernel
    have res : q%8=1 := tab ⟨q%8,Nat.mod_lt _ (by decide)⟩ (by change q%8%2=1;omega) mod9
    have cases:=minus_terminal (c:=9) (by decide) (by decide) qp hqhit
    have small : q∣5 ∨ q∣995 ∨ q∣9 := by
      rcases opts with d|s|i
      · exact Or.inl d
      · have z:=cases.1 s;rw [←fib_power] at z;exact Or.inr (Or.inr z)
      · have z:=cases.2 i;rw [←fib_power] at z;exact Or.inr (Or.inl z)
    have sel : q∣5 ∨ q∣199 ∨ q∣3 := by
      rcases small with d|d|d
      · exact Or.inl d
      · rcases hq.2 5 199 d with x|x
        · exact Or.inl x
        · exact Or.inr (Or.inl x)
      · rcases hq.2 3 3 d with x|x <;> exact Or.inr (Or.inr x)
    have bound : q ≤ 199 := by rcases sel with d|d|d <;> have :=Nat.le_of_dvd (by decide) d <;> omega
    have tab2 : ∀ i : Fin 200,1 < i.val → i.val%8=1 → ¬(i.val∣5 ∨ i.val∣199 ∨ i.val∣3) := by decide +kernel
    exact tab2 ⟨q,by omega⟩ qp res sel
  · have mod169:=terminal_residue (Nat.dvd_mul_right 169 q) hit (by decide : 0 < 364) (by decide +kernel)
    change ((A214791PrimePowers.state 169 ((169*q-7)%364)).1+8)%169=0 at mod169
    rw [show (169*q-7)%364=(169*(q%28)-7)%364 by omega] at mod169
    have tab : ∀ i : Fin 28,i.val%2=1 → ((A214791PrimePowers.state 169 ((169*i.val-7)%364)).1+8)%169=0 → i.val=27 := by decide +kernel
    have res : q%28=27 := tab ⟨q%28,Nat.mod_lt _ (by decide)⟩ (by change q%28%2=1;omega) mod169
    have three : q%4=3 := by omega
    have cases:=minus_terminal (c:=169) (by decide) (by decide) qp hqhit
    rcases opts with five|split|inert
    · have bd:=Nat.le_of_dvd (by decide : 0 < 5) five;omega
    · have z:=cases.1 split;rw [←fib_power] at z
      rw [show (power (169-7)).2+8=64776804192*49555652667603397244917 by decide +kernel] at z
      rcases hq.2 _ _ z with small|large
      · change q∣2^(5 : Nat)*3^(4 : Nat)*83*211*1427 at small
        have primePow (x k : Nat) (d:q∣x^k) : q∣x := by
          induction k with
          | zero => exact False.elim (by have :=Nat.dvd_one.mp d;omega)
          | succ k ih =>
            rw [Nat.pow_succ] at d;rcases hq.2 _ _ d with dx|dx
            · exact ih dx
            · exact dx
        have factors : q∣2 ∨ q∣3 ∨ q∣83 ∨ q∣211 ∨ q∣1427 := by
          rcases hq.2 _ _ small with u|v
          · rcases hq.2 _ _ u with u|v
            · rcases hq.2 _ _ u with u|v
              · rcases hq.2 _ _ u with u|v
                · exact Or.inl (primePow 2 5 u)
                · exact Or.inr (Or.inl (primePow 3 4 v))
              · exact Or.inr (Or.inr (Or.inl v))
            · exact Or.inr (Or.inr (Or.inr (Or.inl v)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr v)))
        have bd : q ≤ 1427 := by rcases factors with d|d|d|d|d <;> have :=Nat.le_of_dvd (by decide) d <;> omega
        have only : ∀ i : Fin 1428, i.val%28=27 → (i.val∣2 ∨ i.val∣3 ∨ i.val∣83 ∨ i.val∣211 ∨ i.val∣1427) → i.val=83 ∨ i.val=1427 := by decide +kernel
        have eq:=only ⟨q,by omega⟩ res factors;change q=83 ∨ q=1427 at eq
        rcases eq with h|h <;> subst q
        · exact inert83 split
        · exact inert1427 split
      · exact root_obstruction (x:=14305491317748295309159) hq three (by decide +kernel) large

    · have z:=cases.2 inert;rw [←fib_power] at z
      rw [show (power (169+7)).2+8=2706074082469569338358691163510069165 by decide +kernel] at z
      exact root_obstruction (x:=1047719875027619403942473736537962137) hq three (by decide +kernel) z

end A214791TwicePrime

namespace A214791PrimePowers
private theorem minus_root_constraint (n : Nat) (big : 13 ≤ n) (odd : n%2=1) (hit : n ∣ (pair (n-7)).1+8) :
    let z := ((pair (n-7)).2 : Int)
    (n:Int) ∣ (z-5)*(z+13) := by
  let f := ((pair (n-7)).1 : Int)
  let z := ((pair (n-7)).2 : Int)
  have cass := cassini ((n-7)/2)
  rw [show 2*((n-7)/2)=n-7 by omega] at cass
  change z^(2 : Nat) - f*z - f^(2 : Nat) = 1 at cass
  obtain ⟨u,hu⟩ := hit
  have e : f+8 = (n:Int)*u := by
    change ((pair (n-7)).1 : Int) + (8:Nat) = (n:Int)*(u:Int)
    rw [← Int.natCast_add, ← Int.natCast_mul, hu]
  refine ⟨(u:Int)*(z+f-8),?_⟩
  change (z-5)*(z+13) = _
  calc _ = (f+8)*(z+f-8) := by grind
       _ = _ := by rw [e, Int.mul_assoc]

private theorem minus_power_returns (p e n : Nat) (nz : (p:Int) ≠ 0)
    (prime : ∀ x y : Int, (p:Int) ∣ x*y → (p:Int) ∣ x ∨ (p:Int) ∣ y)
    (away : ¬ (p:Int) ∣ 18) (divides : p^e ∣ n)
    (big : 13 ≤ n) (odd : n%2=1) (hit : n ∣ (pair (n-7)).1+8) :
    Returns (p^e) (n-1) ∨ Returns (p^e) (2*(n-13)) := by
  let z := ((pair (n-7)).2:Int)
  have iq := Int.ofNat_dvd.mpr divides
  have factors := Int.dvd_trans iq (minus_root_constraint n big odd hit)
  have ihit := Int.ofNat_dvd.mpr (Nat.dvd_trans divides hit)
  rw [Int.natCast_add] at ihit
  have roots : (↑(p^e):Int) ∣ z-5 ∨ (↑(p^e):Int) ∣ z+13 := by
    rw [Int.natCast_pow] at factors ⊢
    change (p:Int)^e ∣ (z-5)*(z+13) at factors
    by_cases h : (p:Int) ∣ z-5
    · have h' : ¬ (p:Int) ∣ z+13 := by
        intro hh
        have diff := Int.dvd_sub hh h
        rw [show z+13-(z-5)=18 by omega] at diff
        exact away diff
      rw [Int.mul_comm] at factors
      exact Or.inl (cancel_power _ _ nz prime h' e _ factors)
    · exact Or.inr (cancel_power _ _ nz prime h e _ factors)
  have idx : (n-13)+6=n-7 := by omega
  have res:=phase_returns (p^e) (n-13) (by rw [idx];exact ihit) (by rw [idx];exact roots)
  rwa [show n-13+12=n-1 by omega] at res
theorem minus_unchanged (p e n r : Nat) (hp : 1 < p) (divs : ∀ d,d∣p → d=1 ∨ d=p)
    (ne : ¬(p=2 ∨ p=3 ∨ p=13)) (pd : p∣n) (qd : p^e∣n)
    (big : 13 ≤ n) (odd : n%2=1) (hit : n∣(pair (n-7)).1+8) (base : Returns p r) :
    Returns (p^e) r := by
  obtain ⟨_,away,not13⟩:=prime_conditions p hp ne divs
  have prime:=euclid p divs
  rcases minus_power_returns p e n (Int.natCast_ne_zero_iff_pos.mpr (by omega)) prime away qd big odd hit with plus|neg
  · apply lift_return p e (n-1) r (by omega) prime _ plus base
    intro h
    have d:=Nat.dvd_sub pd (Int.ofNat_dvd.mp h);rw [show n-(n-1)=1 by omega] at d
    have :=Nat.dvd_one.mp d;omega
  · apply lift_return p e (2*(n-13)) r (by omega) prime _ neg base
    intro h
    rw [Int.natCast_mul] at h
    rcases prime _ _ h with h2|h13
    · have p2 : p∣2 := Int.ofNat_dvd.mp h2
      have bd:=Nat.le_of_dvd (by decide : 0 < 2) p2;omega
    · have d:=Nat.dvd_sub pd (Int.ofNat_dvd.mp h13)
      rw [show n-(n-13)=13 by omega] at d
      exact not13 d

end A214791PrimePowers

namespace A214791TwicePrime
theorem minus_no_five {n : Nat} (big : 7 ≤ n) (odd : n%2=1) (hit : n∣fib (n-7)+8) : ¬5∣n := by
  intro d
  have z:=terminal_residue d hit (by decide : 0 < 20) (by decide +kernel)
  have cases : (n-7)%20=8 ∨ (n-7)%20=18 := by omega
  rcases cases with r|r <;> rw [r] at z
  · exact (by decide +kernel : ((A214791PrimePowers.state 5 8).1+8)%5≠0) z
  · exact (by decide +kernel : ((A214791PrimePowers.state 5 18).1+8)%5≠0) z

theorem minus_square_divisor_earlier {p n : Nat} (pr : IsPrimeN p) (away : p≠3 ∧ p≠13)
    (start : 8 ≤ n) (odd : n%2=1) (square : p^(2 : Nat)∣n) (hit : n∣fib (n-7)+8) :
    ∃ i,0 < i ∧ i < n-7 ∧ n∣fib i+8 := by
  have nz : 0 < n := by omega
  have p2 : p∣p^(2 : Nat) := ⟨p,by rw [Nat.pow_succ,Nat.pow_one]⟩
  have pd:=Nat.dvd_trans p2 square
  have no2 : ¬2∣n := by omega
  have oddp : ¬2∣p := fun d=>no2 (Nat.dvd_trans d pd)
  have large : 4 < p := by have:=pr.1;omega
  have nf:=minus_no_five (by omega) odd hit
  have p5 : p≠5 := fun e=>nf (e ▸ pd)
  have six : 6 ≤ p := by omega
  have mr:=Nat.le_of_dvd nz square
  have ge:=Nat.mul_le_mul six six
  rw [Nat.pow_succ,Nat.pow_one] at mr
  have big13 : 13 ≤ n := by omega
  obtain ⟨e,m,eq,nd⟩:=peel pr.1 n nz
  have e2 : 2 ≤ e := by
    cases e with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at eq;exact False.elim (nd (eq ▸ pd))
    | succ e =>
      cases e with
      | zero =>
        rw [Nat.pow_one] at eq
        rw [eq,show p^(2 : Nat)=p*p by rw [Nat.pow_succ,Nat.pow_one]] at square
        exact False.elim (nd (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < p) square))
      | succ e => omega
  have md : m∣n := ⟨p^e,eq.trans (Nat.mul_comm _ _)⟩
  have qd : p^e∣n := ⟨m,eq⟩
  have pm : 0 < m := by by_cases z:m=0 <;> simp_all <;> omega
  obtain ⟨u,pu,bu,ru⟩:=base_period pr oddp
  obtain ⟨v,pv,bv,rv⟩:=all_periods m pm (fun d=>no2 (Nat.dvd_trans d md))
  have hit' : n∣(A214791PrimePowers.pair (n-7)).1+8 := by simpa only [pair_ident,fib_power] using hit
  have kept:=A214791PrimePowers.minus_unchanged p e n (4*u) pr.1 pr.2 (by omega) pd qd big13 odd hit' (to_pair_return ru)
  have lift:=from_pair_return (by omega) kept
  have a:=ret_multiple lift v
  have b:=ret_multiple rv u
  rw [Nat.mul_assoc] at a
  rw [show 4*v*u=4*(u*v) by grobner] at b
  have r : ReturnsN n (4*(u*v)) := eq ▸ coprime_ret ((cp_of_prime pr nd).pow_left e) a b
  have pbound : 4*p+8 ≤ p^e := by
    have lhs:=Nat.mul_le_mul_right p six
    have rhs:=Nat.pow_le_pow_right (n:=p) (by omega) e2
    rw [Nat.pow_succ p 1,Nat.pow_one] at rhs;omega
  have b1:=Nat.mul_le_mul (Nat.mul_le_mul_left 4 bu) bv
  have b2:=Nat.mul_le_mul_right m pbound
  have me : (4*p+8)*m=4*p*m+8*m := by grobner
  have order : 4*(u*v) < n-7 := by rw [←Nat.mul_assoc,eq];omega
  have big : 8 < n := by omega
  letI : NeZero n := ⟨by omega⟩
  let T:=4*(u*v)
  have pos : 0 < T := Nat.mul_pos (by decide) (Nat.mul_pos pu pv)
  have z:=residue_transfer hit (congrArg Prod.snd (index_mod (phase_of_ret r) (n-7)))
  have gt : 0 < (n-7)%T := by
    by_cases zero : (n-7)%T=0
    · change n∣fib ((n-7)%T)+8 at z
      rw [zero,show fib 0=0 from rfl,Nat.zero_add] at z
      have :=Nat.le_of_dvd (by decide : 0 < 8) z;omega
    · omega
  exact ⟨(n-7)%T,gt,Nat.lt_trans (Nat.mod_lt _ pos) order,z⟩

end A214791TwicePrime

namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

private def opposite {q : Nat} (z : Fin q × Fin q) := (-z.1,-z.2)

private theorem minus_phase_at_n {q n : Nat} [NeZero q] (pr : PrimeFactor q) (big : 7 ≤ n)
    (odd : n%2=1) (hit : q∣fib (n-7)+8) :
    phase q n=phase q 1 ∨ phase q n=opposite (phase q 13) := by
  let t:=n-7;let a:=(phase q t).1;let b:=(phase q t).2
  have ev : t%2=0 := by dsimp only [t];omega
  have det:=positive_det q (t/2);rw [show 2*(t/2)=t by omega] at det
  change a^(2 : Nat)+a*b-b^(2 : Nat)=1 at det
  have z:=cast_zero hit;rw [natCast_add,←fib_power] at z
  change b+8=0 at z
  have hb : b= -8 := by grobner
  have poly : (a-13)*(a+5)=0 := by grobner
  have idx : n=t+7 := by dsimp only [t];omega
  rw [idx,ph_add,show phase q 7=(8,13) from rfl,show phase q 1=(0,1) from rfl,
    show phase q 13=(144,233) from rfl]
  change (a*8+b*13,a*13+b*8+b*13)=(0,1) ∨ (a*8+b*13,a*13+b*8+b*13)=(-144,-233)
  rcases zero_product pr _ _ poly with pos|neg
  · have ha : a=13 := by grobner
    rw [ha,hb];left;apply Prod.ext <;> dsimp <;> grobner
  · have ha : a= -5 := by grobner
    rw [ha,hb];right;apply Prod.ext <;> dsimp <;> grobner

private theorem half_inert {q : Nat} [NeZero q] (r : phase q q=(1,-1)) :
    phase q (q+1)=(-1,0) := by
  rw [ph_add,r,show phase q 1=(0,1) from rfl]
  apply Prod.ext <;> dsimp only [mul] <;> grobner

private theorem minus_inert_short {p q : Nat} [NeZero q] (lt : p < q) (lo : 11 < q)
    (ro : p%2=1) (qi : phase q q=(1,-1))
    (choice : phase q (p*q)=phase q 1 ∨ phase q (p*q)=opposite (phase q 13)) :
    ∃ S,0 < S ∧ S < 2*(q+1) ∧ phase q S=(1,0) := by
  have idx : p*q+p=2*(q+1)*(p/2)+(q+1) := by
    have pp : 2*(p/2)+1=p := by omega
    grobner
  have mix:=ph_add q (p*q) p
  rw [idx,period (inert_period qi),half_inert qi] at mix
  rcases choice with h|h
  · rw [h,←ph_add] at mix
    refine ⟨q-p,by omega,by omega,?_⟩
    apply cancel_prefix q (p+1) (q-p) 0
    rw [show (p+1)+(q-p)=q+1 by omega,Nat.add_zero,half_inert qi,←Nat.add_comm 1 p]
    exact mix
  · rw [h] at mix
    refine ⟨13+p,by omega,by omega,?_⟩
    rw [ph_add]
    have f:=congrArg Prod.fst mix;have g:=congrArg Prod.snd mix
    apply Prod.ext <;> dsimp only [mul,opposite] at f g ⊢ <;> grobner

private theorem negate_odd {q p t : Nat} [NeZero q] (rel : phase q p=opposite (phase q t)) (j : Nat) :
    phase q (p*(2*j+1))=opposite (phase q (t*(2*j+1))) := by
  have double : phase q (2*p)=phase q (2*t) := by
    rw [show 2*p=p+p by omega,show 2*t=t+t by omega,ph_add q p p,ph_add q t t,rel]
    apply Prod.ext <;> dsimp only [mul,opposite] <;> grobner
  induction j with
  | zero => simpa using rel
  | succ j ih =>
    rw [show p*(2*(j+1)+1)=p*(2*j+1)+2*p by grobner,
      show t*(2*(j+1)+1)=t*(2*j+1)+2*t by grobner,ph_add q (p*(2*j+1)) (2*p),
      ph_add q (t*(2*j+1)) (2*t),ih,double]
    apply Prod.ext <;> dsimp only [mul,opposite] <;> grobner

private theorem quarter_split {p q : Nat} [NeZero q] (oddp : p%2=1) (oddq : q%2=1) (qq : 2 < q)
    (qs : phase q q=(0,1)) (rel : phase q p=opposite (phase q 13)) : (q-1)%4=0 := by
  let h:=(q-1)/2
  have full : 2*h=q-1 := by dsimp only [h];omega
  have periodq:=split_period (by omega) qs
  by_cases ev : h%2=0
  · omega
  have ho : h=2*(h/2)+1 := by omega
  have c:=negate_odd rel (h/2)
  rw [←ho] at c
  have reduce (a : Nat) (oa : a%2=1) : phase q (a*h)=phase q h := by
    have s : (q-1)*(a/2)+h=a*h := by
      have e : 2*(a/2)+1=a := by omega
      grobner
    rw [←s];exact period periodq _ _
  rw [reduce p oddp,reduce 13 (by decide)] at c
  have sq:=ph_add q h h
  rw [show h+h=q-1 by omega,periodq] at sq
  have rel2 : mul (phase q h) (phase q h)=opposite (mul (phase q h) (phase q h)) := by
    calc
      mul (phase q h) (phase q h) = mul (opposite (phase q h)) (phase q h) := congrArg (fun z=>mul z (phase q h)) c
      _ = opposite (mul (phase q h) (phase q h)) := by apply Prod.ext <;> dsimp only [mul,opposite] <;> grobner
  rw [←sq] at rel2
  have x:=congrArg Prod.fst rel2;change (1:Fin q)= -1 at x
  have two : (2:Fin q)=0 := by grobner
  have b:=Nat.le_of_dvd (by decide : 0 < 2) (divides_cast (p:=q) 2 two)
  omega

private theorem minus_shortened {p q S B : Nat} [NeZero p] [NeZero q] (big : 55 < p*q)
    (pp : 2 < p) (qq : 2 < q) (qo : q%2=1) (cp : p.Coprime q)
    (bp : 0 < B) (be : B%2=0) (boundB : B ≤ p+1) (pr : ReturnsN p (2*B)) (qr : phase q q=(1,-1))
    (sp : 0 < S) (short : S < 2*(q+1)) (sr : phase q S=(1,0))
    (hit : p*q∣fib (p*q-7)+8) : ∃ i,0 < i ∧ i < p*q-7 ∧ p*q∣fib i+8 := by
  obtain ⟨d,dp,dr,minimal⟩:=ord_min S sp sr
  have ds:=minimal S sp sr
  obtain ⟨k,eq⟩:=ord_divides dp dr minimal (inert_period qr)
  have half : phase q (q+1)=(-1,0) := by
    rw [ph_add,qr,show phase q 1=(0,1) from rfl]
    apply Prod.ext <;> dsimp [mul] <;> grobner
  have nodiv : ¬ d∣q+1 := by
    rintro ⟨l,hl⟩
    have pos := period dr l 0
    rw [Nat.add_zero,← hl,half] at pos
    have imposs := congrArg Prod.fst pos
    change -(1:Fin q)=1 at imposs
    have z : (2:Fin q)=0 := by grobner
    have b:=Nat.le_of_dvd (by decide : 0 < 2) (divides_cast 2 z)
    omega
  have ko : k%2=1 := by
    by_cases ev:k%2=0
    · have ks : k=2*(k/2) := by omega
      apply False.elim;apply nodiv;refine ⟨k/2,?_⟩
      have doubled : 2*(q+1)=2*(d*(k/2)) := by rw [eq,ks];grobner
      omega
    · omega
  have kbig : 3 ≤ k := by
    by_cases one:k=1
    · rw [one,Nat.mul_one] at eq;omega
    · omega
  have mod4 : d%4=0 := by
    have j : (2*(q+1))%4=0 := by omega
    rw [eq,Nat.mul_mod] at j
    have ko' : k%4%2=1 := by omega
    have tab : ∀ i j : Fin 4, j.val%2=1 → (i.val*j.val)%4=0 → i.val=0 := by decide +kernel
    exact tab ⟨d%4,Nat.mod_lt _ (by decide)⟩ ⟨k%4,Nat.mod_lt _ (by decide)⟩ ko' j
  let P := (B/2)*d
  have rp : ReturnsN p P := by
    have pe : B=2*(B/2) := by omega
    have de : d=4*(d/4) := by omega
    have e : P=2*B*(d/4) := by dsimp only [P];grobner
    rw [e];exact ret_multiple pr _
  have rq : ReturnsN q P := by
    dsimp only [P];rw [Nat.mul_comm];exact ret_multiple (ret_of_phase (by omega) dr) _
  have triple : 3*d ≤ 2*(q+1) := by
    rw [eq,Nat.mul_comm d k];exact Nat.mul_le_mul_right _ kbig
  have bound:=Nat.mul_le_mul_left (B/2) triple
  have pe : 2*(B/2)=B := by omega
  have b : 3*P ≤ B*(q+1) := by
    dsimp only [P];conv => rhs;rw [←pe]
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using bound
  have fullbound := Nat.le_trans b (Nat.mul_le_mul_right (q+1) boundB)
  have pq:=Nat.mul_le_mul_left p (show 3 ≤ q by omega)
  have qq':=Nat.mul_le_mul_right q (show 3 ≤ p by omega)
  have exp : (p+1)*(q+1)=p*q+p+q+1 := by grobner
  exact early (by omega) (Nat.mul_pos (by omega) dp) (by omega) (coprime_ret cp rp rq) hit

/-- No product of two different odd primes first hits −8 at index pq−7. -/
theorem minus_semiprime_earlier {p q : Nat} (lt : p < q) (hp : IsPrimeN p) (hq : IsPrimeN q)
    (po : p%2=1) (qo : q%2=1) (hit : p*q∣fib (p*q-7)+8) :
    ∃ i,0 < i ∧ i < p*q-7 ∧ p*q∣fib i+8 := by
  have pp:=hp.1;have qq:=hq.1
  letI : NeZero p:=⟨by omega⟩;letI : NeZero q:=⟨by omega⟩
  have cop:=cp_of_prime hp (show ¬p∣q from fun d=>by rcases hq.2 p d with e|e <;> omega)
  have bd:=Nat.mul_le_mul (show 3 ≤ p by omega) (show 3 ≤ q by omega)
  have odd : (p*q)%2=1 := by rw [Nat.mul_mod,po,qo]
  have nf:=minus_no_five (by omega) odd hit
  have five (u : Nat) (pr : IsPrimeN u) (d:u∣p*q) : ¬u∣5 := by
    intro fd;have bound:=Nat.le_of_dvd (by decide : 0 < 5) fd
    have tab : ∀ i : Fin 6,1 < i.val → i.val∣5 → i.val=5 := by decide +kernel
    exact nf ((tab ⟨u,by omega⟩ pr.1 fd) ▸ d)
  have dp:=Nat.dvd_mul_right p q;have dq:=Nat.dvd_mul_left q p
  by_cases small:p*q ≤ 55
  · have tab : ∀ n : Fin 56, ∀ i j : Fin 19,2 < i.val → i.val < j.val → i.val%2=1 → j.val%2=1 →
        n.val=i.val*j.val → n.val∣(power (n.val-7)).2+8 →
        ∃ k : Fin 50,0 < k.val ∧ k.val < n.val-7 ∧ n.val∣(power k.val).2+8 := by decide +kernel
    have qbound:=Nat.mul_le_mul_right q (show 3 ≤ p by omega)
    obtain ⟨k,pk,bk,dk⟩:=tab ⟨p*q,by omega⟩ ⟨p,by omega⟩ ⟨q,by omega⟩ (show 2 < p by omega)
      lt po qo rfl (by simpa only [fib_power] using hit)
    exact ⟨k.val,pk,bk,by simpa only [fib_power] using dk⟩
  have big : 55 < p*q := by omega
  have phases:=minus_phase_at_n (euclid hq) (by omega) odd (Nat.dvd_trans dq hit)
  have qlo : 11 < q := by
    by_cases smallq:q ≤ 11
    · have tab : ∀ i j : Fin 12, i.val < j.val → i.val%2=1 → j.val%2=1 →
          i.val*j.val > 55 → i.val*j.val∣(power (i.val*j.val-7)).2+8 → False := by decide +kernel
      exact False.elim (tab ⟨p,by omega⟩ ⟨q,by omega⟩ lt po qo big (by simpa only [fib_power] using hit))
    · omega
  rcases roots (euclid hq) with div|qs|qi
  · exact False.elim (five q hq dq div)
  · have z : phase q (p*q)=phase q p := by
      have idx : p*q=(q-1)*p+p := by
        have h : q-1+1=q := by omega
        grobner
      rw [idx,period (split_period qq qs)]
    rw [z] at phases
    rcases roots (euclid hp) with div|ps|pi
    · exact False.elim (five p hp dp div)
    · let T:=(p-1)*(q-1)
      have a : ReturnsN p T := ret_multiple (ret_of_phase pp (split_period pp ps)) _
      have b : ReturnsN q T := by dsimp only [T];rw [Nat.mul_comm];exact ret_multiple (ret_of_phase qq (split_period qq qs)) _
      have pe:p-1+1=p := by omega
      have qe:q-1+1=q := by omega
      have e : T+p+q=p*q+1 := by dsimp only [T];grobner
      exact early (by omega) (Nat.mul_pos (by omega) (by omega)) (by change T < p*q-7;omega) (coprime_ret cop a b) hit
    · rcases phases with one|neg
      · have r : phase q (p-1)=(1,0) := by
          apply cancel_prefix q 1 (p-1) 0
          rw [show 1+(p-1)=p by omega];exact one
        let T:=(p+1)*(p-1)
        have ev : p-1=2*((p-1)/2) := by omega
        have a : ReturnsN p T := by
          rw [show T=2*(p+1)*((p-1)/2) by dsimp only [T];grobner]
          exact ret_multiple (ret_of_phase pp (inert_period pi)) _
        have b : ReturnsN q T := by dsimp only [T];rw [Nat.mul_comm];exact ret_multiple (ret_of_phase qq r) _
        have minq : p+2 ≤ q := by omega
        have lo :=Nat.mul_le_mul_left p minq
        have e : T+1=p*p := by
          dsimp only [T]
          have pe : p-1+1=p := by omega
          grobner
        have exp : p*(p+2)=p*p+2*p := by grobner
        have lr : T < p*q-7 := by
          by_cases sm:p=3
          · rw [sm] at e;omega
          · omega
        exact early (by omega) (Nat.mul_pos (by omega) (by omega)) lr (coprime_ret cop a b) hit
      · have div4:=quarter_split po qo (by omega) qs neg
        let v:=(q-1)/4
        have ve : 4*v=q-1 := by dsimp only [v];omega
        let T:=2*(p+1)*v
        have a : ReturnsN p T := ret_multiple (ret_of_phase pp (inert_period pi)) v
        have b : ReturnsN q T := by
          have pe : p+1=2*((p+1)/2) := by omega
          rw [show T=(q-1)*((p+1)/2) by dsimp only [T];grobner]
          exact ret_multiple (ret_of_phase qq (split_period qq qs)) _
        have qe:q-1+1=q := by omega
        have exp : 2*T+p+1=p*q+q := by dsimp only [T];grobner
        have lo:=Nat.mul_le_mul_right q (show 3 ≤ p by omega)
        exact early (by omega) (Nat.mul_pos (by omega) (by omega)) (by change T < p*q-7;omega) (coprime_ret cop a b) hit
  · obtain ⟨S,sp,sh,sr⟩:=minus_inert_short lt qlo po qi phases
    rcases roots (euclid hp) with div|ps|pi
    · exact False.elim (five p hp dp div)
    · have ret : ReturnsN p (2*(p-1)) := by
        rw [Nat.mul_comm 2 (p-1)]
        exact ret_multiple (ret_of_phase pp (split_period pp ps)) 2
      exact minus_shortened big (by omega) (by omega) qo cop (B:=p-1) (by omega) (by omega) (by omega)
        ret qi sp sh sr hit
    · exact minus_shortened big (by omega) (by omega) qo cop (B:=p+1) (by omega) (by omega) (by omega)
        (ret_of_phase pp (inert_period pi)) qi sp sh sr hit
end A214791TwicePrime

namespace A214791TwicePrime

theorem minus_cube_free (n : Nat) (start : 8 ≤ n) (odd : n%2=1) (f : firstHit n (n-7)) :
    ∀ p, IsPrimeN p → ¬p^(3 : Nat)∣n := by
  intro p pr d
  have obs:=cubic_obstruction odd (Or.inr ⟨by omega,rfl⟩) f.2.1
  by_cases h:p=3
  · subst p;exact obs.1 d
  by_cases k:p=13
  · subst p;exact obs.2 d
  obtain ⟨i,pos,lt,hit⟩:=minus_square_divisor_earlier pr ⟨h,k⟩ start odd
    (Nat.dvd_trans (power_factor (i:=2) (j:=3) (by decide)) d) f.2.1
  exact f.2.2 i pos lt hit

private theorem minus_pure_term (p e : Nat) (pr : IsPrimeN p) (start : 8 ≤ p^e) (odd : p^e%2=1)
    (f : firstHit (p^e) (p^e-7)) : IsPrimeN (p^e) := by
  have c:=minus_cube_free _ start odd f p pr
  by_cases high:3 ≤ e
  · exact False.elim (c (power_factor high))
  have cases : e=0 ∨ e=1 ∨ e=2 := by omega
  rcases cases with e|e|e <;> subst e
  · simp only [Nat.pow_zero] at start;omega
  · simpa using pr
  · by_cases three:p=3
    · subst p;exact False.elim (f.2.2 1 (by decide) (by decide) (by decide))
    by_cases thirt:p=13
    · subst p;exact False.elim ((by rw [←fib_power];decide +kernel : ¬13^(2 : Nat)∣fib (13^(2 : Nat)-7)+8) f.2.1)
    obtain ⟨i,pos,lt,hit⟩:=minus_square_divisor_earlier pr ⟨three,thirt⟩ start odd (Nat.dvd_refl _) f.2.1
    exact False.elim (f.2.2 i pos lt hit)

set_option maxRecDepth 10000 in
/-- On the odd branch the first positive Fibonacci hit at n−7 forces n to be prime. -/
theorem minus_first_implies_prime (n : Nat) (start : 8 ≤ n) (odd : n%2=1) (first : firstHit n (n-7)) : IsPrimeN n := by
  obtain ⟨a,p,q,b,c,hp,hq,eq⟩:=odd_first_hit_shape n odd (Or.inr first)
  have notfive:=minus_no_five (by omega) odd first.2.1
  cases a with
  | succ a =>
    exact False.elim (notfive (Nat.dvd_trans (show 5∣5^(a+1) from ⟨5^a,by rw [Nat.pow_succ,Nat.mul_comm]⟩)
      (show 5^(a+1)∣n from ⟨p^b*q^c,eq⟩)))
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at eq
    have primes := divisor_prime hp
    have primeq := divisor_prime hq
    by_cases same : p=q
    · subst q;rw [←Nat.pow_add] at eq;subst n;exact minus_pure_term p _ primes start odd first
    cases b with
    | zero =>
      simp only [Nat.pow_zero,Nat.one_mul] at eq
      subst n;exact minus_pure_term q _ primeq start odd first
    | succ b =>
      cases c with
      | zero =>
        simp only [Nat.pow_zero,Nat.mul_one] at eq
        subst n;exact minus_pure_term p _ primes start odd first
      | succ c =>
        have pb : p^(b+1)∣n := ⟨q^(c+1),eq⟩
        have qc : q^(c+1)∣n := ⟨p^(b+1),eq.trans (Nat.mul_comm _ _)⟩
        have pp : p∣n := Nat.dvd_trans (by simpa using power_factor (p:=p) (i:=1) (j:=b+1) (by omega)) pb
        have qq : q∣n := Nat.dvd_trans (by simpa using power_factor (p:=q) (i:=1) (j:=c+1) (by omega)) qc
        have oddbase (x : Nat) (d : x∣n) : x%2=1 := by
          by_cases ev:x%2=0
          · have bad:=Nat.dvd_trans (Nat.dvd_of_mod_eq_zero ev) d;omega
          · omega
        have po:=oddbase p pp;have qo:=oddbase q qq
        have cubes:=minus_cube_free n start odd first
        have small (r j : Nat) (pr : IsPrimeN r) (d : r^(j+1)∣n) : j=0 ∨ j=1 := by
          by_cases big : 3 ≤ j+1
          · exact False.elim (cubes r pr (Nat.dvd_trans (power_factor big) d))
          · omega
        have exception (r : Nat) (pr : IsPrimeN r) (d : r^(2 : Nat)∣n) : r=3 ∨ r=13 := by
          by_cases three:r=3
          · exact Or.inl three
          by_cases thirteen:r=13
          · exact Or.inr thirteen
          obtain ⟨i,pos,lt,h⟩:=minus_square_divisor_earlier pr ⟨three,thirteen⟩ start odd d first.2.1
          exact False.elim (first.2.2 i pos lt h)
        rcases small p b primes pb with u|u <;> rcases small q c primeq qc with v|v <;> subst b <;> subst c
        · have finaleq : n=p*q := by simpa using eq
          clear eq;subst n
          by_cases lt : p < q
          · obtain ⟨i,pos,l,h⟩:=minus_semiprime_earlier lt primes primeq po qo first.2.1
            exact False.elim (first.2.2 i pos l h)
          · rw [Nat.mul_comm p q] at first
            obtain ⟨i,pos,l,h⟩:=minus_semiprime_earlier (p:=q) (q:=p) (by omega) primeq primes qo po first.2.1
            exact False.elim (first.2.2 i pos l h)
        · have finaleq : n=q^(2 : Nat)*p := by simpa using eq.trans (Nat.mul_comm _ _)
          clear eq;subst n
          exact False.elim (minus_square_cofactor (exception q primeq qc) hp po first.2.1)
        · have finaleq : n=p^(2 : Nat)*q := by simpa using eq
          clear eq;subst n
          exact False.elim (minus_square_cofactor (exception p primes pb) hq qo first.2.1)
        · have x:=exception p primes pb;have y:=exception q primeq qc
          rcases x with x|x <;> rcases y with y|y <;> subst p <;> subst q
          · exact False.elim (same rfl)
          · subst n;exact False.elim ((by rw [←fib_power];decide +kernel : ¬3^(2 : Nat)*13^(2 : Nat)∣fib (3^(2 : Nat)*13^(2 : Nat)-7)+8) first.2.1)
          · subst n;exact False.elim ((by rw [←fib_power];decide +kernel : ¬13^(2 : Nat)*3^(2 : Nat)∣fib (13^(2 : Nat)*3^(2 : Nat)-7)+8) first.2.1)
          · exact False.elim (same rfl)

end A214791TwicePrime

private theorem agreesWithNatFib (n : Nat) : A214791TwicePrime.fib n=Nat.fib n := by
  match n with
  | 0 => exact Nat.fib_zero.symm
  | 1 => exact Nat.fib_one.symm
  | k+2 =>
    change A214791TwicePrime.fib k+A214791TwicePrime.fib (k+1)=Nat.fib (k+2)
    rw [agreesWithNatFib k,agreesWithNatFib (k+1)]
    exact Nat.fib_add_two.symm


private theorem least_iff_first (n k : ℕ) :
    IsLeast (OMA.S_oeis_a214792.K n) k ↔ 2 ≤ k ∧ A214791TwicePrime.firstHit n (k-1) := by
  constructor
  · rintro ⟨⟨lo,hit⟩,minimal⟩
    refine ⟨lo,by omega,by simpa only [agreesWithNatFib] using hit,?_⟩
    intro i pos lt hi
    have mem : i+1 ∈ OMA.S_oeis_a214792.K n := by
      refine ⟨by omega,?_⟩
      simpa only [Nat.add_sub_cancel,agreesWithNatFib] using hi
    have bd := minimal mem
    omega
  · rintro ⟨lo,_,hit,first⟩
    refine ⟨⟨lo,by simpa only [agreesWithNatFib] using hit⟩,?_⟩
    intro j hj
    obtain ⟨start,divides⟩ := hj
    by_contra! before
    apply first (j-1) (by omega) (by omega)
    simpa only [agreesWithNatFib] using divides

private theorem only_candidates (n : ℕ) (member : OMA.S_oeis_a214792.InSeq n)
    (nonprime : ¬n.Prime) : n=10 ∨ n=26 := by
  obtain ⟨_,side⟩:=member
  rcases side with minus|plus
  · obtain ⟨lo,first⟩:=(least_iff_first n (n-6)).mp minus
    rw [show n-6-1=n-7 by omega] at first
    by_cases even:n%2=0
    · exact Or.inl ((A214791TwicePrime.minus_even_iff n (by omega) even).mp first)
    · exact False.elim (nonprime (Nat.prime_def.mpr (A214791TwicePrime.minus_first_implies_prime n (by omega) (by omega) first)))
  · obtain ⟨_,first⟩:=(least_iff_first n (n+8)).mp plus
    rw [show n+8-1=n+7 by omega] at first
    by_cases even:n%2=0
    · exact Or.inr ((A214791TwicePrime.plus_even_iff n even).mp first)
    · exact False.elim (nonprime (Nat.prime_def.mpr (A214791TwicePrime.odd_first_implies_prime n (by omega) first)))

/-- Both exceptions occur: the first indices j with n dividing F_j+8
are j=3 for 10 and j=33 for 26. All other members are prime. -/
theorem A214792Classification.nonprime_iff (n : ℕ) :
    (OMA.S_oeis_a214792.InSeq n ∧ ¬ n.Prime) ↔ n=10 ∨ n=26 := by
  constructor
  · exact fun h => only_candidates n h.1 h.2
  · rintro (rfl|rfl)
    · refine ⟨⟨by decide,Or.inl ((least_iff_first 10 (10-6)).mpr ⟨by decide,?_⟩)⟩,by decide⟩
      exact (A214791TwicePrime.minus_even_iff 10 (by decide) (by decide)).mpr rfl
    · refine ⟨⟨by decide,Or.inr ((least_iff_first 26 (26+8)).mpr ⟨by decide,?_⟩)⟩,by decide⟩
      exact (A214791TwicePrime.plus_even_iff 26 (by decide)).mpr rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a214792.main := by
  intro n member nonprime
  exact (A214792Classification.nonprime_iff n).mp ⟨member,nonprime⟩
