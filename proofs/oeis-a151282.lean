import OMAStatements.S_oeis_a151282

open OMA.S_oeis_a151282 Finset
open scoped BigOperators
/-- A height offset turns the quadrant constraint into a one-dimensional prefix constraint. -/
private def Good {n} (h : ℤ) (w : Fin n → Fin 4) := ∀ j ≤ n, 0 ≤ h+(pos w j).1
private noncomputable def mass (n : ℕ) (h : ℤ) : ℤ := by
  classical
  exact ∑ w : Fin n → Fin 4, if Good h w then 1 else 0
private theorem dominated {n} (w : Fin n → Fin 4) (m : ℕ) : (pos w m).1 ≤ (pos w m).2 := by
  simp only [pos,Prod.fst_sum,Prod.snd_sum]
  apply sum_le_sum
  intro i _
  split_ifs
  · generalize w i = t
    fin_cases t <;> decide
  · rfl
private theorem at_zero (n : ℕ) : mass n 0 = a n := by
  classical
  rw [mass,a,natCast_card_filter]
  apply sum_congr rfl
  intro w _
  congr 1
  apply propext
  constructor
  · intro h m hm
    have x : 0 ≤ (pos w m).1 := by simpa using h m hm
    exact ⟨x,x.trans (dominated w m)⟩
  · intro h m hm
    simpa using (h m hm).1
private theorem cons_pos {n} (d : Fin 4) (w : Fin n → Fin 4) (j : ℕ) :
    pos (Fin.cons d w) (j+1)=step d+pos w j := by
  simp [pos,Fin.sum_univ_succ]
private theorem good_cons {n} (d : Fin 4) (w : Fin n → Fin 4) (h : ℤ) (hp : 0≤h) :
    Good h (Fin.cons d w) ↔ Good (h+(step d).1) w := by
  constructor
  · intro g j hj
    have e := g (j+1) (by omega)
    simpa [cons_pos,add_assoc] using e
  · intro g j hj
    cases j with
    | zero => simpa [pos] using hp
    | succ j => simpa [cons_pos,add_assoc] using g j (by omega)
private theorem step_mass (n h : ℕ) :
    mass (n+1) h = 2*mass n ((h:ℤ)-1)+mass n h+mass n ((h:ℤ)+1) := by
  classical
  unfold mass
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 4)).sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [Fin.consEquiv,Equiv.coe_fn_mk,good_cons _ _ _ (Int.natCast_nonneg h)]
  change (∑ d : Fin 4, mass n ((h:ℤ)+(step d).1)) = 2*mass n ((h:ℤ)-1)+mass n h+mass n ((h:ℤ)+1)
  rw [Fin.sum_univ_four]
  simp [step,sub_eq_add_neg]
  ring
private theorem negative_mass (n : ℕ) : mass n (-1)=0 := by
  classical
  apply sum_eq_zero
  intro w _
  have bad : ¬ Good (-1) w := by
    intro g
    have z := g 0 (Nat.zero_le _)
    simp [pos] at z
  simp [bad]
private theorem mass_base (h : ℤ) (hp : 0 ≤ h) : mass 0 h = 1 := by
  classical
  simp [mass,Good,pos,hp]

/-- The first-step operator. At height zero the two downward moves are forbidden. -/
private def T (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0+f 1
  | h+1 => 2*f h+f (h+1)+f (h+2)
/-- This difference operator vanishes at the boundary. Its commutator with T
    produces the quadratic polynomial in T in the excursion recurrence. -/
private def B (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | h+1 => 2*((h:ℤ)+3)*f h-((h:ℤ)+1)*f (h+2)
private theorem walk_commutator (f : ℕ → ℤ) (h : ℕ) :
    B (T f) h = T (B f) h + T (T f) h - 2*T f h-7*f h := by
  match h with
  | 0 => simp [B,T]; ring
  | 1 => simp [B,T]; ring
  | k+2 => simp [B,T,Nat.cast_add]; ring
private theorem evolve (n h : ℕ) : mass (n+1) h = T (fun j => mass n j) h := by
  rw [step_mass]
  cases h with
  | zero => simp [T,negative_mass]
  | succ h => simp [T,Nat.cast_succ]
/-- The deficit in four-way extensions, supported initially at the boundary. -/
private noncomputable def flux (n h : ℕ) : ℤ := 4*mass n h-mass (n+1) h
private theorem flux_succ (n : ℕ) : flux (n+1) = T (flux n) := by
  funext h
  change 4*mass (n+1) h - mass ((n+1)+1) h = _
  rw [evolve n h,evolve (n+1) h]
  cases h <;> simp [T,flux] <;> ring
private theorem flux_zero (h : ℕ) : flux 0 h = if h=0 then 2 else 0 := by
  unfold flux
  rw [evolve]
  cases h <;> simp (disch := positivity) [T,mass_base] <;> norm_num
private theorem transfer_lin (f g k : ℕ → ℤ) (a b c : ℤ) (h : ℕ) :
    T (fun i => a*f i-b*g i-c*k i) h = a*T f h-b*T g h-c*T k h := by
  cases h <;> simp [T] <;> ring
private theorem ladder (n : ℕ) (h : ℕ) :
    ((n:ℤ)+4)*flux (n+2) h-(2*(n:ℤ)+5)*flux (n+1) h-7*((n:ℤ)+1)*flux n h =
      B (flux (n+1)) h := by
  induction n generalizing h with
  | zero =>
    rw [flux_succ 1,flux_succ 0]
    match h with
    | 0 => norm_num [T,B,flux_zero]
    | 1 => norm_num [T,B,flux_zero]
    | 2 => norm_num [T,B,flux_zero]
    | j+3 => simp [T,B,flux_zero]
  | succ n ih =>
    have eq : (fun i => ((n:ℤ)+4)*flux (n+2) i-(2*(n:ℤ)+5)*flux (n+1) i-7*((n:ℤ)+1)*flux n i) =
        B (flux (n+1)) := funext ih
    have x := congrArg (fun f => T f h) eq
    change T _ h = T (B (flux (n+1))) h at x
    rw [transfer_lin,←flux_succ,←flux_succ,←flux_succ] at x
    have y := walk_commutator (flux (n+1)) h
    simp only [←flux_succ] at y
    push_cast
    linear_combination x - y
theorem OMA.solution : type_of% @OMA.S_oeis_a151282.main := by
  intro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e := ladder m 0
  simp only [B,flux,Nat.cast_zero,at_zero] at e
  simp only [Nat.add_sub_cancel,show ∀ t : ℕ, t+3-2=t+1 by omega,
    show ∀ t : ℕ, t+3-1=t+2 by omega]
  push_cast
  linear_combination -e
