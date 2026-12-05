import OMAStatements.S_oeis_a157129

open OMA.S_oeis_a157129

namespace KolProof

private abbrev S := letter shallit 0
private abbrev D := letter dekking 0

private theorem block {q : ℕ} (f : Fin q → Fin 3 → Fin q) (a : Fin q)
    (ha : f a 0 = a) (k : ℕ) (i : Fin 3) :
    letter f a (3*k+i.val) = f (letter f a k) i := by
  by_cases h : 3*k+i.val = 0
  · have hk : k = 0 := by omega
    have hi : i = 0 := Fin.ext (by change i.val = 0; omega)
    subst k; subst i; simpa [letter] using ha.symm
  · rw [letter.eq_def, if_neg h]
    congr 1
    · congr 1; omega
    · apply Fin.ext; simp

private abbrev State := Fin 8 × Fin 8 × Fin 5 × Fin 5 × Fin 2
private def state (k : ℕ) : State := (S (2*k), S (2*k+1), D k, D (k+1), ⟨k%2, by omega⟩)

-- Two adjacent Shallit letters, two adjacent Dekking letters, and index parity.
private def good : List State :=
  [(0,1,0,1,0), (2,3,1,2,1), (0,1,2,3,0), (4,5,3,4,1), (6,7,4,1,0), (2,3,1,0,1)]

private def advance (s : State) (i : Fin 3) : State :=
  let (a,b,c,d,p) := s
  let pair := ![(shallit a 0,shallit a 1), (shallit a 2,shallit b 0),
                (shallit b 1,shallit b 2)] i
  (pair.1,pair.2,dekking c i, ![dekking c 1,dekking c 2,dekking d 0] i,
    ⟨(p.val+i.val)%2,by omega⟩)

private theorem closed : ∀ s ∈ good, ∀ i, advance s i ∈ good := by decide

private theorem advance_state (k : ℕ) (i : Fin 3) :
    state (3*k+i.val) = advance (state k) i := by
  have hs := block shallit 0 (by decide)
  have hd := block dekking 0 (by decide)
  fin_cases i <;> simp only [state,advance, Fin.reduceFinMk,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;>
    apply Prod.ext <;> try apply Prod.ext <;> try apply Prod.ext <;> try apply Prod.ext
  all_goals first
    | (apply Fin.ext; change _ % 2 = _ % 2; omega)
    | exact (congrArg S (by omega)).trans (hs (2*k) 0)
    | exact (congrArg S (by omega)).trans (hs (2*k) 1)
    | exact (congrArg S (by omega)).trans (hs (2*k) 2)
    | exact (congrArg S (by omega)).trans (hs (2*k+1) 0)
    | exact (congrArg S (by omega)).trans (hs (2*k+1) 1)
    | exact (congrArg S (by omega)).trans (hs (2*k+1) 2)
    | exact (congrArg D (by omega)).trans (hd (k) 0)
    | exact (congrArg D (by omega)).trans (hd (k) 1)
    | exact (congrArg D (by omega)).trans (hd (k) 2)
    | exact (congrArg D (by omega)).trans (hd (k+1) 0)

private theorem reachable (k : ℕ) : state k ∈ good := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k = 0
    · subst k; decide +kernel
    · let i : Fin 3 := ⟨k%3,by omega⟩
      have e : 3*(k/3)+i.val = k := by dsimp [i]; omega
      rw [← e, advance_state]
      exact closed _ (ih (k/3) (by omega)) i

private def positive (c : Fin 5) := decide (c = 0 ∨ c = 3)
private def first (c : Fin 5) := decide (c.val < 3)

private theorem letters : ∀ s ∈ good,
    positive (dekking s.2.2.1 0) = first s.2.2.1 ∧
    positive (dekking s.2.2.1 1) = false ∧
    positive (dekking s.2.2.1 2) = !(first s.2.2.2.1) := by
  intro s hs
  simp only [good,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem positions (k : ℕ) :
    mark (3*k) = !(first (D k)) ∧ mark (3*k+1) = first (D k) ∧
      mark (3*k+2) = false := by
  have hd := block dekking 0 (by decide)
  have h := letters _ (reachable k)
  change positive (dekking (D k) 0) = _ ∧ positive (dekking (D k) 1) = _ ∧ _ at h
  refine ⟨?_, ?_, ?_⟩
  · cases k with
    | zero => decide +kernel
    | succ k =>
      rw [show 3*(k+1) = (3*k+2)+1 by omega]
      change positive (D (3*k+2)) = _
      exact (congrArg positive (hd k 2)).trans (letters _ (reachable k)).2.2
  · change positive (D (3*k+0)) = _
    exact (congrArg positive (hd k 0)).trans h.1
  · change positive (D (3*k+1)) = _
    exact (congrArg positive (hd k 1)).trans h.2.1

private abbrev P (j : ℕ) := mark j = true

private theorem counted (k : ℕ) : Nat.count P (3*k) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 3*(k+1) = ((3*k+1)+1)+1 by omega, Nat.count_succ, Nat.count_succ, Nat.count_succ, ih]
    obtain ⟨h0,h1,h2⟩ := positions k
    cases h : first (D k) <;> simp [P,h0,h1,h2,h]

private theorem index (k : ℕ) :
    Nat.nth P k = 3*k + (if first (D k) then 1 else 0) := by
  obtain ⟨h0,h1,_⟩ := positions k
  cases h : first (D k)
  · have yes : P (3*k) := by simp [P,h0,h]
    simpa [counted] using Nat.nth_count yes
  · have yes : P (3*k+1) := by simp [P,h1,h]
    have c : Nat.count P (3*k+1) = k := by rw [Nat.count_succ, counted]; simp [P,h0,h]
    simpa [c] using Nat.nth_count yes

private def decode (x : Fin 8) : ℕ := if x.val%4 < 2 then 1 else 2

private theorem outputs : ∀ s ∈ good,
    let v := if (s.2.2.2.2.val + (if first s.2.2.1 then 1 else 0))%2 = 0 then 2 else 1
    decode s.1 = v ∧ decode s.2.1 = v := by
  intro s hs
  simp only [good,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end KolProof

theorem OMA.solution : type_of% @OMA.S_oeis_a157129.main := by
  intro k r
  change _ = Nat.gcd (Nat.nth KolProof.P k) 2
  rw [KolProof.index, Nat.gcd_comm, Nat.gcd_rec]
  obtain ⟨x,y⟩ := KolProof.outputs _ (KolProof.reachable k)
  let b := if KolProof.first (KolProof.D k) then 1 else 0
  let p := (k%2+b)%2
  have eqp : (3*k+b)%2 = p := by dsimp [p]; omega
  change _ = ((3*k+b)%2).gcd 2
  rw [eqp]
  change KolProof.decode (KolProof.S (2*k)) = (if p = 0 then 2 else 1) at x
  change KolProof.decode (KolProof.S (2*k+1)) = (if p = 0 then 2 else 1) at y
  have g : p.gcd 2 = if p = 0 then 2 else 1 := by
    have : p < 2 := Nat.mod_lt _ (by decide)
    interval_cases p <;> decide
  rw [g]
  fin_cases r
  · exact x
  · exact y
