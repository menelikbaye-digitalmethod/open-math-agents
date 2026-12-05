import OMAStatements.S_oeis_a372846

/-!
# Fibonacci carry signatures for Zeckendorf multiplication

Jeffrey Shallit posed the conjecture (OEIS A372846). Moradi, Rampersad and
Shallit's 2026 paper, arXiv:2603.21645 §3.2, gives a two-discrepancy machine
and a 36n² bound. This reduction uses numeric signatures indexed by suffix
length, input value and output value. It proves the connection to the exact
registered digit evaluation and constructs a partial recognizer from a finite
cover of nonempty signatures. The multiplier one is settled by a two-state
automaton. The corresponding manuscript with the asymptotic counting argument
is https://github.com/NOELOO6/lean-conjecture-proofs/pull/38.
-/
namespace OMA.R_oeis_a372846_R1
open OMA.S_oeis_a372846

/-- The Fibonacci value with every positional weight shifted by `r`. -/
private def lowWeight : Nat → List Bool → Nat
  | _, [] => 0
  | r, b :: t => (if b then Nat.fib (r+2) else 0) + lowWeight (r+1) t

private def weight (r : Nat) (w : List Bool) := lowWeight r w.reverse

private theorem lowWeight_sum (r : Nat) (l : List Bool) : lowWeight r l =
    ∑ i ∈ Finset.range l.length, if l.getD i false then Nat.fib (r+i+2) else 0 := by
  induction l generalizing r with
  | nil => simp [lowWeight]
  | cons b t ih =>
    simp only [List.length_cons, Finset.sum_range_succ', lowWeight, ih]
    simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem weight_value (w : List Bool) : weight 0 w = value w := by
  simp [weight,lowWeight_sum,value]

private theorem lowWeight_append (r : Nat) (s t : List Bool) :
    lowWeight r (s++t) = lowWeight r s + lowWeight (r+s.length) t := by
  induction s generalizing r with
  | nil => simp [lowWeight]
  | cons b s ih => simp [lowWeight,ih,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem weight_append (r : Nat) (u v : List Bool) :
    weight r (u++v) = weight (r+v.length) u + weight r v := by
  simp [weight,lowWeight_append,Nat.add_comm]

private theorem lowWeight_step (r : Nat) (s : List Bool) :
    lowWeight (r+2) s = lowWeight r s + lowWeight (r+1) s := by
  induction s generalizing r with
  | nil => simp [lowWeight]
  | cons b t ih =>
    simp only [lowWeight]
    have ht := ih (r+1)
    cases b <;> simp_all [Nat.fib_add_two] <;> omega

theorem weight_step (r : Nat) (s : List Bool) :
    weight (r+2) s = weight r s + weight (r+1) s := lowWeight_step _ _

private theorem valid_double (a b : Bool) (w : List Bool) :
    Valid (a::b::w) ↔ ¬(a=true ∧ b=true) ∧ Valid (b::w) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · rintro ⟨rfl,rfl⟩
      exact h [] w rfl
    · intro l r e
      exact h (a::l) r (congrArg (List.cons a) e)
  · rintro ⟨hab,h⟩ l r e
    cases l with
    | nil =>
      have h1 := List.cons.inj e
      have h2 := List.cons.inj h1.2
      exact hab ⟨h1.1,h2.1⟩
    | cons c l => exact h l r (List.cons.inj e).2

private theorem valid_single (a : Bool) : Valid [a] := by
  intro l r h
  have := congrArg List.length h
  simp at this
  omega

private theorem valid_nil : Valid [] := by
  intro l r h
  have := congrArg List.length h
  simp at this

/-- Validity of a continuation following the preceding digit. -/
private def compatible : Bool → List Bool → Prop
  | _, [] => True
  | a,b::w => ¬(a=true ∧ b=true) ∧ compatible b w

private theorem compatible_iff (a : Bool) (w : List Bool) :
    compatible a w ↔ Valid (a::w) := by
  induction w generalizing a with
  | nil => exact iff_of_true trivial (valid_single _)
  | cons b w ih => rw [valid_double]; exact and_congr_right fun _ => ih b

private theorem valid_eq (w : List Bool) : Valid w ↔ compatible false w := by
  cases w with
  | nil => exact iff_of_true valid_nil trivial
  | cons b w => simp [compatible, compatible_iff]

private theorem compatible_append (a : Bool) (u v : List Bool) :
    compatible a (u++v) ↔ compatible a u ∧ compatible (u.getLastD a) v := by
  induction u generalizing a with
  | nil => simp [compatible]
  | cons b u ih =>
    simp only [List.cons_append, compatible, List.getLastD_cons, ih, and_assoc]

private theorem valid_append (u v : List Bool) :
    Valid (u++v) ↔ Valid u ∧ compatible (u.getLastD false) v := by
  rw [valid_eq,compatible_append,← valid_eq]

private abbrev Digit := Bool × Bool
private abbrev Words := Set (List Digit)

private def accepted (n : ℕ) (w : List Digit) : Prop :=
  Valid (w.map Prod.fst) ∧ Valid (w.map Prod.snd) ∧
  value (w.map Prod.snd) = n * value (w.map Prod.fst)

private def residual (n : ℕ) (u : List Digit) : Words := {v | accepted n (u++v)}

private def discrepancy (n r : ℕ) (u : List Digit) : ℤ :=
  (weight r (u.map Prod.snd) : ℤ) - (n:ℤ)*weight r (u.map Prod.fst)

/-- Any starting pair of integer discrepancies evolves by Fibonacci addition
when an empty digit column is appended. -/
private def fibCarry (d e : ℤ) : ℕ → ℤ
  | 0 => d
  | 1 => e
  | n+2 => fibCarry d e n + fibCarry d e (n+1)

theorem discrepancy_eq_carry (n r : ℕ) (u : List Digit) :
    discrepancy n r u = fibCarry (discrepancy n 0 u) (discrepancy n 1 u) r := by
  induction r using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more r ih jh =>
    rw [fibCarry, ←ih, ←jh]
    simp only [discrepancy,weight_step,Nat.cast_add]
    ring

/-- The right language of a carry: suffix validity and one integer equation. -/
private def profile (n : ℕ) (a b : Bool) (d e : ℤ) : Words := {v |
  compatible a (v.map Prod.fst) ∧ compatible b (v.map Prod.snd) ∧
  fibCarry d e v.length = (n:ℤ) * value (v.map Prod.fst) - value (v.map Prod.snd)}

private def prefixProfile (n : ℕ) (u : List Digit) : Words :=
  profile n ((u.map Prod.fst).getLastD false) ((u.map Prod.snd).getLastD false)
    (discrepancy n 0 u) (discrepancy n 1 u)

/-- The registered (reversed positional-sum) definition gives the explicit
two-discrepancy residual on every valid prefix. -/
theorem residual_profile (n : ℕ) (u : List Digit)
    (hu : Valid (u.map Prod.fst)) (hv : Valid (u.map Prod.snd)) :
    residual n u = prefixProfile n u := by
  ext v
  change accepted n (u++v) ↔ _
  simp only [accepted,List.map_append,valid_append,hu,hv,true_and]
  change _ ↔ _ ∧ _ ∧ _
  rw [← discrepancy_eq_carry]
  rw [← weight_value, ← weight_value, weight_append,weight_append]
  simp only [Nat.zero_add,List.length_map,weight_value]
  constructor
  · rintro ⟨h1,h2,h3⟩
    refine ⟨h1,h2,?_⟩
    unfold discrepancy
    have hh := congrArg (fun k : ℕ => (k:ℤ)) h3
    push_cast at hh
    linarith
  · rintro ⟨h1,h2,h3⟩
    refine ⟨h1,h2,?_⟩
    apply Int.ofNat_inj.mp
    unfold discrepancy at h3
    push_cast
    linarith

private theorem valid_of_live (n : ℕ) (u : List Digit)
    (h : (residual n u).Nonempty) : Valid (u.map Prod.fst) ∧ Valid (u.map Prod.snd) := by
  obtain ⟨v,h⟩ := h
  change accepted n (u++v) at h
  simp only [accepted,List.map_append,valid_append] at h
  exact ⟨h.1.1,h.2.1.1⟩

private theorem value_cons (b : Bool) (v : List Bool) :
    value (b::v) = (if b then Nat.fib (v.length+2) else 0) + value v := by
  change value ([b]++v) = _
  rw [← weight_value,weight_append]
  simp [weight,lowWeight,← weight_value]

private theorem compatible_bound (p : Bool) (v : List Bool) (hc : compatible p v) :
    value v < Nat.fib (v.length+2-p.toNat) := by
  induction v generalizing p with
  | nil =>
    cases p <;> simp [value,Nat.fib]
  | cons b v ih =>
    have hh := ih b hc.2
    rw [value_cons]
    cases p <;> cases b
    · simp only [Bool.false_eq_true,reduceIte,zero_add,List.length_cons,
        Bool.toNat_false,Nat.sub_zero] at hh ⊢
      exact lt_of_lt_of_le hh (Nat.fib_mono (by omega))
    · simp only [reduceIte,List.length_cons,Bool.toNat_false,
        Bool.toNat_true,Nat.sub_zero] at hh ⊢
      have e : v.length+2-1=v.length+1 := by omega
      rw [e] at hh
      have f : Nat.fib (v.length+1+2) = Nat.fib (v.length+1) + Nat.fib (v.length+2) := Nat.fib_add_two
      omega
    · simpa using hh
    · exact False.elim (hc.1 ⟨rfl,rfl⟩)

theorem compatible_arithmetic (p : Bool) (v : List Bool) :
    compatible p v ↔ Valid v ∧ value v < Nat.fib (v.length+2-p.toNat) := by
  constructor
  · intro hv
    refine ⟨?_,compatible_bound _ _ hv⟩
    rw [valid_eq]
    cases v with
    | nil => trivial
    | cons b v => exact ⟨by simp,hv.2⟩
  · rintro ⟨hv,hlt⟩
    cases p with
    | false => exact (valid_eq _).1 hv
    | true =>
      cases v with
      | nil => trivial
      | cons b v =>
        have tail := (valid_eq _).1 hv
        refine ⟨?_,tail.2⟩
        rintro ⟨_,rfl⟩
        rw [value_cons] at hlt
        simp at hlt

private abbrev Signatures := Set (ℕ × ℕ × ℕ)

/-- A suffix is specified by its length and its two numerical values. -/
private def numeric (n : ℕ) (a b : Bool) (d e : ℤ) : Signatures := {t |
  t.2.1 < Nat.fib (t.1+2-a.toNat) ∧ t.2.2 < Nat.fib (t.1+2-b.toNat) ∧
  fibCarry d e t.1 = (n:ℤ)*t.2.1-t.2.2}

private def numericPrefix (n : ℕ) (u : List Digit) : Signatures :=
  numeric n ((u.map Prod.fst).getLastD false) ((u.map Prod.snd).getLastD false)
    (discrepancy n 0 u) (discrepancy n 1 u)

private def fromNumbers (S : Signatures) : Words := {v |
    Valid (v.map Prod.fst) ∧ Valid (v.map Prod.snd) ∧
    (v.length,value (v.map Prod.fst),value (v.map Prod.snd)) ∈ S}

theorem profile_fromNumbers (n : ℕ) (u : List Digit) :
    prefixProfile n u = fromNumbers (numericPrefix n u) := by
  ext v
  simp only [prefixProfile,profile,fromNumbers,numericPrefix,numeric,Set.mem_ofPred_eq,
    compatible_arithmetic,List.length_map]
  tauto

private def nextLanguage (L : Words) (c : Digit) : Words := {v | c::v ∈ L}

private theorem residual_next (n : ℕ) (u : List Digit) (c : Digit) :
    residual n (u++[c]) = nextLanguage (residual n u) c := by
  ext v
  simp only [residual,nextLanguage,Set.mem_ofPred_eq,List.append_assoc,List.singleton_append]

private theorem residual_zero (n : ℕ) : residual n [(false,false)] = residual n [] := by
  have va : Valid ([(false,false)].map Prod.fst) := valid_single _
  have vb : Valid ([(false,false)].map Prod.snd) := valid_single _
  rw [residual_profile n _ va vb, residual_profile n [] valid_nil valid_nil]
  simp [prefixProfile,discrepancy,weight,lowWeight,List.getLastD]

private theorem value_injective_valid {u v : List Bool} (hl : u.length=v.length)
    (hu : Valid u) (hv : Valid v) (he : value u=value v) : u=v := by
  induction u generalizing v with
  | nil =>
    have h : v.length=0 := by simpa using hl.symm
    simpa using (List.length_eq_zero_iff.mp h).symm
  | cons b u ih =>
    cases v with
    | nil => simp at hl
    | cons c v =>
      have len : u.length=v.length := by simpa using hl
      have tu := (compatible_arithmetic b u).1 ((valid_eq _).1 hu).2
      have tv := (compatible_arithmetic c v).1 ((valid_eq _).1 hv).2
      rw [value_cons,value_cons,len] at he
      have bits : b=c := by
        by_contra h
        cases b <;> cases c <;> simp_all <;> omega
      subst c
      have tail : value u = value v := Nat.add_left_cancel he
      exact congrArg (List.cons b) (ih len tu.1 tv.1 tail)

private def idStep (q : Fin 2) (d : Digit) : Option (Fin 2) :=
  if d.1=d.2 ∧ ¬(q=1 ∧ d.1=true) then some (if d.1 then 1 else 0) else none

private theorem idDead (w : List Digit) :
    w.foldl (fun s c => s.bind (fun i => idStep i c)) none = none := by
  induction w <;> simp_all

private theorem idRun (q : Fin 2) (w : List Digit) :
    (∃ j, w.foldl (fun s c => s.bind (fun i => idStep i c)) (some q)=some j) ↔
      compatible (decide (q=1)) (w.map Prod.fst) ∧ w.map Prod.fst=w.map Prod.snd := by
  induction w generalizing q with
  | nil => simp [compatible]
  | cons d w ih =>
    rcases d with ⟨a,b⟩
    change (∃ j, w.foldl _ (idStep q (a,b))=some j) ↔ _
    cases a <;> cases b
    · rw [show idStep q (false,false) = some 0 by simp [idStep],ih]
      simp [compatible]
    · rw [show idStep q (false,true) = none by simp [idStep],idDead]
      simp
    · rw [show idStep q (true,false) = none by simp [idStep],idDead]
      simp
    · by_cases h:q=1
      · rw [show idStep q (true,true) = none by simp [idStep,h],idDead]
        simp [compatible,h]
      · rw [show idStep q (true,true) = some 1 by simp [idStep,h],ih]
        simp [compatible,h]

private theorem oneMultiplier :
    ∃ (s : ℕ) (start : Fin s) (step : Fin s → Digit → Option (Fin s))
      (accepts : Set (Fin s)), (s:ℝ) ≤ 2*(1:ℝ)^2+((1+Real.sqrt 5)/2)^2*1+1 ∧
        step start (false,false)=some start ∧ RecognizesMultiples 1 start step accepts := by
  refine ⟨2,0,idStep,Set.univ,by nlinarith [sq_nonneg ((1+Real.sqrt 5)/2)],rfl,?_⟩
  intro w
  simp only [Set.mem_univ,true_and,one_mul]
  rw [idRun]
  have z : decide ((0:Fin 2)=1)=false := rfl
  rw [z,← valid_eq]
  constructor
  · rintro ⟨h,e⟩
    exact ⟨h,e ▸ h,congrArg value e.symm⟩
  · rintro ⟨h₁,h₂,he⟩
    exact ⟨h₁,value_injective_valid (by simp) h₁ h₂ he.symm⟩

/-- Finite interval below the explicit cutoff of the accompanying manuscript. -/
def H1 : Prop := ∀ n : ℕ, 2≤n → n<10^40 → ∃ F : Finset Signatures,
    (F.card:ℝ) ≤ 2*(n:ℝ)^2+((1+Real.sqrt 5)/2)^2*n+1 ∧
    ∀ u : List Digit, Valid (u.map Prod.fst) → Valid (u.map Prod.snd) →
      (numericPrefix n u).Nonempty → numericPrefix n u ∈ F

/-- Geometric count at and above the explicit cutoff of the manuscript. -/
def H2 : Prop := ∀ n : ℕ, 10^40≤n → ∃ F : Finset Signatures,
    (F.card:ℝ) ≤ 2*(n:ℝ)^2+((1+Real.sqrt 5)/2)^2*n+1 ∧
    ∀ u : List Digit, Valid (u.map Prod.fst) → Valid (u.map Prod.snd) →
      (numericPrefix n u).Nonempty → numericPrefix n u ∈ F

/-- Enumerating the nonempty profiles is sufficient. A missing successor is
rejected, and double leading zero is a genuine self-loop at the start. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a372846.main := by
  classical
  intro finiteRange tailRange n hn
  by_cases hOne : n=1
  · subst n
    simpa using oneMultiplier
  have budget : ∀ n : ℕ, 2≤n → ∃ F : Finset Signatures,
      (F.card:ℝ) ≤ 2*(n:ℝ)^2+((1+Real.sqrt 5)/2)^2*n+1 ∧
      ∀ u : List Digit, Valid (u.map Prod.fst) → Valid (u.map Prod.snd) →
        (numericPrefix n u).Nonempty → numericPrefix n u ∈ F := by
    intro m hm
    by_cases h : m<10^40
    · exact finiteRange m hm h
    · exact tailRange m (by omega)
  obtain ⟨G,arithCost,profiles⟩ := budget n (by omega)
  let F := G.image fromNumbers
  have card : F.card ≤ G.card := Finset.card_image_le
  have cost : (F.card:ℝ) ≤ 2*(n:ℝ)^2+((1+Real.sqrt 5)/2)^2*n+1 :=
    le_trans (by exact_mod_cast card) arithCost
  have cover (w : List Digit) (h : (residual n w).Nonempty) : residual n w ∈ F := by
    obtain ⟨h₁,h₂⟩ := valid_of_live n w h
    rw [residual_profile n w h₁ h₂] at h ⊢
    rw [profile_fromNumbers] at h ⊢
    obtain ⟨v,hv⟩ := h
    have alive : (numericPrefix n w).Nonempty := ⟨_, hv.2.2⟩
    exact Finset.mem_image.mpr ⟨_,profiles w h₁ h₂ alive,rfl⟩
  have startLive : (residual n []).Nonempty :=
    ⟨[],valid_nil,valid_nil,by simp [value]⟩
  let e := Fintype.equivFin F
  let encode (L : Words) : Option (Fin (Fintype.card F)) :=
    if h : L ∈ F ∧ L.Nonempty then some (e ⟨L,h.1⟩) else none
  let start := e ⟨residual n [], cover [] startLive⟩
  let advance (i : Fin (Fintype.card F)) (c : Digit) :=
    encode (nextLanguage ((e.symm i).val) c)
  let accept : Set (Fin (Fintype.card F)) := {i | [] ∈ (e.symm i).val}
  have init : encode (residual n []) = some start := by
    simp [encode,start,cover [] startLive,startLive]
  have step (w : List Digit) (c : Digit) :
      (encode (residual n w)).bind (fun i => advance i c) = encode (residual n (w++[c])) := by
    rw [residual_next]
    by_cases h : (residual n w).Nonempty
    · simp [encode,h,cover w h,advance]
    · have hh : ¬(nextLanguage (residual n w) c).Nonempty := by
        rintro ⟨v,hv⟩
        exact h ⟨c::v,hv⟩
      simp [encode,h,hh]
  have run (w : List Digit) :
      w.foldl (fun s c => s.bind (fun i => advance i c)) (some start)
        = encode (residual n w) := by
    induction w using List.reverseRecOn with
    | nil => simpa using init.symm
    | append_singleton w c ih => simp [List.foldl_append,ih,step]
  refine ⟨Fintype.card F,start,advance,accept,by simpa using cost,?_,?_⟩
  · have h := step [] (false,false)
    simpa [init,residual_zero] using h
  · intro w
    rw [run]
    change (∃ q ∈ accept, encode (residual n w) = some q) ↔ accepted n w
    by_cases h : (residual n w).Nonempty
    · have choice : encode (residual n w) = some (e ⟨_,cover w h⟩) := by
        simp [encode,h,cover w h]
      rw [choice]
      simp [accept,residual]
    · have no : ¬accepted n w := by
        intro hw
        exact h ⟨[],by simpa [residual] using hw⟩
      simp [encode,h,no]

end OMA.R_oeis_a372846_R1
