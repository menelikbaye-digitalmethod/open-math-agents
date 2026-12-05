import OMAStatements.S_oeis_a338024

/-! For an adjacent transfer, split a legal path at the first move of the largest
disk. The smaller disks must then all lie on pegs 2 and 3. Project any later
largest-disk moves out of the second leg, and reflect the pegs to view both
legs as forward paths from peg 0 on the smaller board. This gives the exact
gate characterization proved below for every disk count.

The recurrence is due to Paul Zimmermann and the generating function to
Stefano Spezia. The registered formal statement is credited to Sudharsan Rajendiran.
Source: https://oeis.org/A338024 -/

namespace OMA.R_oeis_a338024_R1
open OMA.S_oeis_a338024

/-- The eight finite base cases, including the zero-disk convention. -/
def H1 : Prop := ∀ n < 8, (OMA.S_oeis_a338024.a n : ℤ) = ([0, 1, 6, 15, 28, 57, 98, 179, 304, 521, 894, 1519] : List ℤ).getD n 0

/-- A gate and two forward paths attain the predicted length. -/
def H2 : Prop := ∀ f : ℕ → ℤ, (∀ n < 12, f n = ([0, 1, 6, 15, 28, 57, 98, 179, 304, 521, 894, 1519] : List ℤ).getD n 0) →
    (∀ n > 11, f n = f (n-1) + f (n-2) + f (n-3) - 2*f (n-5)) →
    ∀ n ≥ 7, let walk (k : ℕ) (z : Fin n → Fin 4) : Prop :=
      ∃ h : Fin (k+1) → (Fin n → Fin 4), h 0 = (fun _ => 0) ∧ h (Fin.last k) = z ∧
        ∀ i : Fin k, OMA.S_oeis_a338024.Step (h i.castSucc) (h i.succ)
    ∃ (u : Fin n → Fin 4) (l r : ℕ), (∀ i, u i ≠ 0 ∧ u i ≠ 1) ∧
      walk l u ∧ walk r (fun i => 1-u i) ∧ ((l+1+r : ℕ) : ℤ) = f (n+1)

/-- Every admissible gate and pair of forward paths costs at least the prediction. -/
def H3 : Prop := ∀ f : ℕ → ℤ, (∀ n < 12, f n = ([0, 1, 6, 15, 28, 57, 98, 179, 304, 521, 894, 1519] : List ℤ).getD n 0) →
    (∀ n > 11, f n = f (n-1) + f (n-2) + f (n-3) - 2*f (n-5)) →
    ∀ n ≥ 7, let walk (k : ℕ) (z : Fin n → Fin 4) : Prop :=
      ∃ h : Fin (k+1) → (Fin n → Fin 4), h 0 = (fun _ => 0) ∧ h (Fin.last k) = z ∧
        ∀ i : Fin k, OMA.S_oeis_a338024.Step (h i.castSucc) (h i.succ)
    ∀ (u : Fin n → Fin 4) (l r : ℕ), (∀ i, u i ≠ 0 ∧ u i ≠ 1) →
      walk l u → walk r (fun i => 1-u i) → f (n+1) ≤ ((l+1+r : ℕ) : ℤ)

/-- Exact adjacent-transfer test on a board with one fewer disk. -/
theorem gate_iff {n budget : ℕ} :
    (∃ k ≤ budget, Solvable (n+1) k) ↔
    let walk (k : ℕ) (z : Fin n → Fin 4) : Prop :=
      ∃ h : Fin (k+1) → (Fin n → Fin 4), h 0 = (fun _ => 0) ∧ h (Fin.last k) = z ∧
        ∀ i : Fin k, OMA.S_oeis_a338024.Step (h i.castSucc) (h i.succ)
    ∃ (u : Fin n → Fin 4) (l r : ℕ), (∀ i, u i ≠ 0 ∧ u i ≠ 1) ∧
      walk l u ∧ walk r (fun i => 1-u i) ∧ l+1+r ≤ budget := by
  let Config (j : ℕ) := Fin j → Fin 4
  let Reach {j : ℕ} (k : ℕ) : Config j → Config j → Prop :=
    Nat.rec (motive := fun _ => Config j → Config j → Prop) (fun s t => s = t)
      (fun _ rest s t => ∃ u, Step s u ∧ rest u t) k
  let small {j : ℕ} (s : Config (j+1)) : Config j := fun i => s i.castSucc
  let big {j : ℕ} (s : Config (j+1)) : Fin 4 := s (Fin.last j)
  let attach {j : ℕ} (a : Config j) (p : Fin 4) : Config (j+1) :=
    Fin.lastCases (motive := fun _ => Fin 4) p a
  let clear {j : ℕ} (a : Config j) (p : Fin 4) := ∀ i, a i ≠ p ∧ a i ≠ p+1
  let reflected {j : ℕ} (s : Config j) : Config j := fun d => 1-s d
  let Timed {j : ℕ} (k : ℕ) (s t : Config j) : Prop :=
    ∃ f : Fin (k+1) → Config j, f 0 = s ∧ f (Fin.last k) = t ∧ ∀ i : Fin k, Step (f i.castSucc) (f i.succ)
  have small_attach {n : Nat} (a : Config n) (p : Fin 4) :
      small (attach a p) = a := by
    funext i
    simp [small, attach]

  have big_attach {n : Nat} (a : Config n) (p : Fin 4) :
      big (attach a p) = p := by
    simp [big, attach]

  have split_step {n : Nat} {s t : Config (n+1)} (h : Step s t) :
      (big t = big s ∧ Step (small s) (small t)) ∨
      (small t = small s ∧ big t = big s+1 ∧ clear (small s) (big s)) := by
    obtain ⟨d, legal, rfl⟩ := h
    induction d using Fin.lastCases with
    | last =>
      right
      refine ⟨?_, ?_, ?_⟩
      · funext i
        simp [small]
      · simp [big]
      · exact fun i => legal i.castSucc (Fin.castSucc_lt_last i)
    | cast d =>
      left
      refine ⟨?_, d, ?_, ?_⟩
      · simp [big, Function.update_of_ne (Fin.ne_of_gt (Fin.castSucc_lt_last d))]
      · exact fun e he => legal e.castSucc he
      · funext i
        by_cases e : i = d
        · subst i; simp [small]
        · have ne : i.castSucc ≠ d.castSucc := fun eq => e (Fin.castSucc_injective _ eq)
          simp [small, Function.update_of_ne e, Function.update_of_ne ne]

  have lift_step {n : Nat} {s t : Config n} (p : Fin 4) (h : Step s t) :
      Step (attach s p) (attach t p) := by
    obtain ⟨d, legal, rfl⟩ := h
    refine ⟨d.castSucc, ?_, ?_⟩
    · intro e
      induction e using Fin.lastCases with
      | last => intro he; exact (not_lt_of_ge (le_of_lt (Fin.castSucc_lt_last d)) he).elim
      | cast e => intro he; simpa [attach] using legal e he
    · funext i
      induction i using Fin.lastCases with
      | last => simp [attach, Function.update_of_ne (Fin.ne_of_gt (Fin.castSucc_lt_last d))]
      | cast i =>
        by_cases e : i = d
        · subst i; simp [attach]
        · have ne : i.castSucc ≠ d.castSucc := fun eq => e (Fin.castSucc_injective _ eq)
          simp [attach, Function.update_of_ne e, Function.update_of_ne ne]

  have cross_step {n : Nat} {a : Config n} {p : Fin 4} (h : clear a p) :
      Step (attach a p) (attach a (p+1)) := by
    refine ⟨Fin.last n, ?_, ?_⟩
    · intro e
      induction e using Fin.lastCases with
      | last => intro he; exact (lt_irrefl _ he).elim
      | cast i => intro _; simpa [attach] using h i
    · funext i
      induction i using Fin.lastCases with
      | last => simp [attach]
      | cast i => simp [attach]

  have joinPaths {n i j : ℕ} {s u t : Config n}
      (a : Reach i s u) (b : Reach j u t) : Reach (i+j) s t := by
    induction i generalizing s with
    | zero => change s = u at a; simpa [a] using b
    | succ i ih =>
      obtain ⟨v,hv,hrest⟩ := a
      rw [Nat.succ_add]
      exact ⟨v,hv,ih hrest⟩

  have projectPath {n k : ℕ} {s t : Config (n+1)} (h : Reach k s t) :
      ∃ j ≤ k, Reach j (small s) (small t) := by
    induction k generalizing s with
    | zero =>
      change s = t at h
      exact ⟨0,le_rfl,congrArg small h⟩
    | succ k ih =>
      obtain ⟨v,sv,vt⟩ := h
      obtain ⟨j,hj,path⟩ := ih vt
      rcases split_step sv with hs | hb
      · exact ⟨j+1,by omega,small v,hs.2,path⟩
      · exact ⟨j,by omega,hb.1 ▸ path⟩

  have carryPath {n k : ℕ} {s t : Config n} (p : Fin 4) (h : Reach k s t) :
      Reach k (attach s p) (attach t p) := by
    induction k generalizing s with
    | zero =>
      change s = t at h
      exact congrArg (fun a => attach a p) h
    | succ k ih =>
      obtain ⟨v,sv,vt⟩ := h
      exact ⟨attach v p,lift_step p sv,ih vt⟩

  have firstCrossing {n k : ℕ} {s t : Config (n+1)} (h : Reach k s t)
      (hs : big s = 0) (ht : big t = 1) :
      ∃ (u : Config n) (l r : ℕ), clear u 0 ∧ Reach l (small s) u ∧
        Reach r u (small t) ∧ l+1+r ≤ k := by
    induction k generalizing s with
    | zero =>
      change s = t at h
      subst t
      have bad : (0 : Fin 4) = 1 := hs.symm.trans ht
      exact (by decide : (0 : Fin 4) ≠ 1) bad |>.elim
    | succ k ih =>
      obtain ⟨v,sv,vt⟩ := h
      rcases split_step sv with ha | hb
      · obtain ⟨u,l,r,free,sl,rt,bound⟩ := ih vt (ha.1.trans hs)
        exact ⟨u,l+1,r,free,⟨small v,ha.2,sl⟩,rt,by omega⟩
      · obtain ⟨r,hr,rt⟩ := projectPath vt
        exact ⟨small s,0,r,hs ▸ hb.2.2,rfl,hb.1 ▸ rt,by omega⟩

  have adjacent_iff {n budget : ℕ} (s t : Config n) :
      (∃ k ≤ budget, Reach k (attach s 0) (attach t 1)) ↔
      ∃ (u : Config n) (l r : ℕ), clear u 0 ∧ Reach l s u ∧ Reach r u t ∧ l+1+r ≤ budget := by
    constructor
    · rintro ⟨k,hk,path⟩
      obtain ⟨u,l,r,free,left,right,bound⟩ := firstCrossing path (big_attach _ _) (big_attach _ _)
      exact ⟨u,l,r,free,by simpa only [small_attach] using left,by simpa only [small_attach] using right,by omega⟩
    · rintro ⟨u,l,r,free,left,right,bound⟩
      have one : Reach (r+1) (attach u 0) (attach t 1) :=
        ⟨attach u 1,cross_step free,carryPath 1 right⟩
      refine ⟨l+(r+1),by omega,joinPaths (n := n+1) (i := l) (j := r+1) (s := attach s 0) (u := attach u 0) (t := attach t 1) (carryPath 0 left) one⟩

  have reflect_step {n : ℕ} {s t : Config n} (h : Step s t) :
      Step (reflected t) (reflected s) := by
    obtain ⟨d,leg,rfl⟩ := h
    refine ⟨d,?_,?_⟩
    · intro e he
      have hne := ne_of_lt he
      have le := leg e he
      simp only [reflected, Function.update_of_ne hne, Function.update_self]
      constructor
      · intro eq
        exact le.2 (by apply_fun fun z : Fin 4 => 1-z at eq; simpa [add_comm] using eq)
      · intro eq
        exact le.1 (by apply_fun fun z : Fin 4 => 1-z at eq; convert eq using 1 <;> abel)
    · funext j
      by_cases hj : j = d
      · subst j
        simp [reflected]
        abel
      · simp [reflected, hj]

  have appendOne {n k : ℕ} {s v t : Config n}
      (h : Reach k s v) (e : Step v t) : Reach (k+1) s t := by
    induction k generalizing s with
    | zero => change s = v at h; exact ⟨t,h ▸ e,rfl⟩
    | succ k ih =>
      obtain ⟨u,su,uv⟩ := h
      exact ⟨u,su,ih uv⟩

  have reverse_reflect {n k : ℕ} {s t : Config n} (h : Reach k s t) :
      Reach k (reflected t) (reflected s) := by
    induction k generalizing s with
    | zero => change s = t at h; exact congrArg reflected h.symm
    | succ k ih =>
      obtain ⟨u,su,ut⟩ := h
      exact appendOne (ih ut) (reflect_step su)

  have twice {n : ℕ} (s : Config n) : reflected (reflected s) = s := by
    funext d
    simp [reflected]

  have reflected_one {n : ℕ} :
      reflected (fun _ : Fin n => 1) = (fun _ => 0) := by
    funext d
    simp [reflected]

  have reflected_zero {n : ℕ} :
      reflected (fun _ : Fin n => 0) = (fun _ => 1) := by
    funext d
    simp [reflected]

  have constant_attach {n : ℕ} (p : Fin 4) :
      attach (fun _ : Fin n => p) p = (fun _ => p) := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [attach]

  have reach_iff_timed {n k : ℕ} {s t : Fin n → Fin 4} : Reach k s t ↔ Timed k s t := by
    induction k generalizing s with
    | zero =>
      constructor
      · intro eq
        exact ⟨fun _ => s,rfl,eq,Fin.elim0⟩
      · rintro ⟨f,h0,hl,_⟩
        exact h0.symm.trans hl
    | succ k ih =>
      constructor
      · rintro ⟨u,hu,ht⟩
        obtain ⟨f,f0,fl,fs⟩ := ih.mp ht
        refine ⟨Fin.cons s f,by simp,by simpa [←Fin.succ_last] using fl,?_⟩
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [f0] using hu
        · simpa [←Fin.succ_castSucc] using fs j
      · rintro ⟨f,f0,fl,fs⟩
        refine ⟨f 1,?_,ih.mpr ⟨fun i => f i.succ,rfl,?_,?_⟩⟩
        · simpa [f0] using fs 0
        · simpa [Fin.succ_last] using fl
        · intro j
          exact fs j.succ

  have one_iff {n k : ℕ} : OMA.S_oeis_a338024.Solvable n k ↔
      Reach k (fun _ : Fin n => 0) (fun _ => 1) := reach_iff_timed.symm

  simp_rw [one_iff]
  rw [← constant_attach (n := n) 0, ← constant_attach (n := n) 1, adjacent_iff]
  constructor
  · rintro ⟨u,l,r,free,left,right,bound⟩
    have rev := reverse_reflect right
    rw [reflected_one] at rev
    exact ⟨u,l,r,free,reach_iff_timed.mp left,reach_iff_timed.mp rev,bound⟩
  · rintro ⟨u,l,r,free,left,right,bound⟩
    have rev := reverse_reflect ((reach_iff_timed (n := n)).mpr right)
    rw [twice, reflected_zero] at rev
    exact ⟨u,l,r,free,reach_iff_timed.mpr left,rev,bound⟩

theorem predicted_exists : ∃ f : ℕ → ℤ,
    (∀ n < 12, f n = ([0, 1, 6, 15, 28, 57, 98, 179, 304, 521, 894, 1519] : List ℤ).getD n 0) ∧
    (∀ n > 11, f n = f (n-1) + f (n-2) + f (n-3) - 2 * f (n-5)) := by
  let next (n : ℕ) (prev : ∀ m : ℕ, m < n → ℤ) : ℤ :=
    if h : n < 12 then ([0, 1, 6, 15, 28, 57, 98, 179, 304, 521, 894, 1519] : List ℤ).getD n 0
    else prev (n-1) (by omega) + prev (n-2) (by omega) + prev (n-3) (by omega) -
      2 * prev (n-5) (by omega)
  refine ⟨Nat.strongRec (motive := fun _ => ℤ) next, ?_, ?_⟩
  · intro n h
    rw [Nat.strongRec_eq]
    simp [next, h]
  · intro n h
    rw [Nat.strongRec_eq next n]
    simp [next, show ¬ n < 12 by omega]

open PowerSeries in
theorem recurrence_and_initial_imply_series (f : ℕ → ℤ)
    (base : ∀ n < 12, f n = ([0, 1, 6, 15, 28, 57, 98, 179, 304, 521, 894, 1519] : List ℤ).getD n 0)
    (tail : ∀ n > 11, f n = f (n-1) + f (n-2) + f (n-3) - 2 * f (n-5)) :
    mk f * ((1 - X) * (1 + X) * (1 - X - 2 * X ^ 3)) = X * (1 + 5 * X + 8 * X ^ 2 + 6 * X ^ 3 + 8 * X ^ 4 + 8 * X ^ 6 -
      4 * X ^ 8 + 4 * X ^ 9 - 4 * X ^ 10) := by
  let denominator : PowerSeries ℤ := ((1 - X) * (1 + X) * (1 - X - 2 * X ^ 3))
  let numerator : PowerSeries ℤ := X * (1 + 5 * X + 8 * X ^ 2 + 6 * X ^ 3 + 8 * X ^ 4 + 8 * X ^ 6 -
      4 * X ^ 8 + 4 * X ^ 9 - 4 * X ^ 10)
  change mk f * denominator = numerator
  have lhs_coeff (f : ℕ → ℤ) (n : ℕ) :
      coeff n (mk f * denominator) =
        f n - (if 1 ≤ n then f (n-1) else 0) - (if 2 ≤ n then f (n-2) else 0) -
        (if 3 ≤ n then f (n-3) else 0) + 2 * (if 5 ≤ n then f (n-5) else 0) := by
    let A := mk f
    have expand : A * denominator =
        A - A * X ^ 1 - A * X ^ 2 - A * X ^ 3 + (A * X ^ 5 + A * X ^ 5) := by
      dsimp only [denominator]
      ring
    change coeff n (A * denominator) = _
    rw [expand]
    simp only [map_add, map_sub, coeff_mul_X_pow', A, coeff_mk]
    ring
  have rhs_coeff (n : ℕ) :
      coeff n numerator =
        (if n=1 then 1 else 0) + (if n=2 then 5 else 0) + (if n=3 then 8 else 0) +
        (if n=4 then 6 else 0) + (if n=5 then 8 else 0) + (if n=7 then 8 else 0) -
        (if n=9 then 4 else 0) + (if n=10 then 4 else 0) - (if n=11 then 4 else 0) := by
    have expand : numerator = X ^ 1 + (5 : ℕ) • X ^ 2 + (8 : ℕ) • X ^ 3 +
        (6 : ℕ) • X ^ 4 + (8 : ℕ) • X ^ 5 + (8 : ℕ) • X ^ 7 - (4 : ℕ) • X ^ 9 +
        (4 : ℕ) • X ^ 10 - (4 : ℕ) • X ^ 11 := by
      dsimp only [numerator]
      simp only [nsmul_eq_mul]
      ring
    rw [expand]
    simp only [map_add, map_sub, map_nsmul, coeff_X_pow]
    simp only [nsmul_eq_mul, mul_ite, mul_one, mul_zero]
    norm_num
  apply PowerSeries.ext
  intro n
  rw [lhs_coeff, rhs_coeff]
  by_cases h : n < 12
  · interval_cases n <;> norm_num [base, List.getD]
  · have ht := tail n (by omega)
    simp (disch := omega) only [if_pos, if_neg]
    linarith

/-- The gate upper and lower bounds determine the adjacent-tower minimum, and its
recurrence with the initial values determines the registered generating function. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a338024.main := by
  intro base_case attain bound
  obtain ⟨f, initial, recurrence⟩ := predicted_exists
  have values (n : ℕ) : (a n : ℤ) = f n := by
    by_cases small : n < 8
    · exact (base_case n small).trans (initial n (by omega)).symm
    cases n with
    | zero => omega
    | succ n =>
      have hn : 7 ≤ n := by omega
      obtain ⟨u,l,r,free,left,right,total⟩ := attain f initial recurrence n hn
      obtain ⟨k,hk,path⟩ := (gate_iff (n := n) (budget := l+1+r)).mpr
        ⟨u,l,r,free,left,right,le_rfl⟩
      have upper : a (n+1) ≤ l+1+r := (Nat.sInf_le (s := {j | Solvable (n+1) j}) path).trans hk
      have nonempty : Set.Nonempty {j | Solvable (n+1) j} := ⟨k,path⟩
      have shortest : Solvable (n+1) (a (n+1)) := Nat.sInf_mem nonempty
      obtain ⟨v,p,q,valid,first,second,cost⟩ := (gate_iff (n := n) (budget := a (n+1))).mp
        ⟨_,le_rfl,shortest⟩
      have lower := bound f initial recurrence n hn v p q valid first second
      omega
  constructor
  · intro n hn
    simp only [values]
    exact recurrence n hn
  ·
    rw [show (fun n => (a n : ℤ)) = f from funext values]
    exact recurrence_and_initial_imply_series f initial recurrence

end OMA.R_oeis_a338024_R1
