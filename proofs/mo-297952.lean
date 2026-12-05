import OMAStatements.S_mo_297952

/-!
Harry Altman's question suggests slowing down an exponential using a finite
counter. We use base four and nine counter steps. Equal residues of two orbit
points modulo nine force the 3-adic valuation of their difference to drop
by one on the next step. An eventually periodic residue sequence would give
an infinite strict descent of natural numbers.
-/

namespace OMA.IterationProof

open Function OMA.S_mo_297952

private lemma compose {f g : ℕ → ℕ} (hf : InS f) (hg : InS g) : InS (fun n => f (g n)) := by
  intro P h
  simpa using h.2.2.2.2 f (fun _ => 1) g (hf P h) h.2.1 (hg P h)

private lemma idS : InS id := fun _ h => h.2.2.1
private lemma succS : InS Nat.succ := fun _ h => h.2.2.2.1

private lemma constS (k : ℕ) : InS (fun _ => k) := by
  induction k with
  | zero => exact fun _ h => h.1
  | succ k ih => exact compose (f:=Nat.succ) (g:=fun _ => k) succS ih

private lemma add {f g : ℕ → ℕ} (hf : InS f) (hg : InS g) : InS (fun n => f n + g n) := by
  intro P h
  simpa [Nat.succ_iterate] using h.2.2.2.2 Nat.succ g f (succS P h) (hg P h) (hf P h)

private lemma gate {f g : ℕ → ℕ} (hf : InS f) (hg : InS g) :
    InS (fun n => if f n = 0 then g n else 0) := by
  intro P h
  have H := h.2.2.2.2 (fun _ => 0) f g h.1 (hf P h) (hg P h)
  convert H using 1
  ext n
  cases he : f n <;> simp [Function.iterate_succ_apply']

private lemma branch {test yes no : ℕ → ℕ} (ht : InS test) (hy : InS yes) (hn : InS no) :
    InS (fun n => if test n = 0 then yes n else no n) := by
  have H := add (gate ht hy) (gate (gate ht (constS 1)) hn)
  convert H using 1
  ext n
  by_cases he : test n = 0 <;> simp [he]

private lemma remS (m : ℕ) (hm : 0 < m) : InS (fun n => n % m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h0 : m = 0
    · subst m
      convert constS 0 using 1
      ext n
      exact Nat.mod_one _
    have hp := ih (by omega)
    let step := fun n : ℕ => if n = 0 then 1 else if n % m = 0 then 0 else n+1
    have hstep : InS step := branch idS (constS 1) (branch hp (constS 0) succS)
    have cycle (n : ℕ) : step^[n] 0 = n % (m+1) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply',ih,Nat.add_mod]
        have hlt := Nat.mod_lt n (by omega : 0 < m+1)
        have hOne : 1 % (m+1) = 1 := Nat.mod_eq_of_lt (by omega)
        rw [hOne]
        by_cases hz : n % (m+1) = 0
        · simp [step,hz,hOne]
        by_cases he : n % (m+1) = m
        · simp [step,he,h0]
        have hr : n % (m+1) < m := by omega
        simp [step,hz,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt (show n%(m+1)+1 < m+1 by omega)]
    intro P h
    simpa only [cycle,id_eq] using h.2.2.2.2 step id (fun _ => 0) (hstep P h) (idS P h) h.1

private def step (x : ℕ) := if (x+4)%10 = 0 then 4*x+4 else x+1
private def base (q : ℕ) := 20*4^q-12
private def g (n : ℕ) := base (n/9) + n%9

private lemma stepS : InS step := by
  have shift : InS (fun x : ℕ => x+4) := add idS (constS 4)
  have quad : InS (fun x : ℕ => 4*x+4) := by
    have h := add (add (add idS idS) (add idS idS)) (constS 4)
    convert h using 1
    ext n
    dsimp
    omega
  exact branch (compose (remS 10 (by decide)) shift) quad succS

private lemma base_add (q : ℕ) : base q + 12 = 20*4^q := by
  have : 0 < (4:ℕ)^q := by positivity
  unfold base
  omega

private lemma base_mod (q : ℕ) : base q % 10 = 8 := by
  have := base_add q
  omega

private lemma g_succ (n : ℕ) : g (n+1) = step (g n) := by
  have hq := Nat.div_add_mod n 9
  have hr := Nat.mod_lt n (by decide : 0<9)
  have hbase := base_mod (n/9)
  unfold g step
  by_cases he : n%9 = 8
  · have A : (n+1)/9 = n/9 + 1 := by omega
    have B : (n+1)%9 = 0 := by omega
    have C : (base (n/9)+n%9+4)%10 = 0 := by omega
    simp only [A,B,add_zero,C,if_true]
    have H := base_add (n/9+1)
    rw [pow_succ] at H
    have := base_add (n/9)
    omega
  · have A : (n+1)/9 = n/9 := by omega
    have B : (n+1)%9 = n%9+1 := by omega
    have C : (base (n/9)+n%9+4)%10 ≠ 0 := by omega
    rw [A,B,if_neg C]
    omega

private lemma gS : InS g := by
  have form (n : ℕ) : step^[n] 8 = g n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,g_succ]
  intro P h
  simpa only [id_eq,form] using h.2.2.2.2 step id (fun _ => 8) (stepS P h) (idS P h) (constS 8 P h)

private lemma g_gt (n : ℕ) : n < g n := by
  have big (q : ℕ) : 9*q+12 < 20*4^q := by
    induction q with
    | zero => decide
    | succ q ih => rw [pow_succ]; omega
  have := big (n/9)
  have := base_add (n/9)
  have := Nat.div_add_mod n 9
  unfold g
  omega

private lemma drop {m n : ℕ} (hmn : m < n) (hr : m%9=n%9) :
    padicValNat 3 (g n - g m) + 1 = padicValNat 3 (n-m) := by
  let q := m/9
  let k := n/9-q
  have hq : q < n/9 := by dsimp [q]; omega
  have hk : 0 < k := Nat.sub_pos_of_lt hq
  have hsum : n/9 = q+k := by dsimp [k]; omega
  have hd : n-m = 9*k := by
    have := Nat.div_add_mod n 9
    have := Nat.div_add_mod m 9
    dsimp [k,q]
    omega
  have hpow : 1 < (4:ℕ)^k := Nat.one_lt_pow (by omega) (by decide)
  have hx : g n - g m = (20 * 4^q) * (4^k-1) := by
    have b₁ := base_add (n/9)
    rw [hsum,pow_add] at b₁
    have b₂ := base_add q
    have mp := Nat.sub_add_cancel hpow.le
    have mul := congrArg (fun a : ℕ => (20*4^q)*a) mp
    simp only [Nat.mul_add,Nat.mul_one] at mul
    unfold g
    change base (n/9) + n%9 - (base q + m%9) = _
    rw [hr,hsum]
    rw [← Nat.mul_assoc] at b₁
    omega
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have lte := padicValNat.pow_sub_pow (p:=3) (x:=4) (y:=1) (by decide) (by decide) (by decide) (by decide) hk.ne'
  have hval : padicValNat 3 (4^k-1) = 1+padicValNat 3 k := by simpa using lte
  have v20 : padicValNat 3 20 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have v4 : padicValNat 3 4 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have v9 : padicValNat 3 9 = 2 := by
    change padicValNat 3 (3^2) = 2
    rw [padicValNat.pow,padicValNat_self,mul_one]
  rw [hx,hd,padicValNat.mul (by positivity) (Nat.sub_pos_of_lt hpow).ne',
    padicValNat.mul (by decide : 20 ≠ 0) (by positivity),
    padicValNat.mul (by decide : 9 ≠ 0) hk.ne',padicValNat.pow,hval,v20,v4,v9]
  omega

private def orbit (n : ℕ) := g^[n] 0

private lemma orbit_succ (n : ℕ) : orbit (n+1) = g (orbit n) := Function.iterate_succ_apply' .. 

end OMA.IterationProof

open OMA.IterationProof OMA.S_mo_297952 in
theorem OMA.solution : type_of% @OMA.S_mo_297952.main := by
  refine ⟨fun n => orbit n % 9,compose (remS 9 (by decide)) ?_,⟨8,fun n => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 9))⟩,?_⟩
  · intro P h
    exact h.2.2.2.2 g id (fun _ => 0) (gS P h) (idS P h) h.1
  · rintro ⟨N,p,hp,period⟩
    have inc : StrictMono orbit := strictMono_nat_of_lt_succ fun n => by rw [orbit_succ]; exact g_gt _
    let val := fun n => padicValNat 3 (orbit (n+p) - orbit n)
    have descent (n : ℕ) (hn : N ≤ n) : val (n+1) + 1 = val n := by
      have E := drop (inc (show n < n+p by omega)) (period n hn).symm
      simpa only [val,show n+1+p = n+p+1 by omega,orbit_succ] using E
    have count (k : ℕ) : val (N+k) + k = val N := by
      induction k with
      | zero => simp
      | succ k ih =>
        have := descent (N+k) (by omega)
        change val (N+k+1) + (k+1) = val N
        omega
    have := count (val N + 1)
    omega
