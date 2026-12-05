import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1

/-! # Five possible simple suppliers of three in the terminal-13 branch -/

-- Credit: @manolosake. The parent and the five possible source values are due to
-- @MacChan1203 (notes #222744 and #224098). The proof uses @adammcarter's
-- forest estimates, @yuka30240's five-power reduction, and @SebastianSzturo's
-- terminal-13 observation (#246261). Each finite weight table is kernel checked.
-- In the terminal-13 case the five possible sources all require a second
-- simple prime. If the source is 59, then 37 is present and this second
-- prime is at least 8731 (desk notes #258907, #260707 and #262852).

namespace FiveNamedSourceEstimate

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem root_index_form {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (leaf : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
    ∃ k j : ℕ, 1 ≤ k ∧ Odd (k+j) ∧ q+1 = 2^k*5^j := by
  obtain ⟨k, j, he⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega : q+1 ≠ 0) leaf
  refine ⟨k, j, ?_, ?_, he⟩
  · by_contra h
    have hk : k = 0 := by omega
    have ho := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    have hf := Nat.odd_iff.mp ((by decide : Odd (5 : ℕ)).pow (n := j))
    simp only [hk, pow_zero, one_mul] at he
    omega
  · by_contra h
    have heven : Even (k+j) := Nat.not_odd_iff_even.mp h
    obtain ⟨m, hm⟩ := heven
    have modEq : q+1 ≡ 1 [MOD 3] := calc
      q+1 = 2^k*5^j := he
      _ ≡ 2^k*2^j [MOD 3] := (Nat.ModEq.refl _).mul ((by decide : 5 ≡ 2 [MOD 3]).pow j)
      _ = 2^(k+j) := (pow_add _ _ _).symm
      _ = (2^2)^m := by rw [hm, ← pow_mul]; congr 1; omega
      _ ≡ 1^m [MOD 3] := (by decide : 2^2 ≡ 1 [MOD 3]).pow m
      _ = 1 := one_pow m
    have d : 3 ∣ q := Nat.dvd_of_mod_eq_zero (by change (q+1)%3=1%3 at modEq; omega)
    exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp d).symm

private theorem parent_form {q r : ℕ} (pq : q.Prime) (hq : q ≠ 2) (pr : r.Prime)
    (hr : r ≠ 2) (hd : r ∣ 1+q) : ∃ t : ℕ, 0 < t ∧ 1+q = 2*t*r := by
  obtain ⟨u,hu⟩ := pq.odd_of_ne_two hq
  have he : 2 ∣ 1+q := ⟨u+1, by omega⟩
  obtain ⟨k,hk⟩ := hd
  rw [hk] at he
  have hnr : ¬ 2 ∣ r := fun h => hr ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp h).symm
  obtain ⟨t,ht⟩ := (Nat.prime_two.dvd_mul.mp he).resolve_left hnr
  refine ⟨t, ?_, by rw [hk, ht]; ring⟩
  by_contra! ht0
  simp [show t=0 by omega] at ht
  simp [ht] at hk

theorem five_small_supplier_unseeded_edge {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p))
    (qP : q ∈ P) (q3 : 3 ∣ q+1) (qlarge : 4<q)
    (two_seed : ¬q ∣ 2^a+1) (five_seed : ¬q ∣ 1+5^e)
    (only : ∀ p ∈ P, 3 ∣ p+1 → p=q) :
    ∃ p ∈ P, ∃ k : ℕ, p+1=q*k ∧ k%6=4 ∧ 4*q-1≤p := by
  obtain ⟨qp,q2⟩ := prime q qP
  have rhs : q ∣ 2^(a+1)*5^e*(∏ p ∈ P, p) :=
    (Finset.dvd_prod_of_mem (fun p => p) qP).mul_left _
  rw [←balance] at rhs
  rcases qp.dvd_mul.mp rhs with seed | product
  · rcases qp.dvd_mul.mp seed with d | d
    · exact (two_seed d).elim
    · exact (five_seed d).elim
  obtain ⟨p,hp,div⟩ := (Prime.dvd_finsetProd_iff qp.prime _).mp product
  obtain ⟨pp,p2⟩ := prime p hp
  have p3 : p≠3 := by
    intro h
    subst p
    have le := Nat.le_of_dvd (by decide : 0<3+1) div
    omega
  have diff : p≠q := by
    intro h
    subst p
    have d : q ∣ 1 := by simpa using Nat.dvd_sub div (dvd_refl q)
    exact qp.not_dvd_one d
  have nz3 : p%3 ≠ 0 := fun h => p3
    (((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero h)).symm)
  have not3 : ¬3 ∣ p+1 := fun d => diff (only p hp d)
  have p6 : p%6=1 := by
    have mod3 : p%3=1 := by omega
    have classify : ∀ z : Fin 6, z.val%2=1 → z.val%3=1 → z.val=1 := by decide
    exact classify ⟨p%6,Nat.mod_lt _ (by decide)⟩
      ((Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)).trans (Nat.odd_iff.mp (pp.odd_of_ne_two p2)))
      ((Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)).trans mod3)
  have q6 : q%6=5 := by have := Nat.odd_iff.mp (qp.odd_of_ne_two q2); omega
  obtain ⟨k,hk⟩ := div
  have mod6 : (p+1)%6=(q%6*(k%6))%6 := by rw [hk,Nat.mul_mod]
  rw [q6] at mod6
  have k6 : k%6=4 := by omega
  have lo := Nat.mul_le_mul_left q (show 4≤k by omega)
  refine ⟨p,hp,k,hk,k6,?_⟩
  rw [Nat.mul_comm q 4,←hk] at lo
  omega

theorem five_small_supplier_edge {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p))
    (even_a : Even a) (even_e : Even e)
    (qP : q ∈ P) (q3 : 3 ∣ q+1) (q4 : q%4=3)
    (only : ∀ p ∈ P, 3 ∣ p+1 → p=q) :
    ∃ p ∈ P, ∃ k : ℕ, p+1=q*k ∧ k%6=4 ∧ 4*q-1≤p := by
  obtain ⟨qp,q2⟩ := prime q qP
  have qlarge : 4<q := by have := qp.two_le; omega
  have no_seed (b j : ℕ) (even : Even j) : ¬q ∣ 1+b^j := by
    intro d
    have := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.mod_four_of_dvd_one_add_pow_even
      qp q2 even d
    omega
  have no_two : ¬q ∣ 2^a+1 := by
    simpa only [Nat.add_comm 1 (2^a)] using no_seed 2 a even_a
  exact five_small_supplier_unseeded_edge prime balance qP q3 qlarge no_two (no_seed 5 e even_e) only

private theorem cycle29 {x : ZMod 29} {d : ℕ} (period : x^d=1) (j : ℕ) :
    x^j=x^(j%d) := by
  calc
    x^j = x^(j%d+d*(j/d)) := congrArg (fun i : ℕ => x^i) (Nat.mod_add_div j d).symm
    _ = _ := by rw [pow_add,pow_mul,period,one_pow,mul_one]

theorem five_small_supplier29_edge {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p))
    (even_e : Even e) (mem : 29 ∈ P)
    (only : ∀ p ∈ P, 3 ∣ p+1 → p=29) :
    ∃ p ∈ P, ∃ k : ℕ, p+1=29*k ∧ k%6=4 ∧ 115≤p := by
  apply five_small_supplier_unseeded_edge prime balance mem (by decide) (by decide) _ _ only
  · intro div
    have zero := (ZMod.natCast_eq_zero_iff (2^a+1) 29).mpr div
    push_cast at zero
    rw [cycle29 (show (2:ZMod 29)^28=1 by decide +kernel) a] at zero
    have table : ∀ i : Fin 28, (2:ZMod 29)^i.val+1=0 → i.val=14 := by decide +kernel
    have exponent := table ⟨a%28,Nat.mod_lt _ (by decide)⟩ zero
    have lift := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul
      (z := 2) (e0 := 14) (e := a) exponent
    have forced : 113 ∣ 2^a+1 := by rw [Nat.add_comm]; exact (show 113 ∣ 1+2^14 by decide).trans lift
    have hK (p : ℕ) (hp : p.Prime) (h : p ∣ 5^e) : p ∈ ({5} : Finset ℕ) :=
      Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp (hp.dvd_of_dvd_pow h))
    have fromTwo := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts prime hK balance).2.1
    have mem113 := fromTwo 113 (by decide) (by decide) (by decide) forced
    have conflict := only 113 mem113 (by decide)
    norm_num at conflict
  · intro div
    have zero := (ZMod.natCast_eq_zero_iff (1+5^e) 29).mpr div
    push_cast at zero
    rw [cycle29 (show (5:ZMod 29)^14=1 by decide +kernel) e] at zero
    have table : ∀ i : Fin 14, i.val%2=0 → 1+(5:ZMod 29)^i.val≠0 := by decide +kernel
    exact table ⟨e%14,Nat.mod_lt _ (by decide)⟩
      ((Nat.mod_mod_of_dvd e (by decide : 2 ∣ 14)).trans (Nat.even_iff.mp even_e)) zero

private theorem first_or_later {q p k first cutoff : ℕ}
    (prime : p.Prime) (succ : p+1=q*k) (class_k : k%6=4)
    (small : ∀ i : Fin cutoff, i.val%6=4 → (q*i.val-1).Prime → q*i.val-1=first) :
    p=first ∨ q*cutoff-1≤p := by
  have repr : q*k-1=p := by omega
  by_cases lt : k<cutoff
  · exact Or.inl (repr.symm.trans (small ⟨k,lt⟩ class_k (repr.symm ▸ prime)))
  · rw [←repr]
    exact Or.inr (Nat.sub_le_sub_right (Nat.mul_le_mul_left q (by omega : cutoff≤k)) 1)

theorem five_named_supplier_gaps {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p))
    (even_a : Even a) (even_e : Even e) (qP : q ∈ P)
    (candidates : q=11 ∨ q=23 ∨ q=29 ∨ q=47 ∨ q=59)
    (only : ∀ p ∈ P, 3 ∣ p+1 → p=q) :
    ∃ p ∈ P, ∃ k : ℕ, p+1=q*k ∧ k%6=4 ∧
      ((q=11 ∧ (p=43 ∨ 109≤p)) ∨ (q=23 ∧ (p=229 ∨ 367≤p)) ∨
       (q=29 ∧ (p=463 ∨ 811≤p)) ∨ (q=47 ∧ (p=751 ∨ 1033≤p)) ∨
       (q=59 ∧ (p=1297 ∨ 2713≤p))) := by
  have edge : ∃ p ∈ P, ∃ k : ℕ, p+1=q*k ∧ k%6=4 ∧ 4*q-1≤p := by
    by_cases special : q=29
    · subst q
      exact five_small_supplier29_edge prime balance even_e qP only
    · exact five_small_supplier_edge prime balance even_a even_e qP (by omega) (by omega) only
  obtain ⟨p,hp,k,succ,cl,_⟩ := edge
  have pp := (prime p hp).1
  refine ⟨p,hp,k,succ,cl,?_⟩
  rcases candidates with rfl|rfl|rfl|rfl|rfl
  · exact Or.inl ⟨rfl,first_or_later (cutoff:=10) pp succ cl (by decide +kernel)⟩
  · exact Or.inr (Or.inl ⟨rfl,first_or_later (cutoff:=16) pp succ cl (by decide +kernel)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,first_or_later (cutoff:=28) pp succ cl (by decide +kernel)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,first_or_later (cutoff:=22) pp succ cl (by decide +kernel)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,first_or_later (cutoff:=46) pp succ cl (by decide +kernel)⟩)))

set_option maxRecDepth 8192 in
theorem five_terminal_supplier59_gap {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p))
    (even_a : Even a) (terminal : e%4=2) (mem : 59 ∈ P)
    (only : ∀ p ∈ P, 3 ∣ p+1 → p=59) :
    ∃ p ∈ P, ∃ k : ℕ, p+1=59*k ∧ k%6=4 ∧
      ((p=4483 ∧ 19 ∈ P ∧ 37 ∉ P) ∨ 8731≤p) := by
  have even_e : Even e := Nat.even_iff.mpr (by omega)
  obtain ⟨p,hp,k,hk,cl,lo⟩ :=
    five_small_supplier_edge prime balance even_a even_e mem (by decide) (by decide) only
  have hK (r : ℕ) (pr : r.Prime) (d : r ∣ 5^e) : r ∈ ({5} : Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_five).mp (pr.dvd_of_dvd_pow d))
  obtain ⟨close,_,unique,_,_,sq,fromFive,noShift⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts prime hK balance
  have d13 : 13 ∣ 1+5^e :=
    (show 13 ∣ 1+5^2 by decide).trans
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (e0:=2) terminal)
  have h13 := fromFive 13 (by decide) (by decide) (by decide) d13
  have lift (r : ℕ) (dvd : r ∣ k) : r ∣ p+1 := hk ▸ dvd_mul_of_dvd_right dvd 59
  have ex7 : ¬7 ∣ k := by
    intro h
    have := unique 7 (by decide) (by decide) (by decide) p hp 13 h13 (lift 7 h) (by decide)
    omega
  have ex13 : ¬13 ∣ k := fun h =>
    noShift 13 (by decide) (by decide) (by decide) d13 p hp (lift 13 h)
  have ex59 : ¬59 ∣ k := by
    intro h
    apply sq 59 (by decide) (by decide) (by decide) p hp
    rw [hk]
    exact Nat.mul_dvd_mul_left 59 h
  have other (r : ℕ) (pr : r.Prime) (r2 : r ≠ 2) (r5 : r ∉ ({5} : Finset ℕ))
      (r59 : r ≠ 59) (three : 3 ∣ r+1) : ¬r ∣ k := fun h =>
    r59 (only r (close r pr r2 r5 p hp (lift r h)) three)
  have pp := (prime p hp).1
  refine ⟨p,hp,k,hk,cl,?_⟩
  by_cases small : k<148
  · -- Every other surviving cofactor produces a multiple of a listed proper divisor.
    let divisors : List ℕ := [5,7,11,13,17,19,23,71]
    have check_k : ∀ i : Fin 148, i.val%6=4 → ¬7 ∣ i.val → ¬11 ∣ i.val → ¬13 ∣ i.val →
        ¬23 ∣ i.val → ¬59 ∣ i.val → ¬71 ∣ i.val →
        divisors.all (fun d => decide (¬d ∣ 59*i.val-1)) = true → i.val=76 := by decide +kernel
    have repr : 59*k-1=p := by omega
    have passes : divisors.all (fun d => decide (¬d ∣ 59*k-1)) = true := by
      apply List.all_eq_true.mpr
      intro d hd
      apply decide_eq_true
      intro factor
      have all_bounds : divisors.all (fun v => decide (2≤v ∧ v≤71)) = true := by decide +kernel
      have limits : 2≤d ∧ d≤71 := of_decide_eq_true (List.all_eq_true.mp all_bounds d hd)
      have size : 235≤p := lo
      rcases (Nat.dvd_prime pp).mp (repr ▸ factor) with one | eq <;> omega
    have k76 := check_k ⟨k,small⟩ cl ex7 (other 11 (by decide) (by decide) (by decide)
      (by decide) (by decide)) ex13 (other 23 (by decide) (by decide) (by decide) (by decide)
      (by decide)) ex59 (other 71 (by decide) (by decide) (by decide) (by decide) (by decide)) passes
    change k=76 at k76
    have eq : p=4483 := by omega
    have div19 : 19 ∣ p+1 := by rw [eq]; decide
    have h19 := close 19 (by decide) (by decide) (by decide) p hp div19
    refine Or.inl ⟨eq,h19,?_⟩
    intro h37
    have bad := unique 19 (by decide) (by decide) (by decide) p hp 37 h37 div19 (by decide)
    omega
  · exact Or.inr (by omega)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem five_named_source_witness {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (five_absent : 5 ∉ P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (a_min : 20≤a) (e_min : 41≤e) (even_a : Even a) (terminal : e%4=2) :
    ∃ q ∈ P, ∃ p ∈ P, ∃ k : ℕ, 3 ∣ q+1 ∧ p+1=q*k ∧ k%6=4 ∧
      ((q=11 ∧ (p=43 ∨ 109≤p)) ∨ (q=23 ∧ (p=229 ∨ 367≤p)) ∨
       (q=29 ∧ (p=463 ∨ 811≤p)) ∨ (q=47 ∧ (p=751 ∨ 1033≤p)) ∨
       (q=59 ∧ 37 ∈ P ∧ 8731≤p)) := by
  -- For an ordinary prime the default chain weight gives a telescoping upper bound.

  let potential (p : ℕ) : ℚ := if 2 < p then (p:ℚ)/((p:ℚ)-1) else 1

  let abundance (q : ℕ) : ℚ := ((q:ℚ)+1)/q

  let terminalFactor (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)

  have potential_ge_one (p : ℕ) : 1 ≤ potential p := by
    unfold potential
    split
    · have hx : 2 < (p:ℚ) := by exact_mod_cast (show 2 < p by assumption)
      apply (le_div_iff₀ (by linarith)).mpr
      linarith
    · rfl

  have charge_eq {q : ℕ} (h : 2 < q) :
      abundance q * potential q = terminalFactor q := by
    have hq : (2:ℚ) < q := by exact_mod_cast h
    simp only [abundance, potential, if_pos h, terminalFactor]
    field_simp

  let maxList (b : ℚ) (xs : List ℚ) : ℚ := xs.foldr max b

  have maxList_base (b : ℚ) (xs : List ℚ) : b ≤ maxList b xs := by
    induction xs with
    | nil => exact le_rfl
    | cons x xs ih => exact ih.trans (le_max_right ..)

  have le_maxList_of_mem {x b : ℚ} {xs : List ℚ} (h : x ∈ xs) :
      x ≤ maxList b xs := by
    induction xs with
    | nil => simp at h
    | cons y ys ih =>
      rcases List.mem_cons.mp h with rfl | hy
      · exact le_max_left ..
      · exact (ih hy).trans (le_max_right ..)

  let primeParent (r i : ℕ) : ℕ := 2*(i+1)*r-1

  let parentTail (K r : ℕ) : ℚ :=
    let n := (2*((K:ℚ)+1)*r)
    n/(n-2)

  let windowValue (permitted : ℕ → Bool) (K : ℕ) (w : ℕ → ℚ) (r : ℕ) : ℚ :=
    maxList (parentTail K r) ((List.range K).map fun i =>
      let q := primeParent r i
      if permitted q then abundance q * w q else 1)

  have charge_le_at_floor {q r : ℕ} (hq : 2 < q) (hr : 2 < r)
      (hqr : 2*r ≤ 1+q) : abundance q*potential q ≤ potential r := by
    have hq' : (2:ℚ)<q := by exact_mod_cast hq
    have hr' : (2:ℚ)<r := by exact_mod_cast hr
    have hqr' : 2*(r:ℚ)≤1+q := by exact_mod_cast hqr
    simp only [abundance, potential, if_pos hq, if_pos hr]
    have hz : (q:ℚ)≠0 := by linarith
    field_simp
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith

  have tail_dominates {q r K : ℕ} (hq : 2<q) (hr : 2<r)
      (h : 2*(K+1)*r ≤ 1+q) : abundance q*potential q ≤ parentTail K r := by
    have hq' : (2:ℚ)<q := by exact_mod_cast hq
    have hr' : (2:ℚ)<r := by exact_mod_cast hr
    have he : 2*((K:ℚ)+1)*r ≤ 1+q := by exact_mod_cast h
    have hk : 0 ≤ (K:ℚ)*r := by positivity
    have hz : (q:ℚ)≠0 := by linarith
    have id : abundance q*potential q = ((q:ℚ)+1)/((q:ℚ)-1) := by
      simp only [abundance, potential, if_pos hq]
      field_simp
    simp only [id, parentTail]
    apply (div_le_div_iff₀ (by linarith) (by nlinarith)).mpr
    nlinarith

  have parent_window_bound (P : ℕ → Bool) (K : ℕ) (w : ℕ → ℚ)
      (hle : ∀ n, w n ≤ potential n) {q r : ℕ}
      (pq : q.Prime) (oq : q ≠ 2) (pr : r.Prime) (orr : r ≠ 2)
      (hd : r ∣ 1+q) (hp : P q = true) : abundance q*w q ≤ windowValue P K w r := by
    have q2 : 2 < q := by have h := pq.two_le; omega
    have r2 : 2 < r := by have h := pr.two_le; omega
    obtain ⟨t,ht,he⟩ := parent_form pq oq pr orr hd
    by_cases h : t ≤ K
    · have hi : t-1 < K := by omega
      have he' : primeParent r (t-1) = q := by
        simp only [primeParent, show t-1+1=t by omega]
        omega
      apply le_maxList_of_mem
      apply List.mem_map.mpr
      refine ⟨t-1, List.mem_range.mpr hi, ?_⟩
      simp only [he', hp, if_true]
    · apply (mul_le_mul_of_nonneg_left (hle q) (by unfold abundance; positivity)).trans
      apply (tail_dominates q2 r2 (K := K) ?_).trans (maxList_base ..)
      rw [he]
      exact Nat.mul_le_mul_right r (by omega)

  let profileWeight (rows : List (ℕ × ℕ × ℚ)) (p : ℕ) : ℚ :=
    match rows.find? (fun e => e.1 == p) with
    | some e => e.2.2
    | none => potential p

  let permittedParent (c : ℕ) (D : Finset ℕ) (q : ℕ) : Bool :=
    decide (¬q ∣ c ∧ q ∉ D) &&
      (List.range 31).all (fun i => decide (q ≤ i+2 ∨ ¬(i+2) ∣ q))

  have permittedParent_of_prime {q c : ℕ} {D : Finset ℕ} (hp : q.Prime)
      (hc : ¬q ∣ c) (hD : q ∉ D) : permittedParent c D q = true := by
    simp only [permittedParent, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨hc, hD⟩, ?_⟩
    intro i _
    by_cases hi : q ≤ i+2
    · exact Or.inl hi
    · refine Or.inr fun hd => ?_
      rcases (Nat.dvd_prime hp).mp hd with e | e <;> omega

  have child_size {q r : ℕ} (pq : q.Prime) (oq : q ≠ 2)
      (pr : r.Prime) (orr : r ≠ 2) (h : r ∣ 1+q) : 2*r ≤ 1+q := by
    simpa only [Nat.add_comm 1 q] using
      two_mul_le pr orr pq oq (by simpa only [Nat.add_comm 1 q] using h)

  let fiveProfileOK (P : ℕ → Bool) (rows : List (ℕ × ℕ × ℚ)) : Bool :=
    rows.all fun e => decide (1 ≤ e.2.2 ∧ e.2.2 ≤ potential e.1 ∧
      (e.1 ≠ 13 → windowValue P e.2.1 (profileWeight rows) e.1 ≤ e.2.2))

  have fiveProfile_bounds {P : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)}
      (h : fiveProfileOK P rows = true) (p : ℕ) :
      1 ≤ profileWeight rows p ∧ profileWeight rows p ≤ potential p := by
    unfold profileWeight
    cases he : rows.find? (fun e => e.1 == p) with
    | none => exact ⟨potential_ge_one _,le_rfl⟩
    | some e =>
      have eq : e.1 = p := by
        simpa using List.find?_some (p := fun e : ℕ × ℕ × ℚ => e.1 == p) he
      have hv := List.all_eq_true.mp h e (List.mem_of_find?_eq_some he)
      simp only [decide_eq_true_eq] at hv
      exact ⟨hv.1,eq ▸ hv.2.1⟩

  have fiveProfile_child {P : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)}
      (h : fiveProfileOK P rows = true) {q r : ℕ}
      (pq : q.Prime) (oq : q ≠ 2) (pr : r.Prime) (orr : r ≠ 2)
      (div : r ∣ 1+q) (permitted : P q = true) (no13 : ¬13 ∣ 1+q) :
      abundance q*profileWeight rows q ≤ profileWeight rows r := by
    have lepot (x : ℕ) := (fiveProfile_bounds h x).2
    have r13 : r ≠ 13 := fun eq => no13 (eq ▸ div)
    cases he : rows.find? (fun e => e.1 == r) with
    | none =>
      have key : profileWeight rows r = potential r := by simp only [profileWeight,he]
      rw [key]
      apply (mul_le_mul_of_nonneg_left (lepot q) (by unfold abundance; positivity)).trans
      apply charge_le_at_floor (by have := pq.two_le; omega) (by have := pr.two_le; omega)
      exact child_size pq oq pr orr div
    | some e =>
      have eq : e.1 = r := by
        simpa using List.find?_some (p := fun e : ℕ × ℕ × ℚ => e.1 == r) he
      have hv := List.all_eq_true.mp h e (List.mem_of_find?_eq_some he)
      simp only [decide_eq_true_eq] at hv
      have hb := parent_window_bound P e.2.1 (profileWeight rows) lepot pq oq pr orr div permitted
      have key : profileWeight rows r = e.2.2 := by simp only [profileWeight,he]
      rw [key]
      exact hb.trans (eq ▸ hv.2.2 (fun same => r13 (eq.symm.trans same)))

  let fiveRootTailLoss : ℚ := 4*(5/(4*(2:ℚ)^14)+1/(4*(5:ℚ)^6))

  have abundance_eq_one_add_inv {p : ℕ} (pos : 0<p) :
      abundance p = 1+1/(p:ℚ) := by
    unfold abundance
    rw [add_div,div_self (by exact_mod_cast pos.ne')]

  have five_weighted_leaf_bound {allowed : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)}
      (checked : fiveProfileOK allowed rows = true) {a e : ℕ} {P : Finset ℕ}
      (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
      (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
        2^(a+1)*5^e*(∏ p ∈ P, p))
      (permitted : ∀ p ∈ P, allowed p = true)
      (no13 : ∀ p ∈ P, ¬13 ∣ 1+p) :
      ∃ L : Finset ℕ, L ⊆ P ∧
        (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) ∧
        (2:ℚ) ≤ (1+1/(2:ℚ)^a)*((1+(5:ℚ)^e)/(5:ℚ)^e)*
          ∏ q ∈ L, abundance q*profileWeight rows q := by
    let β (p : ℕ) := abundance p*profileWeight rows p
    have hB (p : ℕ) (hp : p ∈ P) :
        1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
      have bounds := fiveProfile_bounds checked p
      have p2 : 2<p := by have := (prime p hp).1.two_le; have := (prime p hp).2; omega
      have apos : 0≤abundance p := by unfold abundance; positivity
      constructor
      · rw [← abundance_eq_one_add_inv (prime p hp).1.pos]
        exact le_mul_of_one_le_right apos bounds.1
      · change abundance p*profileWeight rows p ≤ terminalFactor p
        rw [← charge_eq p2]
        exact mul_le_mul_of_nonneg_left bounds.2 apos
    have h4 (p : ℕ) (hp : p ∈ P) (r : ℕ) (hr : r ∈ P) (div : r ∣ p+1) :
        (1+1/(r:ℚ))*β p ≤ β r := by
      have step := fiveProfile_child checked (prime p hp).1 (prime p hp).2
        (prime r hr).1 (prime r hr).2 (by simpa [Nat.add_comm] using div)
        (permitted p hp) (no13 p hp)
      have nonneg : 0≤abundance r := by unfold abundance; positivity
      have scaled := mul_le_mul_of_nonneg_left step nonneg
      simpa only [β,abundance_eq_one_add_inv (prime r hr).1.pos] using scaled
    obtain ⟨L,sub,leaves,bound⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.master_gen prime
        (fun c cp div => Finset.mem_singleton.mpr
          ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_five).mp (cp.dvd_of_dvd_pow div))) (by positivity) balance β hB
        (fun p hp r hr div _ _ => h4 p hp r hr div)
    refine ⟨L,sub,?_,?_⟩
    · intro q hq c cp odd div
      exact Finset.mem_singleton.mp (leaves q hq c cp odd div)
    · simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,β] using bound

  -- All candidate roots lie in a finite rectangle or in one of two bounded tails.

  let rootWeight (rows : List (ℕ × ℕ × ℚ)) (q : ℕ) : ℚ :=
    abundance q * profileWeight rows q

  let fiveProfileRootFactor (rows : List (ℕ × ℕ × ℚ)) (i j : ℕ) : ℚ :=
    let p := 2^i*5^j-1
    if Odd (i+j) then
      if p≤2000 then
        if p.Prime then rootWeight rows p else 1
      else if permittedParent 1 ∅ p then terminalFactor p else 1
    else 1

  let fiveProfileRootRectangle (rows : List (ℕ × ℕ × ℚ)) : ℚ :=
    ∏ i ∈ Finset.Icc 1 14, ∏ j ∈ Finset.range 7, fiveProfileRootFactor rows i j

  have rootWeight_nonneg {allowed : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)} (checked : fiveProfileOK allowed rows = true) (q : ℕ) : 0 ≤ rootWeight rows q :=
    mul_nonneg (by unfold abundance; positivity)
      (zero_le_one.trans (fiveProfile_bounds checked q).1)

  have rootWeight_one {allowed : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)} (checked : fiveProfileOK allowed rows = true) {q : ℕ} (hq : 0 < q) : 1 ≤ rootWeight rows q := by
    have pos : (0 : ℚ) < q := by exact_mod_cast hq
    apply one_le_mul_of_one_le_of_one_le _ (fiveProfile_bounds checked q).1
    unfold abundance
    exact (one_le_div pos).mpr (by linarith)

  have rootWeight_le {allowed : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)} (checked : fiveProfileOK allowed rows = true) {q : ℕ} (hq : 2 < q) : rootWeight rows q ≤ terminalFactor q := by
    rw [← charge_eq hq]
    exact mul_le_mul_of_nonneg_left (fiveProfile_bounds checked q).2
      (by unfold abundance; positivity)

  have rootFactor_one {allowed : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)} (checked : fiveProfileOK allowed rows = true) (k j : ℕ) : 1 ≤ fiveProfileRootFactor rows k j := by
    unfold fiveProfileRootFactor
    dsimp only
    split_ifs with ho hcut hp
    · exact rootWeight_one checked hp.pos
    · rfl
    · unfold terminalFactor
      have h : (1 : ℚ) < ↑(2^k*5^j-1 : ℕ) := by exact_mod_cast (by omega : 1 < 2^k*5^j-1)
      exact (one_le_div (by linarith)).mpr (by linarith)
    · rfl
    · rfl

  have rootWeight_le_factor {allowed : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)} (checked : fiveProfileOK allowed rows = true) {q k j : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
      (ho : Odd (k+j)) (he : q+1 = 2^k*5^j) : rootWeight rows q ≤ fiveProfileRootFactor rows k j := by
    have ep : 2^k*5^j-1=q := by omega
    have allowed := permittedParent_of_prime (c:=1) (D:=∅) hq hq.not_dvd_one (by simp)
    simp only [fiveProfileRootFactor, ep, if_pos ho, if_pos hq, allowed, if_true]
    split
    · exact le_rfl
    · exact rootWeight_le checked (lt_of_le_of_ne hq.two_le hq2.symm)

  have rectangle_root_product {allowed : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)} (checked : fiveProfileOK allowed rows = true) (S : Finset ℕ) (K J : ℕ → ℕ)
      (hp : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
      (index : ∀ q ∈ S, 1 ≤ K q ∧ K q ≤ 14 ∧ J q < 7 ∧
        Odd (K q + J q) ∧ q+1=2^(K q)*5^(J q)) :
      ∏ q ∈ S, rootWeight rows q ≤ fiveProfileRootRectangle rows := by
    classical
    let key (q : ℕ) := (K q, J q)
    let F (x : ℕ × ℕ) := fiveProfileRootFactor rows x.1 x.2
    have inj : ∀ q ∈ S, ∀ r ∈ S, key q = key r → q=r := by
      intro q hq r hr eq
      have hk : K q = K r := congrArg Prod.fst eq
      have hj : J q = J r := congrArg Prod.snd eq
      have e := (index q hq).2.2.2.2
      rw [hk, hj, ← (index r hr).2.2.2.2] at e
      omega
    have sub : S.image key ⊆ (Finset.Icc 1 14) ×ˢ (Finset.range 7) := by
      intro x hx
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨(index q hq).1, (index q hq).2.1⟩,
        Finset.mem_range.mpr (index q hq).2.2.1⟩
    calc
      _ ≤ ∏ q ∈ S, F (key q) := Finset.prod_le_prod (fun q _ => rootWeight_nonneg checked q)
        (fun q hq => rootWeight_le_factor checked (hp q hq).1 (hp q hq).2
          (index q hq).2.2.2.1 (index q hq).2.2.2.2)
      _ = ∏ x ∈ S.image key, F x := (Finset.prod_image inj).symm
      _ ≤ ∏ x ∈ (Finset.Icc 1 14) ×ˢ (Finset.range 7), F x :=
        Finset.prod_le_prod_of_subset_of_one_le sub
          (fun x _ => zero_le_one.trans (rootFactor_one checked x.1 x.2)) (fun x _ _ => rootFactor_one checked x.1 x.2)
      _ = _ := Finset.prod_product _ _ F

  let fiberCap (j : ℕ) : ℚ :=
    let u : ℕ := 2^14*5^j
    (u : ℚ)/((u : ℚ)-2)

  have large_first_index_product {allowed : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)} (checked : fiveProfileOK allowed rows = true) (S : Finset ℕ) (K J : ℕ → ℕ)
      (hp : ∀ q ∈ S, 2 < q)
      (index : ∀ q ∈ S, 14 < K q ∧ J q < 7 ∧ q+1=2^(K q)*5^(J q)) :
      ∏ q ∈ S, rootWeight rows q ≤ ∏ j ∈ Finset.range 7, fiberCap j := by
    classical
    rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.range 7) (g := J)
      (fun q hq => Finset.mem_range.mpr (index q hq).2.1) (rootWeight rows)]
    refine Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun q _ => rootWeight_nonneg checked q) ?_
    intro j _
    let T := S.filter fun q => J q = j
    have sub : T ⊆ S := Finset.filter_subset _ _
    calc
      _ ≤ ∏ q ∈ T, terminalFactor q := Finset.prod_le_prod (fun q _ => rootWeight_nonneg checked q)
        (fun q hq => rootWeight_le checked (hp q (sub hq)))
      _ ≤ fiberCap j := by
        have hpow : 1 ≤ (5 : ℕ)^j := Nat.one_le_pow _ _ (by decide)
        apply fiber_bound (u := 2^14*5^j) (by omega)
        intro q hq
        have eq := (Finset.mem_filter.mp hq).2
        obtain ⟨hk, _, he⟩ := index q (sub hq)
        refine ⟨K q - 14, by omega, ?_⟩
        calc
          q+1 = 2^(K q)*5^j := eq ▸ he
          _ = 2^(K q-14)*(2^14*5^j) := by
            rw [← mul_assoc, ← pow_add]
            congr 2
            omega

  have product_non_three {allowed : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)} (checked : fiveProfileOK allowed rows = true) (S : Finset ℕ)
      (prime : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
      (ne_three : ∀ q ∈ S, q ≠ 3)
      (leaf : ∀ q ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
      ∏ q ∈ S, rootWeight rows q ≤ fiveProfileRootRectangle rows/(1-fiveRootTailLoss) := by
    classical
    choose! K J form using (fun q hq =>
      root_index_form (prime q hq).1 (prime q hq).2 (ne_three q hq) (leaf q hq))
    let C := S.filter fun q => J q < 7
    let Z := S.filter fun q => ¬ J q < 7
    let D := C.filter fun q => K q ≤ 14
    let T := C.filter fun q => ¬ K q ≤ 14
    have csub : C ⊆ S := Finset.filter_subset _ _
    have zsub : Z ⊆ S := Finset.filter_subset _ _
    have dsub : D ⊆ C := Finset.filter_subset _ _
    have tsub : T ⊆ C := Finset.filter_subset _ _
    have gt (q) (hq : q ∈ S) : 2 < q := by have := (prime q hq).1.two_le; have := (prime q hq).2; omega
    have rect := rectangle_root_product checked D K J (fun q hq => prime q (csub (dsub hq))) (by
      intro q hq
      obtain ⟨hk, ho, he⟩ := form q (csub (dsub hq))
      exact ⟨hk, (Finset.mem_filter.mp hq).2, (Finset.mem_filter.mp (dsub hq)).2, ho, he⟩)
    have tailK := large_first_index_product checked T K J (fun q hq => gt q (csub (tsub hq))) (by
      intro q hq
      exact ⟨lt_of_not_ge (Finset.mem_filter.mp hq).2, (Finset.mem_filter.mp (tsub hq)).2,
        (form q (csub (tsub hq))).2.2⟩)
    have tailJ : ∏ q ∈ Z, rootWeight rows q ≤ (5:ℚ)^7/((5:ℚ)^7-3) := by
      refine (Finset.prod_le_prod (g := terminalFactor) (fun q _ => rootWeight_nonneg checked q)
        (fun q hq => rootWeight_le checked (gt q (zsub hq)))).trans ?_
      apply zleaf_bound (z := 5) (by decide) 7 (by decide)
      intro q hq
      obtain ⟨hk, _, he⟩ := form q (zsub hq)
      exact ⟨K q, J q, hk, le_of_not_gt (Finset.mem_filter.mp hq).2, he⟩
    have nn (U : Finset ℕ) : 0 ≤ ∏ q ∈ U, rootWeight rows q := Finset.prod_nonneg fun q _ => rootWeight_nonneg checked q
    have rect_nn := (nn D).trans rect
    have cap_nn := (nn T).trans tailK
    have caps : (∏ j ∈ Finset.range 7, fiberCap j)*((5:ℚ)^7/((5:ℚ)^7-3)) ≤
        1/(1-fiveRootTailLoss) := by decide +kernel
    calc
      _ = (∏ q ∈ C, rootWeight rows q)*(∏ q ∈ Z, rootWeight rows q) :=
        (Finset.prod_filter_mul_prod_filter_not S (fun q => J q < 7) (rootWeight rows)).symm
      _ = ((∏ q ∈ D, rootWeight rows q)*(∏ q ∈ T, rootWeight rows q))*(∏ q ∈ Z, rootWeight rows q) := by
        rw [Finset.prod_filter_mul_prod_filter_not C (fun q => K q ≤ 14) (rootWeight rows)]
      _ ≤ (fiveProfileRootRectangle rows*(∏ j ∈ Finset.range 7, fiberCap j))*((5:ℚ)^7/((5:ℚ)^7-3)) :=
        mul_le_mul (mul_le_mul rect tailK (nn T) rect_nn) tailJ (nn Z) (mul_nonneg rect_nn cap_nn)
      _ = fiveProfileRootRectangle rows*((∏ j ∈ Finset.range 7, fiberCap j)*((5:ℚ)^7/((5:ℚ)^7-3))) := mul_assoc _ _ _
      _ ≤ fiveProfileRootRectangle rows*(1/(1-fiveRootTailLoss)) := mul_le_mul_of_nonneg_left caps rect_nn
      _ = _ := by ring

  have five_profile_root_product_bound {allowed : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)} (checked : fiveProfileOK allowed rows = true) (L : Finset ℕ)
      (prime : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
      (leaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
      (∏ q ∈ L, abundance q*profileWeight rows q) ≤
        (abundance 3*profileWeight rows 3)*fiveProfileRootRectangle rows/(1-fiveRootTailLoss) := by
    classical
    let S := L.filter fun q => ¬q=3
    have sub : S ⊆ L := Finset.filter_subset _ _
    have rest := product_non_three checked S (fun q hq => prime q (sub hq))
      (fun _ hq => (Finset.mem_filter.mp hq).2) (fun q hq => leaf q (sub hq))
    have three : ∏ q ∈ L.filter (fun q => q=3), rootWeight rows q ≤ (abundance 3*profileWeight rows 3) := by
      rw [Finset.filter_eq']
      split_ifs
      · rw [Finset.prod_singleton]
      · rw [Finset.prod_empty]
        exact rootWeight_one checked (by decide)
    calc
      _ = (∏ q ∈ L.filter (fun q => q=3), rootWeight rows q)*(∏ q ∈ S, rootWeight rows q) :=
        (Finset.prod_filter_mul_prod_filter_not L (fun q => q=3) (rootWeight rows)).symm
      _ ≤ (abundance 3*profileWeight rows 3)*(fiveProfileRootRectangle rows/(1-fiveRootTailLoss)) :=
        mul_le_mul three rest (Finset.prod_nonneg fun q _ => rootWeight_nonneg checked q) (rootWeight_nonneg checked 3)
      _ = _ := by ring

  have five_profile_balance_impossible {allowed : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)}
      (checked : fiveProfileOK allowed rows = true)
      (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*((abundance 3*profileWeight rows 3)*
        fiveProfileRootRectangle rows/(1-fiveRootTailLoss)) < 2)
      {a e : ℕ} {P : Finset ℕ} (a_min : 20≤a) (e_min : 41≤e)
      (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
      (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
        2^(a+1)*5^e*(∏ p ∈ P, p))
      (permitted : ∀ p ∈ P, allowed p = true)
      (no13 : ∀ p ∈ P, ¬13 ∣ 1+p) : False := by
    obtain ⟨L,sub,leaves,lower⟩ := five_weighted_leaf_bound checked prime balance permitted no13
    have upper := five_profile_root_product_bound checked L (fun p hp => prime p (sub hp)) leaves
    have weight_pos : 0 ≤ ∏ q ∈ L, abundance q*profileWeight rows q :=
      Finset.prod_nonneg fun p _ => mul_nonneg (by unfold abundance; positivity)
        (zero_le_one.trans (fiveProfile_bounds checked p).1)
    have seed5 : (1+(5:ℚ)^e)/(5:ℚ)^e = 1+1/(5:ℚ)^e := by
      rw [add_div,div_self (by positivity),add_comm]
    rw [seed5] at lower
    have coeff (b : ℚ) (hb : 1≤b) {i j : ℕ} (h : i≤j) : 1+1/b^j ≤ 1+1/b^i :=
      add_le_add_right (one_div_le_one_div_of_le (pow_pos (by linarith) _) (pow_le_pow_right₀ hb h)) 1
    have inequality : (2:ℚ) < 2 := calc
      (2:ℚ) ≤ _ := lower
      _ ≤ (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*(∏ q ∈ L, abundance q*profileWeight rows q) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (coeff 2 (by norm_num) a_min)
          (coeff 5 (by norm_num) e_min) (by positivity) (by positivity)) weight_pos
      _ ≤ _ := mul_le_mul_of_nonneg_left upper (by positivity)
      _ < _ := gap
    exact lt_irrefl _ inequality

  -- First reduce to a source below 251. Below that cutoff only ten candidates pass divisibility.

  let fiveTerminalScreen (exceptional : ℕ → Bool) (p : ℕ) : Bool :=
    decide (p=3 ∨ p%3=1 ∨ exceptional p = true) && permittedParent 1 ∅ p &&
      decide (p≤37 ∨ ¬37 ∣ p) && decide (p≤41 ∨ ¬41 ∣ p) && decide (p≤43 ∨ ¬43 ∣ p) &&
      decide (p=13 ∨ ¬7 ∣ p+1) && decide (¬13 ∣ p+1)

  have five_terminal_screen_of_balance {a e : ℕ} {P : Finset ℕ}
      (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
      (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
      (terminal : e%4=2) (exceptional : ℕ → Bool)
      (cases : ∀ p ∈ P, 3 ∣ p+1 → exceptional p = true) :
      (∀ p ∈ P, fiveTerminalScreen exceptional p = true) ∧ (∀ p ∈ P, ¬13 ∣ 1+p) := by
    have hK (r : ℕ) (pr : r.Prime) (d : r ∣ 5^e) : r ∈ ({5} : Finset ℕ) :=
      Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_five).mp (pr.dvd_of_dvd_pow d))
    obtain ⟨_,_,unique,_,_,_,fromFive,noShift⟩ := facts prime hK balance
    have d13 : 13 ∣ 1+5^e := (show 13 ∣ 1+5^2 by decide).trans
      (one_add_pow_dvd_of_odd_mul (e0:=2) terminal)
    have h13 := fromFive 13 (by decide) (by decide) (by decide) d13
    have no13 := noShift 13 (by decide) (by decide) (by decide) d13
    refine ⟨?_,fun p hp => by simpa only [Nat.add_comm 1 p] using no13 p hp⟩
    intro p hp
    have pp := (prime p hp).1
    have gate (d : ℕ) (hd : 2≤d) : p≤d ∨ ¬d ∣ p := by
      by_cases le : p≤d
      · exact Or.inl le
      · refine Or.inr fun div => ?_
        rcases (Nat.dvd_prime pp).mp div with one | eq <;> omega
    have mod3 : p=3 ∨ p%3=1 ∨ exceptional p = true := by
      by_cases h : p=3
      · exact Or.inl h
      have nzero : p%3 ≠ 0 := fun z => h
        (((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero z)).symm)
      by_cases one : p%3=1
      · exact Or.inr (Or.inl one)
      exact Or.inr (Or.inr (cases p hp (by omega)))
    have seven : p=13 ∨ ¬7 ∣ p+1 := by
      by_cases eq : p=13
      · exact Or.inl eq
      exact Or.inr fun div => eq (unique 7 (by decide) (by decide) (by decide) p hp 13 h13 div (by decide))
    simp only [fiveTerminalScreen,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨mod3,permittedParent_of_prime pp pp.not_dvd_one (by simp)⟩,
      gate 37 (by decide)⟩,gate 41 (by decide)⟩,gate 43 (by decide)⟩,seven⟩,no13 p hp⟩

  let fiveSource251Rows : List (ℕ × ℕ × ℚ) := [
    ⟨3, 66, (201/200 : ℚ)⟩,
    ⟨7, 1, (14/13 : ℚ)⟩,
    ⟨13, 0, (1/1 : ℚ)⟩,
    ⟨19, 1, (760/729 : ℚ)⟩,
    ⟨31, 1, (2976/2921 : ℚ)⟩,
    ⟨37, 1, (740/729 : ℚ)⟩,
    ⟨61, 6, (2928/2921 : ℚ)⟩,
    ⟨73, 9, (730/729 : ℚ)⟩,
    ⟨79, 1, (1264/1251 : ℚ)⟩,
    ⟨127, 5, (3429/3424 : ℚ)⟩,
    ⟨157, 1, (1256/1251 : ℚ)⟩,
    ⟨199, 1, (597/595 : ℚ)⟩,
    ⟨257, 5, (1542/1541 : ℚ)⟩,
    ⟨263, 3, (6312/6305 : ℚ)⟩,
    ⟨269, 2, (807/806 : ℚ)⟩,
    ⟨281, 2, (843/842 : ℚ)⟩,
    ⟨313, 3, (1252/1251 : ℚ)⟩,
    ⟨317, 2, (951/950 : ℚ)⟩,
    ⟨347, 2, (1041/1040 : ℚ)⟩,
    ⟨353, 4, (1765/1764 : ℚ)⟩,
    ⟨359, 2, (1077/1076 : ℚ)⟩,
    ⟨383, 1, (766/765 : ℚ)⟩,
    ⟨397, 2, (1191/1190 : ℚ)⟩,
    ⟨487, 5, (2922/2921 : ℚ)⟩,
    ⟨499, 1, (7984/7971 : ℚ)⟩,
    ⟨761, 8, (6849/6848 : ℚ)⟩,
    ⟨997, 1, (7976/7971 : ℚ)⟩,
    ⟨1051, 5, (6306/6305 : ℚ)⟩,
    ⟨1123, 2, (3369/3368 : ℚ)⟩,
    ⟨1249, 2, (3747/3746 : ℚ)⟩,
    ⟨1877, 1, (3754/3753 : ℚ)⟩,
    ⟨1993, 3, (7972/7971 : ℚ)⟩,
    ⟨1999, 2, (5997/5996 : ℚ)⟩
  ]

  have five_source251_profile_checked :
      fiveProfileOK (fiveTerminalScreen (fun p => decide (251≤p))) fiveSource251Rows = true := by
    decide +kernel

  have five_source251_numeric_gap :
      (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*((abundance 3*profileWeight fiveSource251Rows 3)*
        fiveProfileRootRectangle fiveSource251Rows/(1-fiveRootTailLoss)) < 2 := by
    decide +kernel

  have five_terminal_source_lt251 {a e : ℕ} {P : Finset ℕ}
      (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
      (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
      (a_min : 20≤a) (e_min : 41≤e) (terminal : e%4=2) :
      ∃ p ∈ P, 3 ∣ p+1 ∧ p<251 := by
    by_contra absent
    have large (p : ℕ) (hp : p ∈ P) (div : 3 ∣ p+1) : decide (251≤p) = true := by
      apply decide_eq_true
      exact le_of_not_gt (fun h => absent ⟨p,hp,div,h⟩)
    obtain ⟨permitted,no13⟩ := five_terminal_screen_of_balance prime balance terminal _ large
    exact five_profile_balance_impossible five_source251_profile_checked five_source251_numeric_gap
      a_min e_min prime balance permitted no13

  -- An additional pair of tables excludes 113 and the other four excess candidates.

  let fiveMediumSources (p : ℕ) : Bool := decide (p=149 ∨ p=191 ∨ p=227 ∨ p=239)

  let fiveSource113Permitted (p : ℕ) : Bool :=
    fiveTerminalScreen (fun s => decide (s=113)) p && decide (p≠37)

  let fiveSource113Rows : List (ℕ × ℕ × ℚ) := [
    ⟨3, 31, (95/94 : ℚ)⟩,
    ⟨7, 1, (14/13 : ℚ)⟩,
    ⟨13, 0, (1/1 : ℚ)⟩,
    ⟨19, 3, (76/75 : ℚ)⟩,
    ⟨31, 1, (248/243 : ℚ)⟩,
    ⟨61, 3, (244/243 : ℚ)⟩,
    ⟨113, 4, (565/564 : ℚ)⟩
  ]

  have five_source_113_checked :
      fiveProfileOK fiveSource113Permitted fiveSource113Rows = true := by
    decide +kernel

  have five_source_113_numeric_gap :
      (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*((abundance 3*profileWeight fiveSource113Rows 3)*
        fiveProfileRootRectangle fiveSource113Rows/(1-fiveRootTailLoss)) < 2 := by
    decide +kernel

  let fiveSourceMediumRows : List (ℕ × ℕ × ℚ) := [
    ⟨3, 45, (5000/4963 : ℚ)⟩,
    ⟨7, 1, (14/13 : ℚ)⟩,
    ⟨13, 0, (1/1 : ℚ)⟩,
    ⟨19, 1, (10640/10209 : ℚ)⟩,
    ⟨31, 1, (4960/4869 : ℚ)⟩,
    ⟨37, 1, (10360/10209 : ℚ)⟩,
    ⟨61, 7, (4880/4869 : ℚ)⟩,
    ⟨73, 12, (10220/10209 : ℚ)⟩,
    ⟨79, 1, (10112/10011 : ℚ)⟩,
    ⟨127, 12, (20320/20307 : ℚ)⟩,
    ⟨149, 9, (14900/14889 : ℚ)⟩,
    ⟨157, 1, (10048/10011 : ℚ)⟩,
    ⟨191, 10, (2101/2100 : ℚ)⟩,
    ⟨199, 1, (6368/6351 : ℚ)⟩,
    ⟨227, 1, (454/453 : ℚ)⟩,
    ⟨239, 4, (1195/1194 : ℚ)⟩,
    ⟨313, 6, (10016/10011 : ℚ)⟩,
    ⟨397, 15, (6352/6351 : ℚ)⟩,
    ⟨487, 9, (4870/4869 : ℚ)⟩,
    ⟨499, 1, (7984/7971 : ℚ)⟩,
    ⟨997, 1, (7976/7971 : ℚ)⟩,
    ⟨1249, 3, (4996/4995 : ℚ)⟩,
    ⟨1459, 1, (10213/10209 : ℚ)⟩,
    ⟨1489, 9, (14890/14889 : ℚ)⟩,
    ⟨1993, 3, (7972/7971 : ℚ)⟩,
    ⟨1999, 3, (7996/7995 : ℚ)⟩,
    ⟨2383, 8, (21447/21446 : ℚ)⟩,
    ⟨2503, 3, (10012/10011 : ℚ)⟩,
    ⟨2539, 1, (20312/20307 : ℚ)⟩,
    ⟨2917, 6, (20419/20418 : ℚ)⟩,
    ⟨5077, 3, (20308/20307 : ℚ)⟩
  ]

  have five_source_medium_checked :
      fiveProfileOK (fiveTerminalScreen fiveMediumSources) fiveSourceMediumRows = true := by
    decide +kernel

  have five_source_medium_numeric_gap :
      (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*((abundance 3*profileWeight fiveSourceMediumRows 3)*
        fiveProfileRootRectangle fiveSourceMediumRows/(1-fiveRootTailLoss)) < 2 := by
    decide +kernel

  have five_terminal_source_choices {a e : ℕ} {P : Finset ℕ}
      (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (five_absent : 5 ∉ P)
      (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
      (a_min : 20≤a) (e_min : 41≤e) (terminal : e%4=2) :
      ∃ q ∈ P, 3 ∣ q+1 ∧ (q=11 ∨ q=23 ∨ q=29 ∨ q=47 ∨ q=59) := by
    obtain ⟨q,hq,div,small⟩ := five_terminal_source_lt251 prime balance a_min e_min terminal
    have hK (r : ℕ) (pr : r.Prime) (d : r ∣ 5^e) : r ∈ ({5} : Finset ℕ) :=
      Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_five).mp (pr.dvd_of_dvd_pow d))
    obtain ⟨close,_,unique,_,_,square,fromFive,noShift⟩ := facts prime hK balance
    have d13 : 13 ∣ 1+5^e := (show 13 ∣ 1+5^2 by decide).trans
      (one_add_pow_dvd_of_odd_mul (e0:=2) terminal)
    have h13 := fromFive 13 (by decide) (by decide) (by decide) d13
    have only (r : ℕ) (hr : r ∈ P) (supply : 3 ∣ r+1) : r=q :=
      unique 3 (by decide) (by decide) (by decide) r hr q hq supply div
    have other (r : ℕ) (pr : r.Prime) (r2 : r≠2) (r5 : r ∉ ({5} : Finset ℕ))
        (supply : 3 ∣ r+1) (dvd : r ∣ q+1) : q=r :=
      (only r (close r pr r2 r5 q hq dvd) supply).symm
    have no7 : ¬7 ∣ q+1 := by
      intro d
      have eq := unique 7 (by decide) (by decide) (by decide) q hq 13 h13 d (by decide)
      omega
    have no9 : ¬9 ∣ q+1 := square 3 (by decide) (by decide) (by decide) q hq
    have sieve : ∀ i : Fin 251, i.val.Prime → i.val≠2 → i.val≠5 → 3 ∣ i.val+1 →
        ¬9 ∣ i.val+1 → ¬7 ∣ i.val+1 → ¬13 ∣ i.val+1 →
        (11 ∣ i.val+1 → i.val=11) → (17 ∣ i.val+1 → i.val=17) →
        (23 ∣ i.val+1 → i.val=23) → (29 ∣ i.val+1 → i.val=29) →
        (i.val=11 ∨ i.val=23 ∨ i.val=29 ∨ i.val=47 ∨ i.val=59) ∨
          i.val=113 ∨ fiveMediumSources i.val = true := by decide +kernel
    have result := sieve ⟨q,small⟩ (prime q hq).1 (prime q hq).2
      (fun h => five_absent (h ▸ hq)) div no9 no7
      (noShift 13 (by decide) (by decide) (by decide) d13 q hq)
      (other 11 (by decide) (by decide) (by decide) (by decide))
      (other 17 (by decide) (by decide) (by decide) (by decide))
      (other 23 (by decide) (by decide) (by decide) (by decide))
      (other 29 (by decide) (by decide) (by decide) (by decide))
    refine ⟨q,hq,div,?_⟩
    rcases result with named | h113 | medium
    · exact named
    · change q=113 at h113
      have absent37 : 37 ∉ P := by
        intro h37
        have eq := unique 19 (by decide) (by decide) (by decide) 113 (h113 ▸ hq) 37 h37 (by decide) (by decide)
        omega
      obtain ⟨screen,no13⟩ := five_terminal_screen_of_balance prime balance terminal (fun p => decide (p=113))
        (fun p hp d => decide_eq_true ((only p hp d).trans h113))
      exact (five_profile_balance_impossible five_source_113_checked five_source_113_numeric_gap
        a_min e_min prime balance (fun p hp => by
          simp only [fiveSource113Permitted,Bool.and_eq_true,decide_eq_true_eq]
          exact ⟨screen p hp,fun h => absent37 (h ▸ hp)⟩) no13).elim
    · change fiveMediumSources q = true at medium
      obtain ⟨screen,no13⟩ := five_terminal_screen_of_balance prime balance terminal fiveMediumSources
        (fun p hp d => by simpa only [only p hp d] using medium)
      exact (five_profile_balance_impossible five_source_medium_checked five_source_medium_numeric_gap
        a_min e_min prime balance screen no13).elim

  -- The absence of 37 would force the product strictly below two in the 59 case.

  let fiveNo37Source59 (p : ℕ) : Bool :=
    fiveTerminalScreen (fun x => decide (x=59)) p && decide (p≠37)

  let fiveNo37Source59Rows : List (ℕ × ℕ × ℚ) := [
    ⟨3, 18, (55/54 : ℚ)⟩,
    ⟨7, 1, (14/13 : ℚ)⟩,
    ⟨13, 0, (1/1 : ℚ)⟩,
    ⟨19, 3, (76/75 : ℚ)⟩,
    ⟨31, 1, (248/243 : ℚ)⟩,
    ⟨59, 10, (649/648 : ℚ)⟩,
    ⟨61, 3, (244/243 : ℚ)⟩
  ]

  have five_source59_checked : fiveProfileOK fiveNo37Source59 fiveNo37Source59Rows = true := by
    decide +kernel

  have five_source59_numeric_gap :
      (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*((abundance 3*profileWeight fiveNo37Source59Rows 3)*
        fiveProfileRootRectangle fiveNo37Source59Rows/(1-fiveRootTailLoss)) < 2 := by
    decide +kernel

  have five_terminal_supplier59_requires37 {a e : ℕ} {P : Finset ℕ}
      (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
      (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
      (a_min : 20≤a) (e_min : 41≤e) (terminal : e%4=2)
      (only : ∀ p ∈ P, 3 ∣ p+1 → p=59) : 37 ∈ P := by
    by_contra absent
    obtain ⟨screen,no13⟩ := five_terminal_screen_of_balance prime balance terminal (fun p => decide (p=59))
      (fun p hp d => decide_eq_true (only p hp d))
    exact five_profile_balance_impossible five_source59_checked five_source59_numeric_gap
      a_min e_min prime balance (fun p hp => by
        simp only [fiveNo37Source59,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨screen p hp,fun h => absent (h ▸ hp)⟩) no13

  have five_terminal_supplier59_large_parent {a e : ℕ} {P : Finset ℕ}
      (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
      (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
        2^(a+1)*5^e*(∏ p ∈ P, p))
      (a_min : 20≤a) (e_min : 41≤e) (even_a : Even a) (terminal : e%4=2)
      (mem : 59 ∈ P) (only : ∀ p ∈ P, 3 ∣ p+1 → p=59) :
      ∃ p ∈ P, ∃ k : ℕ, p+1=59*k ∧ k%6=4 ∧ 8731≤p := by
    have forced := five_terminal_supplier59_requires37 prime balance a_min e_min terminal only
    obtain ⟨p,hp,k,hk,cong,cases⟩ := five_terminal_supplier59_gap prime balance even_a terminal mem only
    refine ⟨p,hp,k,hk,cong,?_⟩
    exact cases.resolve_left (fun h => h.2.2 forced)

  obtain ⟨q,hq,div,named⟩ := five_terminal_source_choices prime five_absent balance a_min e_min terminal
  have hK (r : ℕ) (pr : r.Prime) (d : r ∣ 5^e) : r ∈ ({5} : Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_five).mp (pr.dvd_of_dvd_pow d))
  have unique := (facts prime hK balance).2.2.1
  have only (r : ℕ) (hr : r ∈ P) (supply : 3 ∣ r+1) : r=q :=
    unique 3 (by decide) (by decide) (by decide) r hr q hq supply div
  by_cases h : q=59
  · subst q
    have present := five_terminal_supplier59_requires37 prime balance a_min e_min terminal only
    obtain ⟨p,hp,k,eq,cong,lo⟩ := five_terminal_supplier59_large_parent
      prime balance a_min e_min even_a terminal hq only
    exact ⟨59,hq,p,hp,k,div,eq,cong,Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,present,lo⟩)))⟩
  · have even_e : Even e := Nat.even_iff.mpr (by omega)
    obtain ⟨p,hp,k,eq,cong,choice⟩ := five_named_supplier_gaps prime balance even_a even_e hq named only
    refine ⟨q,hq,p,hp,k,div,eq,cong,?_⟩
    exact choice.imp_right (fun v => v.imp_right (fun w => w.imp_right
      (fun x => x.imp_right (fun y => (h y.1).elim))))

theorem five_unitary_named_source_witness {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (a_min : 20 ≤ padicValNat 2 n) (e_min : 41 ≤ n.factorization 5)
    (even_a : Even (padicValNat 2 n)) (terminal : n.factorization 5 % 4 = 2) :
    ∃ q ∈ n.primeFactors, ∃ p ∈ n.primeFactors, ∃ k : ℕ,
      3 ∣ q+1 ∧ p+1=q*k ∧ k%6=4 ∧
      ((q=11 ∧ (p=43 ∨ 109≤p)) ∨ (q=23 ∧ (p=229 ∨ 367≤p)) ∨
       (q=29 ∧ (p=463 ∨ 811≤p)) ∨ (q=47 ∧ (p=751 ∨ 1033≤p)) ∨
       (q=59 ∧ 37 ∈ n.primeFactors ∧ 8731≤p)) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({5} : Finset ℕ))
  have nz := perfect.2.ne'
  have five_mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_five,(dvd_pow_self 5 two_ne_zero).trans ((repeated 5).mpr rfl).2.2,nz⟩
  have simple (p : ℕ) (hp : p ∈ n.primeFactors) (p2 : p ≠ 2) (p5 : p ≠ 5) :
      n.factorization p = 1 := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have pos := pp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hp)
    by_contra h
    exact p5 ((repeated p).mp ⟨pp,p2,(pp.pow_dvd_iff_le_factorization nz).mpr (by omega)⟩)
  obtain ⟨prime,balance⟩ := kernel_balance_one perfect five_mem (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  have sub {p : ℕ} (h : p ∈ P) : p ∈ n.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1
  have five_absent : 5 ∉ P := by simp [P]
  obtain ⟨q,hq,p,hp,k,div,eq,cong,choices⟩ := five_named_source_witness prime five_absent
    balance a_min e_min even_a terminal
  refine ⟨q,sub hq,p,sub hp,k,div,eq,cong,?_⟩
  exact choices.imp_right (fun v => v.imp_right (fun w => w.imp_right
    (fun x => x.imp_right (fun y => ⟨y.1,sub y.2.1,y.2.2⟩))))

end FiveNamedSourceEstimate


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1

-- The small-source bound when the five-adic exponent is divisible by four.
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even (padicValNat 2 n) → Even (n.factorization 5) →
    3 ∈ n.primeFactors → 7 ∈ n.primeFactors →
    (13 ∈ n.primeFactors ∨ 19 ∈ n.primeFactors ∨ 31 ∈ n.primeFactors) →
    (∀ r ∈ ({3, 7} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    n.factorization 5 % 136 ≠ 68 → n.factorization 5 % 172 ≠ 86 →
    padicValNat 2 n % 4 = 2 →
    (∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 5 ∧ 3 ∣ q + 1 ∧ q < 5000) →
    4 ∣ n.factorization 5 →
    padicValNat 2 n ≤ A

-- The terminal-13 case is reduced to five named pairs with explicit parent gaps.
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even (padicValNat 2 n) → Even (n.factorization 5) →
    3 ∈ n.primeFactors → 7 ∈ n.primeFactors →
    (13 ∈ n.primeFactors ∨ 19 ∈ n.primeFactors ∨ 31 ∈ n.primeFactors) →
    (∀ r ∈ ({3, 7} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    n.factorization 5 % 136 ≠ 68 → n.factorization 5 % 172 ≠ 86 →
    padicValNat 2 n % 4 = 2 →
    n.factorization 5 % 4 = 2 →
    (∃ q ∈ n.primeFactors, ∃ p ∈ n.primeFactors, ∃ k : ℕ,
      3 ∣ q+1 ∧ p+1=q*k ∧ k%6=4 ∧
      ((q=11 ∧ (p=43 ∨ 109≤p)) ∨ (q=23 ∧ (p=229 ∨ 367≤p)) ∨
       (q=29 ∧ (p=463 ∨ 811≤p)) ∨ (q=47 ∧ (p=751 ∨ 1033≤p)) ∨
       (q=59 ∧ 37 ∈ n.primeFactors ∧ 8731≤p))) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 19 (max A B), ?_⟩
  intro n hn repeated emin sieve dyadic even_a even_e three seven primes sources ex68 ex86 residue small
  by_cases four : 4 ∣ n.factorization 5
  · exact (hA n hn repeated emin sieve dyadic even_a even_e three seven primes sources ex68 ex86
      residue small four).trans ((le_max_left A B).trans (le_max_right 19 _))
  by_cases short : padicValNat 2 n ≤ 19
  · exact short.trans (le_max_left 19 _)
  have terminal : n.factorization 5 % 4 = 2 := by have := Nat.even_iff.mp even_e; omega
  have pair := FiveNamedSourceEstimate.five_unitary_named_source_witness hn repeated (by omega) emin even_a terminal
  exact (hB n hn repeated emin sieve dyadic even_a even_e three seven primes sources ex68 ex86
    residue terminal pair).trans ((le_max_right A B).trans (le_max_right 19 _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1
