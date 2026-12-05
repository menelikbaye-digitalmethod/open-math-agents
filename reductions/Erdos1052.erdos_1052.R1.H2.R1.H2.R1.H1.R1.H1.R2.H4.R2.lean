import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2

/-! A nonlinear supplier of 223 forces distinct large prime factors for every nontrivial divisor of its exponent supported on 3 and 37. The three remaining valuation bounds distinguish the order modulo 223. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R2.H4.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R2.H4
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H4_R2

private theorem allow {q : ℕ} (hq : q ∈ ([2, 3, 5, 7, 19, 31, 223, 607, 991, 1213, 1783] : List ℕ)) (h3 : q ≠ 3) (h5 : q ≠ 5) (h7 : q ≠ 7) :
    q ∈ ([2, 19, 31, 223, 607, 991, 1213, 1783] : List ℕ) := by
  simpa [h3, h5, h7] using hq


-- The table is closed under multiplication by every available prime, up to 2100.
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem smooth_of_factors {t : ℕ} (hpos : 0 < t) (hle : t ≤ 2100)
    (hf : ∀ q, q.Prime → q ∣ t → q ∈ ([2, 19, 31, 223, 607, 991, 1213, 1783] : List ℕ)) : t ∈ ([1, 2, 4, 8, 16, 19, 31, 32, 38, 62, 64, 76, 124, 128, 152, 223, 248, 256, 304, 361, 446, 496, 512, 589, 607, 608, 722, 892, 961, 991, 992, 1024, 1178, 1213, 1214, 1216, 1444, 1783, 1784, 1922, 1982, 1984, 2048] : List ℕ) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h1 : t = 1
    · subst t; decide
    let q := t.minFac
    have qp : q.Prime := Nat.minFac_prime h1
    obtain ⟨b,hb⟩ := Nat.minFac_dvd t
    change t = q*b at hb
    have bp : 0 < b := by by_contra! h; simp [show b = 0 by omega] at hb; omega
    have bl : b < t := hb ▸ (by simpa using Nat.mul_lt_mul_of_pos_right qp.one_lt bp)
    have bd : b ∣ t := hb ▸ dvd_mul_left b q
    have qm := hf q qp (hb ▸ dvd_mul_right q b)
    have bm := ih b bl bp (bl.le.trans hle) (fun r rp rd => hf r rp (rd.trans bd))
    have table : ∀ r ∈ ([2, 19, 31, 223, 607, 991, 1213, 1783] : List ℕ), ∀ u ∈ ([1, 2, 4, 8, 16, 19, 31, 32, 38, 62, 64, 76, 124, 128, 152, 223, 248, 256, 304, 361, 446, 496, 512, 589, 607, 608, 722, 892, 961, 991, 992, 1024, 1178, 1213, 1214, 1216, 1444, 1783, 1784, 1922, 1982, 1984, 2048] : List ℕ), r*u ≤ 2100 → r*u ∈ ([1, 2, 4, 8, 16, 19, 31, 32, 38, 62, 64, 76, 124, 128, 152, 223, 248, 256, 304, 361, 446, 496, 512, 589, 607, 608, 722, 892, 961, 991, 992, 1024, 1178, 1213, 1214, 1216, 1444, 1783, 1784, 1922, 1982, 1984, 2048] : List ℕ) := by decide
    exact hb ▸ table q qm b bm (hb ▸ hle)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem small_table {p : ℕ} (hl : 152 ≤ p) (hh : p < 2100)
    (hf : ∀ q, q.Prime → q ∣ p+1 → q ∈ ([2, 19, 31, 223, 607, 991, 1213, 1783] : List ℕ)) (hp : p.Prime) : p ∈ ([2, 3, 5, 7, 19, 31, 223, 607, 991, 1213, 1783] : List ℕ) := by
  have tbl : ∀ t ∈ ([1, 2, 4, 8, 16, 19, 31, 32, 38, 62, 64, 76, 124, 128, 152, 223, 248, 256, 304, 361, 446, 496, 512, 589, 607, 608, 722, 892, 961, 991, 992, 1024, 1178, 1213, 1214, 1216, 1444, 1783, 1784, 1922, 1982, 1984, 2048] : List ℕ), 152 ≤ t-1 → (t-1).Prime → t-1 ∈ ([2, 3, 5, 7, 19, 31, 223, 607, 991, 1213, 1783] : List ℕ) := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have h := tbl (p+1) (smooth_of_factors (by omega) (by omega) hf)
  simpa using h (by simpa using hl) (by simpa using hp)

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem successor {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors) :
    p^n.factorization p+1 ∣ 2*n := by
  rw [← prod_eq_two_mul h, Nat.add_comm (p^n.factorization p) 1]
  exact Finset.dvd_prod_of_mem _ hp

private theorem small_factors {n : ℕ}
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31)
    (step : ∀ p, p.Prime → p ∣ n → 152 ≤ p → p < 2100 → p ≠ 223 →
      ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∣ n ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7) :
    ∀ p, p.Prime → p ∣ n → p < 2100 → p ∈ ([2, 3, 5, 7, 19, 31, 223, 607, 991, 1213, 1783] : List ℕ) := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hpn hlt
    by_cases low : p < 152
    · rcases hs p hp hpn low with h|h|h|h|h|h <;> subst p <;> decide
    by_cases fix : p = 223
    · subst p; decide
    apply small_table (Nat.le_of_not_gt low) hlt _ hp
    intro q hq hd
    by_cases two : q = 2
    · subst q; decide
    obtain ⟨qn,q3,q5,q7⟩ := step p hp hpn (by omega) hlt fix q hq two hd
    have po := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have qo := Nat.odd_iff.mp (hq.odd_of_ne_two two)
    have qle := Nat.le_of_dvd (Nat.succ_pos p) hd
    have qne : q ≠ p := by
      rintro rfl
      have h1 := (Nat.dvd_add_right (dvd_refl q)).mp hd
      exact (Nat.not_le_of_gt hq.one_lt) (Nat.le_of_dvd (by decide : 0 < 1) h1)
    have l : q < p := by omega
    exact allow (ih q l hq qn (l.trans hlt)) q3 q5 q7

private theorem collision {n z p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hp : p ∈ n.primeFactors) (hne : z ≠ p)
    (he : n.factorization p = 1) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqs : ¬ q^2 ∣ n) (hqp : q ∣ p+1) : ¬ q ∣ z^n.factorization z+1 := by
  intro hd
  have sub : ({z,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hz
    · exact hp
  have hprod := Finset.prod_dvd_prod_of_subset ({z,p} : Finset ℕ) n.primeFactors
    (fun t : ℕ => 1+t^n.factorization t) sub
  rw [Finset.prod_pair hne, he, pow_one, prod_eq_two_mul hn] at hprod
  have hdiv : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [Nat.add_comm] using hd : q ∣ 1+z^n.factorization z)
      (by simpa [Nat.add_comm] using hqp : q ∣ 1+p)).trans hprod
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact hqs ((hcop.pow_left 2).dvd_of_dvd_mul_left hdiv)

private theorem count_orders {e : ℕ} (ep : e ≠ 0) (T : Finset ℕ) (o : ℕ → ℕ)
    (pure : ∀ k : ℕ, (k=3 ∨ k=37) → ∀ j : ℕ, k^(j+1) ∣ e → ∃ q ∈ T, o q = k^(j+1))
    (mixed : ∀ a b : ℕ, 3^(a+1)*37^(b+1) ∣ e → ∃ q ∈ T, o q = 3^(a+1)*37^(b+1)) :
    (e.factorization 3 + 1)*(e.factorization 37 + 1) ≤ T.card+1 := by
  classical
  let I := Finset.range (e.factorization 3+1) ×ˢ Finset.range (e.factorization 37+1)
  let f (x : ℕ × ℕ) := 3^x.1*37^x.2
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    change 3^a*37^b = 3^c*37^d at he
    have at3 := congrArg (fun n : ℕ => n.factorization 3) he
    have at37 := congrArg (fun n : ℕ => n.factorization 37) he
    have p37 : Nat.Prime 37 := by decide
    simp [Nat.factorization_mul, Nat.prime_three.factorization_pow, p37.factorization_pow] at at3 at37
    exact Prod.ext at3 at37
  have le : I.card ≤ (insert 1 (T.image o)).card := by
    apply Finset.card_le_card_of_injOn f _ inj.injOn
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
    have ad := (Nat.prime_three.pow_dvd_iff_le_factorization ep).mpr (Nat.le_of_lt_succ (Finset.mem_range.mp ha))
    have bd := ((by decide : Nat.Prime 37).pow_dvd_iff_le_factorization ep).mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hb))
    cases a with
    | zero =>
      cases b with
      | zero => simp [f]
      | succ b =>
        obtain ⟨q,qm,qo⟩ := pure 37 (Or.inr rfl) b bd
        exact Finset.mem_insert_of_mem (by simpa [f] using Finset.mem_image.mpr ⟨q,qm,qo⟩)
    | succ a =>
      cases b with
      | zero =>
        obtain ⟨q,qm,qo⟩ := pure 3 (Or.inl rfl) a ad
        exact Finset.mem_insert_of_mem (by simpa [f] using Finset.mem_image.mpr ⟨q,qm,qo⟩)
      | succ b =>
        have cop := (((by decide : Nat.Coprime 3 37).pow_left (a+1)).pow_right (b+1))
        obtain ⟨q,qm,qo⟩ := mixed a b (cop.mul_dvd_of_dvd_of_dvd ad bd)
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q,qm,qo⟩)
  have up := (Finset.card_insert_le 1 (T.image o)).trans (Nat.add_le_add_right (Finset.card_image_le : (T.image o).card ≤ T.card) 1)
  simpa [I] using le.trans up


open Polynomial

private theorem mixed_prime {p e : ℕ} (pl : 2100 ≤ p) (pp : p.Prime) (eo : Odd e)
    (not3 : ¬ 3 ∣ p^e+1) (not37 : ¬ 37 ∣ p^e+1) (single : ¬ 223^2 ∣ p^e+1)
    (small : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p^e+1 → q < 2100 →
      q ∈ ([2,3,5,7,19,31,223,607,991,1213,1783] : List ℕ))
    (a b : ℕ) (ed : 3^(a+1)*37^(b+1) ∣ e) :
    let d := 3^(a+1)*37^(b+1)
    ∃ q : ℕ, q.Prime ∧ 2100 ≤ q ∧ q ∣ ((cyclotomic (2*d) ℤ).eval (p : ℤ)).natAbs ∧
      q ∣ p^e+1 ∧ orderOf ((p : ZMod q)^2) = d ∧ 2*d ∣ q-1 := by
  let d := 3^(a+1)*37^(b+1)
  have dp : 0 < d := by dsimp [d]; positivity
  have d111 : 111 ∣ d :=
    Nat.mul_dvd_mul (dvd_pow_self 3 (Nat.succ_ne_zero a)) (dvd_pow_self 37 (Nat.succ_ne_zero b))
  let F := ((cyclotomic (2*d) ℤ).eval (p : ℤ)).natAbs
  have csize : p-1 < F := sub_one_lt_natAbs_cyclotomic_eval (by omega) (by omega)
  have part : (cyclotomic (2*d) ℤ) ∣ X^d+1 := by
    have h := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
      (Nat.mem_properDivisors.mpr ⟨dvd_mul_left d 2, (by omega : d < 2*d)⟩)
    have eq : (X : ℤ[X])^(2*d)-1 = (X^d-1)*(X^d+1) := by rw [mul_comm 2 d, pow_mul]; ring
    rw [eq] at h
    exact (mul_dvd_mul_iff_left (X_pow_sub_C_ne_zero dp (1 : ℤ))).mp h
  have fd : F ∣ p^d+1 := by
    have he := Int.natAbs_dvd_natAbs.mpr (eval_dvd (x := (p : ℤ)) part)
    have eq : (X^d+1 : ℤ[X]).eval (p : ℤ) = ((p^d+1 : ℕ) : ℤ) := by simp
    rwa [eq, Int.natAbs_natCast] at he
  obtain ⟨u,hu⟩ := ed
  have du : e=d*u := hu
  have uo := (Nat.odd_mul.mp (du ▸ eo)).2
  have fe : F ∣ p^e+1 := fd.trans (by rw [du,pow_mul p d u]; simpa using uo.nat_add_dvd_pow_add_pow (p^d) 1)
  have other : ∃ q : ℕ, q.Prime ∧ q ∣ F ∧ q ≠ 223 := by
    by_contra! only
    obtain ⟨q,qp,qd⟩ := Nat.exists_prime_and_dvd (show F ≠ 1 by omega)
    have heq := only q qp qd
    subst q
    obtain ⟨t,ht⟩ := qd
    obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by omega)
    have er := only r rp (rd.trans (ht ▸ dvd_mul_left t 223))
    exact single ((ht ▸ (by simpa [pow_two] using Nat.mul_dvd_mul_left 223 (er ▸ rd : 223 ∣ t)) : 223^2 ∣ F).trans fe)
  obtain ⟨q,qp,qd,ne⟩ := other
  let : Fact q.Prime := ⟨qp⟩
  have qe := qd.trans fe
  have root : IsRoot (cyclotomic (2*d) (ZMod q)) (Nat.castRingHom (ZMod q) p) := by
    have eq : ((p : ℤ) : ZMod q) = ↑(Int.castRingHom (ZMod q) p) := by simp
    rw [IsRoot.def, ← map_cyclotomic_int (2*d) (ZMod q), eval_map, Nat.coe_castRingHom,
        ← Int.cast_natCast, eq, eval₂_hom, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_natAbs.mp (by exact_mod_cast qd)
  have q2 : q ≠ 2 := by
    rintro rfl
    have po := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
    have one : (p : ZMod 2) = 1 := by
      apply (ZMod.natCast_eq_natCast_iff p 1 2).mpr
      exact po
    have ev : (cyclotomic (2*d) (ZMod 2)).eval 1 = 1 := by
      apply eval_one_cyclotomic_not_prime_pow
      intro r rp s eq
      have two : 2 ∣ r := Nat.prime_two.dvd_of_dvd_pow (eq ▸ dvd_mul_right 2 d)
      have three : 3 ∣ r := Nat.prime_three.dvd_of_dvd_pow (eq ▸ (show 3 ∣ 2*d from (by decide : 3 ∣ 111).trans (d111.trans (dvd_mul_left _ _))))
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two rp).mp two
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp three
      omega
    change (cyclotomic (2*d) (ZMod 2)).eval (p : ZMod 2) = 0 at root
    rw [one,ev] at root
    exact one_ne_zero root
  have q3 : q ≠ 3 := fun h => not3 (h ▸ qe)
  have q37 : q ≠ 37 := fun h => not37 (h ▸ qe)
  have : NeZero ((2*d : ℕ) : ZMod q) := NeZero.of_not_dvd (ZMod q) (by
    intro h
    rcases qp.dvd_mul.mp h with h|h
    · exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp h)
    · rcases qp.dvd_mul.mp h with h|h
      · exact q3 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp (qp.dvd_of_dvd_pow h))
      · exact q37 ((Nat.prime_dvd_prime_iff_eq qp (by decide)).mp (qp.dvd_of_dvd_pow h)))
  have ord : orderOf (p : ZMod q) = 2*d := (isRoot_cyclotomic_iff.mp root).eq_orderOf.symm
  have pz : (p : ZMod q) ≠ 0 := by
    intro hz
    have h := pow_orderOf_eq_one (p : ZMod q)
    rw [ord,hz,zero_pow (by omega : 2*d ≠ 0)] at h
    exact zero_ne_one h
  have div : 2*d ∣ q-1 := ord ▸ ZMod.orderOf_dvd_card_sub_one pz
  have big : 2100 ≤ q := by
    by_contra! low
    have h222 : 222 ∣ q-1 := (Nat.mul_dvd_mul_left 2 d111).trans div
    have qs := small q qp q2 qe low
    simp only [List.mem_cons, List.not_mem_nil, or_false] at qs
    rcases qs with h|h|h|h|h|h|h|h|h|h|h <;> omega
  refine ⟨q,qp,big,qd,qe,?_,div⟩
  rw [orderOf_pow_of_dvd (by decide : 2 ≠ 0) (ord ▸ dvd_mul_right 2 d),ord,Nat.mul_div_cancel_left _ (by decide)]
-- After excluding 1783 by collision at 223, only these small orders remain.
private theorem small_order_layer {q k j : ℕ} (hk : k=3 ∨ k=37)
    (qs : q ∈ ({19,31,223,607,991,1213} : Finset ℕ)) (d : k^(j+1) ∣ q-1) :
    (k=3 ∧ ((j=0 ∧ q ∈ ({19,31,223,607,991,1213} : Finset ℕ)) ∨
      (j=1 ∧ q ∈ ({19,991} : Finset ℕ)))) ∨ (k=37 ∧ j=0 ∧ q=223) := by
  rcases hk with rfl|rfl
  · left
    refine ⟨rfl,?_⟩
    cases j with
    | zero => exact Or.inl ⟨rfl,qs⟩
    | succ j =>
      have nine : 9 ∣ q-1 := (pow_dvd_pow 3 (by omega : 2 ≤ j+1+1)).trans d
      have two : q ∈ ({19,991} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at qs ⊢
        rcases qs with h|h|h|h|h|h <;> omega
      refine Or.inr ⟨?_,two⟩
      by_contra! h
      have d27 : 27 ∣ q-1 := (pow_dvd_pow 3 (by omega : 3 ≤ j+1+1)).trans d
      simp only [Finset.mem_insert, Finset.mem_singleton] at two
      rcases two with h|h <;> omega
  · have d37 : 37 ∣ q-1 := (pow_dvd_pow 37 (by omega : 1 ≤ j+1)).trans d
    have hq : q=223 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at qs
      rcases qs with h|h|h|h|h|h <;> omega
    refine Or.inr ⟨rfl,?_,hq⟩
    by_contra! h
    have d2 : 1369 ∣ q-1 := (pow_dvd_pow 37 (by omega : 2 ≤ j+1)).trans d
    omega
-- Each prime on the quotient layer has order k for -p, apart from k itself.
private theorem layer_order {p k F q : ℕ} (hk : k.Prime) (odd : Odd k)
    (eqF : (p+1)*F = p^k+1) (qp : q.Prime) (hd : q ∣ F) (ne : q ≠ k) :
    orderOf (-(p : ZMod q)) = k ∧ k ∣ q-1 := by
  let : Fact q.Prime := ⟨qp⟩
  let : Fact k.Prime := ⟨hk⟩
  have gi := geom_sum_mul (-(p : ℤ)) k
  rw [odd.neg_pow] at gi
  have eqI : ((p : ℤ)+1)*F = (p : ℤ)^k+1 := by exact_mod_cast eqF
  have g : (∑ i ∈ Finset.range k, (-(p : ℤ))^i) = (F : ℤ) := by
    apply mul_right_cancel₀ (show (p : ℤ)+1 ≠ 0 by positivity)
    linarith [eqI, gi, mul_comm ((p : ℤ)+1) (F : ℤ)]
  have gz := congrArg (Int.castRingHom (ZMod q)) g
  simp only [map_sum, map_pow, map_neg, Int.coe_castRingHom, Int.cast_natCast] at gz
  have fz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [fz] at gz
  have xne : -(p : ZMod q) ≠ 1 := by
    intro h
    rw [h] at gz
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_one] at gz
    exact ne ((Nat.prime_dvd_prime_iff_eq qp hk).mp ((ZMod.natCast_eq_zero_iff _ _).mp gz))
  have xpow : (-(p : ZMod q)) ^ k = 1 := by
    have := geom_sum_mul (-(p : ZMod q)) k
    rw [gz, zero_mul] at this
    linear_combination -this
  have ord := orderOf_eq_prime xpow xne
  have xn : -(p : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hk.pos.ne'] at xpow
    exact zero_ne_one xpow
  exact ⟨ord, ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one xn)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem layer_size {p k F : ℕ} (pk : 2100 ≤ p) (hk : k=3 ∨ k=37)
    (eqF : (p+1)*F = p^k+1)
    (sf : Squarefree F) (sub : F.primeFactors ⊆ ({19,31,223,607,991,1213,1783} : Finset ℕ)) : False := by
  let w (q : ℕ) := if q ∈ F.primeFactors then q else 1
  have pr : w 19*w 31*w 223*w 607*w 991*w 1213*w 1783 = F := by
    have eq : ({19,31,223,607,991,1213,1783} : Finset ℕ).filter (· ∈ F.primeFactors) = F.primeFactors := by
      ext q
      exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨sub h,h⟩⟩
    have h := Nat.prod_primeFactors_of_squarefree sf
    rw [← eq, Finset.prod_filter] at h
    simpa [w, Nat.mul_assoc] using h
  have bin (q : ℕ) : w q ∈ [1,q] := by dsimp only [w]; split <;> simp
  have bound : F ≤ 170881342545502081 := by
    rw [← pr]
    have cap (q : ℕ) (hq : 0 < q) : w q ≤ q := by dsimp only [w]; split <;> omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (cap 19 (by decide)) (cap 31 (by decide))) (cap 223 (by decide))) (cap 607 (by decide))) (cap 991 (by decide))) (cap 1213 (by decide))) (cap 1783 (by decide)))
  rcases hk with rfl | rfl
  · have cert : ∀ a ∈ ([1,19] : List ℕ), ∀ b ∈ ([1,31] : List ℕ), ∀ c ∈ ([1,223] : List ℕ), ∀ d ∈ ([1,607] : List ℕ), ∀ e ∈ ([1,991] : List ℕ), ∀ f ∈ ([1,1213] : List ℕ), ∀ g ∈ ([1,1783] : List ℕ), 
        let m := 4*(a*b*c*d*e*f*g)-3
        m.sqrt^2 = m → m.sqrt < 4199 := by decide +kernel
    have c := cert _ (bin 19) _ (bin 31) _ (bin 223) _ (bin 607) _ (bin 991) _ (bin 1213) _ (bin 1783)
    dsimp only at c
    rw [pr] at c
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
    have f : F = u^2+u+1 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < u+1+1 by omega)
      simp only [Nat.succ_eq_add_one] at eqF
      linear_combination eqF
    have m : 4*F-3=(2*u+1)^2 := by
      rw [f, Nat.sub_eq_iff_eq_add (by omega : 3 ≤ 4*(u^2+u+1))]; ring
    rw [m, Nat.sqrt_eq'] at c
    have := c rfl
    omega
  · have c := bound
    have large := Nat.pow_le_pow_left pk 6
    have mon := Nat.pow_le_pow_right (by omega : 0 < p) (by decide : 7 ≤ 37)
    have hp : p*170881342545502081+170881342545502081 < p^7 := by
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_right p large]
    nlinarith [Nat.mul_le_mul_left (p+1) c]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem layers {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (lo : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31)
    (simple : ∀ q : ℕ, q.Prime → q ≠ 2 → q < 2100 → ¬ q^2 ∣ n)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n)
    (pm : p ∈ n.primeFactors) (donor : 223 ∣ p^n.factorization p+1) (pl : 2100 ≤ p) (pe : Odd (n.factorization p)) :
    (∀ k : ℕ, (k = 3 ∨ k = 37) → ∀ j : ℕ, k^(j+1) ∣ n.factorization p →
      let F := (p^(k^(j+1))+1)/(p^(k^j)+1)
      (∃ q ∈ F.primeFactors, 2100 ≤ q) ∧
      ∀ q ∈ F.primeFactors, q ∈ n.primeFactors ∧ q ∣ p^n.factorization p+1 ∧ orderOf ((p : ZMod q)^2) = k^(j+1) ∧
        k^(j+1) ∣ q-1 ∧
        (2100 ≤ q ∨ (k=3 ∧ ((j=0 ∧ q ∈ ({19,31,223,607,991,1213} : Finset ℕ)) ∨
          (j=1 ∧ q ∈ ({19,991} : Finset ℕ)))) ∨ (k=37 ∧ j=0 ∧ q=223))) ∧
      ∀ a b : ℕ, let d := 3^(a+1)*37^(b+1)
        d ∣ n.factorization p → ∃ q ∈ n.primeFactors, 2100 ≤ q ∧
          q ∣ p^n.factorization p+1 ∧ q ∣ ((Polynomial.cyclotomic (2*d) ℤ).eval (p : ℤ)).natAbs ∧
          orderOf ((p : ZMod q)^2) = d ∧ 2*d ∣ q-1 := by
  have nz := hn.2.ne'
  have one {q : ℕ} (hq : q.Prime) (q2 : q ≠ 2) (ql : q < 2100) (qd : q ∣ n) :
      n.factorization q = 1 := by
    have hs := simple q hq q2 ql
    rw [hq.pow_dvd_iff_le_factorization nz] at hs
    have hp := hq.factorization_pos_of_dvd nz qd
    omega
  have clash {a b c : ℕ} (am : a ∈ n.primeFactors) (bp : b.Prime) (b2 : b ≠ 2)
      (bl : b < 2100) (bd : b ∣ n) (ab : a ≠ b)
      (cp : c.Prime) (c2 : c ≠ 2) (cl : c < 2100) (cb : c ∣ b+1) :
      ¬ c ∣ a^n.factorization a+1 :=
    collision hn am (Nat.mem_primeFactors.mpr ⟨bp,bd,nz⟩) ab (one bp b2 bl bd)
      cp c2 (simple c cp c2 cl) cb
  have sieve {a : ℕ} (am : a ∈ n.primeFactors) (a5 : a ≠ 5) (a19 : a ≠ 19) (a223 : a ≠ 223)
      {q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (qd : q ∣ a^n.factorization a+1) :
      q ∣ n ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 := by
    refine ⟨((Nat.coprime_primes qp Nat.prime_two).mpr q2).dvd_of_dvd_mul_left
      (qd.trans (successor hn am)), ?_, ?_, ?_⟩
    · rintro rfl
      exact clash am (by decide) (by decide) (by decide) h5 a5 qp q2 (by decide) (by decide) qd
    · rintro rfl
      exact clash am (by decide) (by decide) (by decide) h19 a19 qp q2 (by decide) (by decide) qd
    · rintro rfl
      exact clash am (by decide) (by decide) (by decide) h223 a223 qp q2 (by decide) (by decide) qd
  have allsmall := small_factors lo (by
    intro p hp hpn pl ph p223 q hq q2 hd
    apply sieve (Nat.mem_primeFactors.mpr ⟨hp,hpn,nz⟩) (by omega) (by omega) p223 hq q2
    simpa [one hp (by omega) ph hpn] using hd)
  constructor
  · intro k hk j hd
    have kp : k.Prime := by rcases hk with rfl|rfl <;> decide
    have ko : Odd k := by rcases hk with rfl|rfl <;> decide
    let x := p^(k^j)
    have xl : 2100 ≤ x := pl.trans (Nat.le_self_pow (pow_pos kp.pos j).ne' p)
    obtain ⟨F,eqF⟩ := (show x+1 ∣ x^k+1 by simpa using ko.nat_add_dvd_pow_add_pow x 1)
    obtain ⟨u,hu⟩ := hd
    have uo : Odd u := (Nat.odd_mul.mp (hu ▸ pe)).2
    have powd : x^k+1 ∣ p^n.factorization p+1 := by
      rw [hu, pow_mul, pow_succ, pow_mul]
      simpa [x] using uo.nat_add_dvd_pow_add_pow ((p^(k^j))^k) 1
    have fd : F ∣ p^n.factorization p+1 := (eqF ▸ dvd_mul_left _ _).trans powd
    have fpos : F ≠ 0 := by rintro rfl; simp at eqF
    have ftwo : ¬ 2 ∣ F := by
      intro h
      have d := (layer_order kp ko eqF.symm Nat.prime_two h (by rcases hk with rfl|rfl <;> decide)).2
      rcases hk with rfl|rfl <;> norm_num at d
    have large : ∃ q ∈ F.primeFactors, 2100 ≤ q := by
      by_contra! all
      have data {q : ℕ} (hq : q ∈ F.primeFactors) :
          q.Prime ∧ q ≠ 2 ∧ q ∣ n ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 := by
        have qp := Nat.prime_of_mem_primeFactors hq
        have qd := Nat.dvd_of_mem_primeFactors hq
        have q2 : q ≠ 2 := fun eq => ftwo (eq ▸ qd)
        exact ⟨qp,q2,sieve pm (by omega) (by omega) (by omega) qp q2 (qd.trans fd)⟩
      apply layer_size xl hk eqF.symm
      · apply Nat.squarefree_iff_prime_squarefree.mpr
        intro q qp sq
        have qd : q ∣ F := (dvd_mul_right q q).trans sq
        have mem := Nat.mem_primeFactors.mpr ⟨qp,qd,fpos⟩
        have d := data mem
        have cop := ((Nat.coprime_primes qp Nat.prime_two).mpr d.2.1).pow_left 2
        exact simple q qp d.2.1 (all q mem) (cop.dvd_of_dvd_mul_left
          ((by simpa [pow_two] using sq : q^2 ∣ F).trans (fd.trans (successor hn pm))))
      · intro q hq
        obtain ⟨qp,q2,qn,q3,q5,q7⟩ := data hq
        have sm := allsmall q qp qn (all q hq)
        simpa [q2,q3,q5,q7] using sm
    have quotient : (p^(k^(j+1))+1)/(p^(k^j)+1) = F := by
      rw [pow_succ k j, pow_mul]
      change (x^k+1)/(x+1) = F
      rw [eqF,Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
    dsimp only
    rw [quotient]
    refine ⟨large,?_⟩
    intro q qm
    have qp := Nat.prime_of_mem_primeFactors qm
    have qd := Nat.dvd_of_mem_primeFactors qm
    have q2 : q ≠ 2 := fun h => ftwo (h ▸ qd)
    obtain ⟨qn,q3,q5,q7⟩ := sieve pm (by omega) (by omega) (by omega) qp q2 (qd.trans fd)
    have q37 : q ≠ 37 := by
      rintro rfl
      rcases lo 37 qp qn (by decide) with h|h|h|h|h|h <;> omega
    have oq := (layer_order kp ko eqF.symm qp qd (by rcases hk with rfl|rfl <;> omega)).1
    let : Fact k.Prime := ⟨kp⟩
    let : Fact q.Prime := ⟨qp⟩
    have xz : (-(p : ZMod q))^(k^j) = -(x : ZMod q) := by
      rw [(ko.pow (n := j)).neg_pow]
      simp [x]
    have ord : orderOf (-(p : ZMod q)) = k^(j+1) := by
      apply orderOf_eq_prime_pow
      · rw [xz]
        intro h
        rw [h, orderOf_one] at oq
        exact kp.ne_one oq.symm
      · rw [pow_succ, pow_mul, xz, ← oq]
        exact pow_orderOf_eq_one _
    have qnz : -(p : ZMod q) ≠ 0 := by
      intro h
      have ht := pow_orderOf_eq_one (-(p : ZMod q))
      rw [ord,h,zero_pow (pow_pos kp.pos _).ne'] at ht
      exact zero_ne_one ht
    have d := ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one qnz)
    have cop : (orderOf (-(p : ZMod q))).Coprime 2 :=
      ord ▸ (ko.pow (n := j+1)).coprime_two_right
    have square : orderOf ((p : ZMod q)^2) = k^(j+1) := by
      simpa only [neg_sq] using cop.orderOf_pow.trans ord
    refine ⟨Nat.mem_primeFactors.mpr ⟨qp,qn,nz⟩,qd.trans fd,square,d,?_⟩
    by_cases ql : 2100 ≤ q
    · exact Or.inl ql
    · have ex : q ≠ 1783 := by
          rintro rfl
          exact clash pm qp q2 (by decide) qn (by omega)
            (by decide : Nat.Prime 223) (by decide) (by decide) (by decide) donor
      apply Or.inr (small_order_layer hk _ d)
      have sm := allsmall q qp qn (by omega)
      simpa [q2,q3,q5,q7,ex] using sm
  · intro a b
    dsimp only
    intro hd
    have supply {q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (qd : q ∣ p^n.factorization p+1) :=
      sieve pm (by omega) (by omega) (by omega) qp q2 qd
    have no3 : ¬ 3 ∣ p^n.factorization p+1 := fun h =>
      (supply Nat.prime_three (by decide) h).2.1 rfl
    have no37 : ¬ 37 ∣ p^n.factorization p+1 := by
      intro h
      have d := (supply (by decide : Nat.Prime 37) (by decide) h).1
      rcases lo 37 (by decide) d (by decide) with h|h|h|h|h|h <;> omega
    have sq : ¬ 223^2 ∣ p^n.factorization p+1 := fun h =>
      simple 223 (by decide) (by decide) (by decide)
        ((show (223^2).Coprime 2 by decide).dvd_of_dvd_mul_left (h.trans (successor hn pm)))
    obtain ⟨q,qp,ql,qf,qe,ord,div⟩ := mixed_prime pl (Nat.prime_of_mem_primeFactors pm) pe
      no3 no37 sq (fun q qp q2 qd => allsmall q qp (supply qp q2 qd).1) a b hd
    exact ⟨q,Nat.mem_primeFactors.mpr ⟨qp,(supply qp (by omega) qe).1,nz⟩,ql,qe,qf,ord,div⟩

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n →
    (∃ p, (p ∈ n.primeFactors ∧ 223 ∣ p^n.factorization p+1 ∧
      Odd (n.factorization p) ∧ ¬ 223 ∣ n.factorization p) ∧ 2100 ≤ p ∧ p % 3 = 1 ∧ ¬ 223 ∣ p+1 ∧
      orderOf ((p : ZMod 223)^2) = 3 ∧ 3 ∣ n.factorization p ∧
      (((n.factorization p).factorization 3+1)*((n.factorization p).factorization 37+1) ≤
        (n.primeFactors.filter (fun q => 2100 ≤ q ∧ q ∣ p^n.factorization p+1)).card+1) ∧
      (∀ k : ℕ, (k = 3 ∨ k = 37) → ∀ j : ℕ, k^(j+1) ∣ n.factorization p →
      let F := (p^(k^(j+1))+1)/(p^(k^j)+1)
      (∃ q ∈ F.primeFactors, 2100 ≤ q) ∧
      ∀ q ∈ F.primeFactors, q ∈ n.primeFactors ∧ q ∣ p^n.factorization p+1 ∧ orderOf ((p : ZMod q)^2) = k^(j+1) ∧
        k^(j+1) ∣ q-1 ∧
        (2100 ≤ q ∨ (k=3 ∧ ((j=0 ∧ q ∈ ({19,31,223,607,991,1213} : Finset ℕ)) ∨
          (j=1 ∧ q ∈ ({19,991} : Finset ℕ)))) ∨ (k=37 ∧ j=0 ∧ q=223))) ∧
      ∀ a b : ℕ, let d := 3^(a+1)*37^(b+1)
        d ∣ n.factorization p → ∃ q ∈ n.primeFactors, 2100 ≤ q ∧
          q ∣ p^n.factorization p+1 ∧ q ∣ ((Polynomial.cyclotomic (2*d) ℤ).eval (p : ℤ)).natAbs ∧
          orderOf ((p : ZMod q)^2) = d ∧ 2*d ∣ q-1) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n →
    (∃ p, (p ∈ n.primeFactors ∧ 223 ∣ p^n.factorization p+1 ∧
      Odd (n.factorization p) ∧ ¬ 223 ∣ n.factorization p) ∧ 2100 ≤ p ∧ p % 3 = 1 ∧ ¬ 223 ∣ p+1 ∧
      orderOf ((p : ZMod 223)^2) = 37 ∧ 37 ∣ n.factorization p ∧
      (((n.factorization p).factorization 3+1)*((n.factorization p).factorization 37+1) ≤
        (n.primeFactors.filter (fun q => 2100 ≤ q ∧ q ∣ p^n.factorization p+1)).card+1) ∧
      (∀ k : ℕ, (k = 3 ∨ k = 37) → ∀ j : ℕ, k^(j+1) ∣ n.factorization p →
      let F := (p^(k^(j+1))+1)/(p^(k^j)+1)
      (∃ q ∈ F.primeFactors, 2100 ≤ q) ∧
      ∀ q ∈ F.primeFactors, q ∈ n.primeFactors ∧ q ∣ p^n.factorization p+1 ∧ orderOf ((p : ZMod q)^2) = k^(j+1) ∧
        k^(j+1) ∣ q-1 ∧
        (2100 ≤ q ∨ (k=3 ∧ ((j=0 ∧ q ∈ ({19,31,223,607,991,1213} : Finset ℕ)) ∨
          (j=1 ∧ q ∈ ({19,991} : Finset ℕ)))) ∨ (k=37 ∧ j=0 ∧ q=223))) ∧
      ∀ a b : ℕ, let d := 3^(a+1)*37^(b+1)
        d ∣ n.factorization p → ∃ q ∈ n.primeFactors, 2100 ≤ q ∧
          q ∣ p^n.factorization p+1 ∧ q ∣ ((Polynomial.cyclotomic (2*d) ℤ).eval (p : ℤ)).natAbs ∧
          orderOf ((p : ZMod q)^2) = d ∧ 2*d ∣ q-1) → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n →
    (∃ p, (p ∈ n.primeFactors ∧ 223 ∣ p^n.factorization p+1 ∧
      Odd (n.factorization p) ∧ ¬ 223 ∣ n.factorization p) ∧ 2100 ≤ p ∧ p % 3 = 1 ∧ ¬ 223 ∣ p+1 ∧
      orderOf ((p : ZMod 223)^2) = 111 ∧ 111 ∣ n.factorization p ∧
      (((n.factorization p).factorization 3+1)*((n.factorization p).factorization 37+1) ≤
        (n.primeFactors.filter (fun q => 2100 ≤ q ∧ q ∣ p^n.factorization p+1)).card+1) ∧
      (∀ k : ℕ, (k = 3 ∨ k = 37) → ∀ j : ℕ, k^(j+1) ∣ n.factorization p →
      let F := (p^(k^(j+1))+1)/(p^(k^j)+1)
      (∃ q ∈ F.primeFactors, 2100 ≤ q) ∧
      ∀ q ∈ F.primeFactors, q ∈ n.primeFactors ∧ q ∣ p^n.factorization p+1 ∧ orderOf ((p : ZMod q)^2) = k^(j+1) ∧
        k^(j+1) ∣ q-1 ∧
        (2100 ≤ q ∨ (k=3 ∧ ((j=0 ∧ q ∈ ({19,31,223,607,991,1213} : Finset ℕ)) ∨
          (j=1 ∧ q ∈ ({19,991} : Finset ℕ)))) ∨ (k=37 ∧ j=0 ∧ q=223))) ∧
      ∀ a b : ℕ, let d := 3^(a+1)*37^(b+1)
        d ∣ n.factorization p → ∃ q ∈ n.primeFactors, 2100 ≤ q ∧
          q ∣ p^n.factorization p+1 ∧ q ∣ ((Polynomial.cyclotomic (2*d) ℤ).eval (p : ℤ)).natAbs ∧
          orderOf ((p : ZMod q)^2) = d ∧ 2*d ∣ q-1) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2.H4 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223
  rintro ⟨p,D,pl,p3,pn,orders,ed⟩
  have big := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1,ha z hz⟩) hb
  have sim : ∀ q : ℕ, q.Prime → q ≠ 2 → q < 2100 → ¬ q^2 ∣ n :=
    fun q qp q2 ql qs => (Nat.not_le_of_gt ql) (big q ((hS q).mpr ⟨qp,q2,qs⟩))
  have tower := layers hn hlo sim h5 h19 h223 D.1 D.2.1 pl D.2.2.1
  let T := n.primeFactors.filter (fun q => 2100 ≤ q ∧ q ∣ p^n.factorization p+1)
  have grid := count_orders D.2.2.1.pos.ne' T (fun q => orderOf ((p : ZMod q)^2))
    (by
      intro k hk j hd
      obtain ⟨⟨q,qf,ql⟩,all⟩ := tower.1 k hk j hd
      obtain ⟨qn,qe,ord,_⟩ := all q qf
      exact ⟨q,Finset.mem_filter.mpr ⟨qn,ql,qe⟩,ord⟩)
    (by
      intro a b hd
      obtain ⟨q,qn,ql,qe,_,ord,_⟩ := tower.2 a b hd
      exact ⟨q,Finset.mem_filter.mpr ⟨qn,ql,qe⟩,ord⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at orders
  rcases orders with o|o|o
  · have h := hA n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223 ⟨p,D,pl,p3,pn,o,o ▸ ed,grid,tower⟩
    omega
  · have h := hB n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223 ⟨p,D,pl,p3,pn,o,o ▸ ed,grid,tower⟩
    omega
  · have h := hC n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223 ⟨p,D,pl,p3,pn,o,o ▸ ed,grid,tower⟩
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H4_R2
