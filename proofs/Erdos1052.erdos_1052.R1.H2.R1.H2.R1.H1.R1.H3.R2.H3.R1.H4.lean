import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R2.H3.R1.H4: hypothesis H4 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R2.H3.R1
-- Credit: @KevinBigham

namespace H4PackingProof
private def a0 := 2147483648
private def a1 := 5091590144
private def a2 := 69300817
private def a3 := 2079833983
private def a4 := 4194271
private def a5 := 1769281
private def a6 := 16248703
private def a7 := 5091590143
private def a8 := 67108352
private def a9 := 7482623617
private def b0 := 8662657
private def b1 := 957777706561
private def b2 := 478885070977
private def b3 := 233802565
private def b4 := 478830393343
private def b5 := 2147483647
private def b6 := 33277345663
private def b7 := 16777183
private def b8 := 274843811905
private def b9 := 467663557
private def c0 := 14965158481
private def c1 := 1048573
private def c2 := 162930573841
private def c3 := 567712300543
private def c4 := 116916224
private def c5 := 16248704
private def c6 := 8588869633
private def c7 := 116916223
private def c8 := 259979263
private def c9 := 2079580225
private def d0 := 1073733343
private def d1 := 2147477503
private def d2 := 116901505
private def d3 := 524287
private def d4 := 1108813087
private def d5 := 536866807
private def d6 := 2270849203777
private def d7 := 4541727598657
private def d8 := 56616577
private def d9 := 927605956417
private def e0 := 233832001
private def e1 := 259979264
private def e2 := 636452864
private def e3 := 2545484305
private def e4 := 17592186036223
private def e5 := 10427494261921
private def e6 := 17589899625025
private def e7 := 1048447
private def e8 := 20363888965
private def e9 := 1915321565185
private def f0 := 4259491883137
private def f1 := 58457665
private def f2 := 636452863
private def f3 := 3653185
private def f4 := 7305925
private def f5 := 7246921537
private def f6 := 4194272
private def f7 := 19886533
private def f8 := 262111
private def f9 := 33554167
private def g0 := 35184094183423
private def g1 := 68710547521
private def g2 := 67108351
private def g3 := 233803903
private def g4 := 554410112
private def g5 := 5049544436497
private def g6 := 270721
private def g7 := 1870644865
private def g8 := 1108813088
private def g9 := 1015423
private def h5 := 3538117
private def h6 := 14154247
private def h7 := 1769282
private def h9 := 549684363793
private def i0 := 137420341381
private def i1 := 155383
private def i2 := 233803904
private def i3 := 536866808
private def i4 := 2031104
private def i5 := 131071
private def i6 := 4159668223
private def i7 := 17592051531775
private def i8 := 18166910517247
private def i9 := 4259499997183

private def Qval : ℕ := 59649589127497217
private def Unum : ℕ := 536977087
private def Uden : ℕ := 536870912
private def Lnum : ℕ := 536977087 * (10 ^ 15 - 1)
private def Lden : ℕ := 536870912 * 10 ^ 15

private lemma L_le_bound {R : ℕ}
    (hR : R = 5704689200685129054721 ∨ R = 407477800048937789623) :
    (Lnum : ℚ) / (Lden : ℚ) ≤
      (536977087 / 536870912 : ℚ) /
        ((1 + 1 / (2 : ℚ) ^ 128) * (1 + 1 / (Qval : ℚ) ^ 2) * (1 + 1 / (R : ℚ) ^ 2)) := by
  rcases hR with rfl | rfl <;> norm_num [Lnum, Lden, Qval]

private lemma Q_le_R {R : ℕ}
    (hR : R = 5704689200685129054721 ∨ R = 407477800048937789623) : Qval < R := by
  rcases hR with rfl | rfl <;> norm_num [Qval]

private lemma qr_tail_num_bound {R : ℕ}
    (hR : R = 5704689200685129054721 ∨ R = 407477800048937789623) :
    ((Qval : ℚ) / ((Qval : ℚ) - 4)) * ((R : ℚ) / ((R : ℚ) - 8)) ≤
      ((10 ^ 15 + 1 : ℕ) : ℚ) / ((10 ^ 15 : ℕ) : ℚ) := by
  rcases hR with rfl | rfl <;> norm_num [Qval]

/- ### 1. Telescoping doubling product inequality in `ℚ` -/

private lemma ratio_anti {a b : ℚ} (hb : 0 < b) (hab : b ≤ a) :
    (a + 2) / (a + 1) ≤ (b + 2) / (b + 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma prod_ratio_le_aux (n : ℕ) {f : ℕ → ℚ} {y0 : ℚ}
    (hy0 : 0 < y0) (hf : ∀ i < n, (2 : ℚ) ^ i * y0 ≤ f i) :
    ∏ i ∈ Finset.range n, (f i + 2) / (f i + 1) ≤
      (2 : ℚ) ^ n * (y0 + 2) / ((2 : ℚ) ^ n * y0 + 2) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, pow_zero, one_mul]
    rw [div_self (by linarith)]
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have hih := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hfn : (2 : ℚ) ^ n * y0 ≤ f n := hf n (Nat.lt_succ_self n)
    have hpos2 : (0 : ℚ) < (2 : ℚ) ^ n * y0 := by positivity
    have hstep : (f n + 2) / (f n + 1) ≤ ((2 : ℚ) ^ n * y0 + 2) / ((2 : ℚ) ^ n * y0 + 1) :=
      ratio_anti hpos2 hfn
    have hnonneg : (0 : ℚ) ≤ (f n + 2) / (f n + 1) := by
      have : (0 : ℚ) < f n := lt_of_lt_of_le hpos2 hfn
      positivity
    have hmul := mul_le_mul hih hstep hnonneg (by positivity)
    refine hmul.trans ?_
    have h1 : (0 : ℚ) < (2 : ℚ) ^ n * y0 + 2 := by linarith
    have h2 : (0 : ℚ) < (2 : ℚ) ^ n * y0 + 1 := by linarith
    have h3 : (0 : ℚ) < (2 : ℚ) ^ (n + 1) * y0 + 2 := by
      have : (0 : ℚ) < (2 : ℚ) ^ (n + 1) * y0 := by positivity
      linarith
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h1 h2) h3]
    apply le_of_eq
    rw [pow_succ]
    ring

private lemma prod_ratio_le_of_doubling {n : ℕ} {f : ℕ → ℚ} {y0 : ℚ}
    (hy0 : 0 < y0) (hf : ∀ i < n, (2 : ℚ) ^ i * y0 ≤ f i) :
    ∏ i ∈ Finset.range n, (f i + 2) / (f i + 1) ≤ (y0 + 2) / y0 := by
  refine (prod_ratio_le_aux n hy0 hf).trans ?_
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  rw [div_le_div_iff₀ (by nlinarith) hy0]
  nlinarith

private lemma one_le_prod_rat {α : Type*} [DecidableEq α]
    {s : Finset α} {f : α → ℚ} (h1 : ∀ x ∈ s, 1 ≤ f x) :
    1 ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := h1 a (Finset.mem_insert_self a t)
    have ht1 := ih (fun x hx => h1 x (Finset.mem_insert_of_mem hx))
    nlinarith

private lemma prod_le_prod_of_subset_ge_one {α : Type*} [DecidableEq α]
    {s t : Finset α} {f : α → ℚ} (hst : s ⊆ t) (h1 : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hst]
  have hge : 1 ≤ ∏ x ∈ t \ s, f x :=
    one_le_prod_rat (fun x hx => h1 x (Finset.mem_sdiff.mp hx).1)
  have hnn : 0 ≤ ∏ x ∈ s, f x :=
    Finset.prod_nonneg (fun x hx => by linarith [h1 x (hst hx)])
  nlinarith

private lemma prod_le_prod_range_of_inj {α : Type*} [DecidableEq α]
    {s : Finset α} {N : ℕ} {g : α → ℕ} {u : α → ℚ} {v : ℕ → ℚ}
    (hg_lt : ∀ x ∈ s, g x < N)
    (hg_inj : Set.InjOn g s)
    (huv : ∀ x ∈ s, u x ≤ v (g x))
    (hu0 : ∀ x ∈ s, 0 ≤ u x)
    (hv1 : ∀ i < N, 1 ≤ v i) :
    ∏ x ∈ s, u x ≤ ∏ i ∈ Finset.range N, v i := by
  calc ∏ x ∈ s, u x
      ≤ ∏ x ∈ s, v (g x) := Finset.prod_le_prod hu0 huv
    _ = ∏ i ∈ s.image g, v i := (Finset.prod_image (by simpa [Set.InjOn] using hg_inj)).symm
    _ ≤ ∏ i ∈ Finset.range N, v i :=
        prod_le_prod_of_subset_ge_one
          (fun i hi => by
            rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
            exact Finset.mem_range.mpr (hg_lt x hx))
          (fun i hi => hv1 i (Finset.mem_range.mp hi))

/- ### 2. Forest-to-starts product bound via maximal chain peeling -/

private lemma two_mul_le_succ_of_dvd {q p : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hd : q ∣ p + 1) : 2 * q ≤ p + 1 := by
  have h2p : 2 ∣ p + 1 := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨m + 1, by omega⟩
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2p hd)

private noncomputable def buildChain (A : Finset ℕ) : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | k + 1, x =>
    if h : ∃ p ∈ A, x ∣ p + 1 then
      x :: buildChain A k (Classical.choose h)
    else [x]

private lemma buildChain_spec (A : Finset ℕ)
    (hA_prime : ∀ p ∈ A, p.Prime ∧ 3 ≤ p) :
    ∀ k x, x ∈ A → (A.filter (· > x)).card ≤ k →
      let L := buildChain A k x
      ∃ hL : L ≠ [],
        L[0]'(List.length_pos_of_ne_nil hL) = x ∧
        (∀ y ∈ L, y ∈ A) ∧
        (∀ i, (hi : i + 1 < L.length) → L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) ∧
        (∀ p ∈ A, ¬ L.getLast hL ∣ p + 1) := by
  intro k
  induction k with
  | zero =>
    intro x hx hcard
    have hno : ∀ p ∈ A, ¬ x ∣ p + 1 := by
      intro p hp hd
      have h2 := two_mul_le_succ_of_dvd (hA_prime x hx).1 (hA_prime x hx).2
        (hA_prime p hp).1 (hA_prime p hp).2 hd
      have hgt : p > x := by have := (hA_prime x hx).2; omega
      have hmem : p ∈ A.filter (· > x) := Finset.mem_filter.mpr ⟨hp, hgt⟩
      have hpos := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    refine ⟨by simp [buildChain], rfl, ?_, ?_, ?_⟩
    · intro y hy
      simp only [buildChain, List.mem_singleton] at hy
      exact hy ▸ hx
    · intro i hi
      simp [buildChain] at hi
    · simpa [buildChain] using hno
  | succ k ih =>
    intro x hx hcard
    by_cases h : ∃ p ∈ A, x ∣ p + 1
    · set y := Classical.choose h
      have hyA : y ∈ A := (Classical.choose_spec h).1
      have hxy : x ∣ y + 1 := (Classical.choose_spec h).2
      have h2xy : 2 * x ≤ y + 1 :=
        two_mul_le_succ_of_dvd (hA_prime x hx).1 (hA_prime x hx).2
          (hA_prime y hyA).1 (hA_prime y hyA).2 hxy
      have hlt : x < y := by have := (hA_prime x hx).2; omega
      have hsub : A.filter (· > y) ⊂ A.filter (· > x) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨y, Finset.mem_filter.mpr ⟨hyA, hlt⟩, by simp⟩
        · intro z hz
          have ⟨hzA, hzy⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hzA, lt_trans hlt hzy⟩
      have hcard' : (A.filter (· > y)).card ≤ k := by
        have := Finset.card_lt_card hsub
        omega
      obtain ⟨hL', hhead', hmem', hstep', hlast'⟩ := ih y hyA hcard'
      have hdef : buildChain A (k + 1) x = x :: buildChain A k y := by
        simp [buildChain, h, y]
      refine ⟨by rw [hdef]; simp, ?_, ?_, ?_, ?_⟩
      · simp [hdef]
      · intro z hz
        rw [hdef] at hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hx
        · exact hmem' z hz'
      · intro i hi
        cases i with
        | zero =>
          simp only [hdef, List.getElem_cons_zero, List.getElem_cons_succ, hhead']
          exact ⟨hxy, h2xy⟩
        | succ j =>
          simp only [hdef, List.getElem_cons_succ]
          exact hstep' j (by simpa [hdef] using hi)
      · intro p hp
        have hgl : (buildChain A (k + 1) x).getLast (by rw [hdef]; simp) =
            (buildChain A k y).getLast hL' := by
          simp [hdef, List.getLast_cons hL']
        rw [hgl]
        exact hlast' p hp
    · have hdef : buildChain A (k + 1) x = [x] := by simp [buildChain, h]
      refine ⟨by rw [hdef]; simp, by simp [hdef], ?_, ?_, ?_⟩
      · intro z hz
        rw [hdef, List.mem_singleton] at hz
        exact hz ▸ hx
      · intro i hi
        simp [hdef] at hi
      · intro p hp hd
        have hgl : (buildChain A (k + 1) x).getLast (by rw [hdef]; simp) = x := by
          simp [hdef]
        rw [hgl] at hd
        exact h ⟨p, hp, hd⟩

private lemma chain_doubling {L : List ℕ} (hL : L ≠ [])
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1) :
    ∀ i, (hi : i < L.length) →
      2 ^ i * (L[0]'(List.length_pos_of_ne_nil hL) - 1) ≤ L[i] - 1 := by
  intro i
  induction i with
  | zero =>
    intro _; simp
  | succ i ih =>
    intro hi
    have hi' : i < L.length := Nat.lt_of_succ_lt hi
    have hprev := ih hi'
    have hs := hstep i hi
    have hli : 3 ≤ L[i] := hge3 _ (List.getElem_mem hi')
    have hli1 : 3 ≤ L[i + 1] := hge3 _ (List.getElem_mem hi)
    have h2 : 2 * (L[i] - 1) ≤ L[i + 1] - 1 := by omega
    calc 2 ^ (i + 1) * (L[0]'(List.length_pos_of_ne_nil hL) - 1)
        = 2 * (2 ^ i * (L[0]'(List.length_pos_of_ne_nil hL) - 1)) := by ring
      _ ≤ 2 * (L[i] - 1) := Nat.mul_le_mul_left 2 hprev
      _ ≤ L[i + 1] - 1 := h2

private lemma chain_strictMono {L : List ℕ}
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1) :
    ∀ i j, (hi : i < L.length) → (hj : j < L.length) → i < j → L[i] < L[j] := by
  intro i j hi hj hij
  induction j with
  | zero => omega
  | succ j ih =>
    have hj' : j < L.length := Nat.lt_of_succ_lt hj
    have hs := hstep j hj
    have hlj : 3 ≤ L[j] := hge3 _ (List.getElem_mem hj')
    have hlt1 : L[j] < L[j + 1] := by omega
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
    · exact lt_trans (ih hj' hlt) hlt1
    · exact hlt1

private lemma chain_prod_le {L : List ℕ} (hL : L ≠ [])
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1) :
    ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤
      ((L[0]'(List.length_pos_of_ne_nil hL) : ℚ) + 1) /
        ((L[0]'(List.length_pos_of_ne_nil hL) : ℚ) - 1) := by
  have hLpos : 0 < L.length := List.length_pos_of_ne_nil hL
  have hnodup : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    ext
    dsimp only at heq ⊢
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (chain_strictMono hge3 hstep i j hi hj hlt) heq
    · exact ne_of_gt (chain_strictMono hge3 hstep j i hj hi hgt) heq
  have hfin_eq : ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p =
      ∏ i ∈ Finset.range L.length, ((L.getD i 0 : ℚ) + 1) / (L.getD i 0 : ℚ) := by
    rw [List.prod_toFinset _ hnodup]
    clear hnodup hge3 hstep hL hLpos
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [Finset.prod_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, mul_comm]
      rw [ih]
  rw [hfin_eq]
  have hx0_ge3 : 3 ≤ L[0]'hLpos := hge3 _ (List.getElem_mem hLpos)
  have hy0 : (0 : ℚ) < (L[0]'hLpos : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (L[0]'hLpos : ℚ) := by exact_mod_cast hx0_ge3
    linarith
  have hcongr : ∏ i ∈ Finset.range L.length, ((L.getD i 0 : ℚ) + 1) / (L.getD i 0 : ℚ) =
      ∏ i ∈ Finset.range L.length, (((L.getD i 0 : ℚ) - 1) + 2) / (((L.getD i 0 : ℚ) - 1) + 1) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    ring
  rw [hcongr]
  have hdbl := chain_doubling hL hge3 hstep
  have hle := prod_ratio_le_of_doubling (n := L.length)
    (f := fun i => (L.getD i 0 : ℚ) - 1) (y0 := (L[0]'hLpos : ℚ) - 1) hy0 (fun i hi => by
      have hget : L.getD i 0 = L[i] := List.getD_eq_getElem _ _ hi
      rw [hget]
      have h1 := hdbl i hi
      have hli : 3 ≤ L[i] := hge3 _ (List.getElem_mem hi)
      have h1q : ((2 ^ i * (L[0]'hLpos - 1) : ℕ) : ℚ) ≤ ((L[i] - 1 : ℕ) : ℚ) := by exact_mod_cast h1
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_sub (by omega : 1 ≤ L[0]'hLpos), Nat.cast_sub (by omega : 1 ≤ L[i]),
        Nat.cast_one] at h1q
      exact h1q)
  refine hle.trans_eq ?_
  ring

private lemma forest_prod_le {A : Finset ℕ}
    (hA_prime : ∀ p ∈ A, p.Prime ∧ 3 ≤ p)
    (hA_uniq : ∀ q ∈ A, ∀ p₁ ∈ A, ∀ p₂ ∈ A, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂) :
    ∏ p ∈ A, ((p : ℚ) + 1) / p ≤
      ∏ s ∈ A.filter (fun s => ∀ r ∈ A, ¬ r ∣ s + 1), ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
  classical
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | h m ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    · set s := A.min' hne
      have hsA : s ∈ A := Finset.min'_mem A hne
      have hsStart : s ∈ A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1) := by
        refine Finset.mem_filter.mpr ⟨hsA, fun r hr hd => ?_⟩
        have h2 := two_mul_le_succ_of_dvd (hA_prime r hr).1 (hA_prime r hr).2
          (hA_prime s hsA).1 (hA_prime s hsA).2 hd
        have hle := Finset.min'_le A r hr
        have hr3 := (hA_prime r hr).2
        omega
      obtain ⟨hL, hhead, hmemL, hstepL, hlastL⟩ :=
        buildChain_spec A hA_prime (A.filter (· > s)).card s hsA le_rfl
      set L := buildChain A (A.filter (· > s)).card s
      set C := L.toFinset
      have hCA : C ⊆ A := fun y hy => hmemL y (List.mem_toFinset.mp hy)
      have hsC : s ∈ C := by
        rw [List.mem_toFinset, ← hhead]
        exact List.getElem_mem (List.length_pos_of_ne_nil hL)
      set A' := A \ C
      have hA'sub : A' ⊆ A := Finset.sdiff_subset
      have hcard' : A'.card < m := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hCA ⟨s, hsC⟩)
      have hIH := ih A'.card hcard'
        (fun p hp => hA_prime p (hA'sub hp))
        (fun q hq p₁ hp₁ p₂ hp₂ => hA_uniq q (hA'sub hq) p₁ (hA'sub hp₁) p₂ (hA'sub hp₂))
        rfl
      have hchain : ∏ p ∈ C, ((p : ℚ) + 1) / p ≤ ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
        have hcp := chain_prod_le hL (fun y hy => (hA_prime y (hmemL y hy)).2)
          (fun i hi => (hstepL i hi).2)
        rw [← hhead]
        exact hcp
      have hstarts_sub : A'.filter (fun u => ∀ r ∈ A', ¬ r ∣ u + 1) ⊆
          (A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1)).erase s := by
        intro u hu
        have ⟨huA', huNo⟩ := Finset.mem_filter.mp hu
        have ⟨huA, huNC⟩ := Finset.mem_sdiff.mp huA'
        refine Finset.mem_erase.mpr ⟨fun h => huNC (h ▸ hsC), Finset.mem_filter.mpr ⟨huA, ?_⟩⟩
        intro r hrA hdru
        by_cases hrC : r ∈ C
        · have hrL : r ∈ L := List.mem_toFinset.mp hrC
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrL
          by_cases hi1 : i + 1 < L.length
          · have hd1 : L[i] ∣ L[i + 1] + 1 := (hstepL i hi1).1
            have hLi1A : L[i + 1] ∈ A := hmemL _ (List.getElem_mem hi1)
            have heq := hA_uniq L[i] hrA u huA L[i + 1] hLi1A hdru hd1
            exact huNC (List.mem_toFinset.mpr (heq ▸ List.getElem_mem hi1))
          · have hilast : i = L.length - 1 := by omega
            have hgl : L[i] = L.getLast hL := by
              rw [List.getLast_eq_getElem]
              congr 1
            exact hlastL u huA (hgl ▸ hdru)
        · exact huNo r (Finset.mem_sdiff.mpr ⟨hrA, hrC⟩) hdru
      have hst_ge1 : ∀ t ∈ (A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1)).erase s,
          (1 : ℚ) ≤ ((t : ℚ) + 1) / ((t : ℚ) - 1) := by
        intro t ht
        have htA : t ∈ A := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ht)).1
        have ht3 : (3 : ℚ) ≤ (t : ℚ) := by exact_mod_cast (hA_prime t htA).2
        rw [one_le_div (by linarith)]
        linarith
      have hprod_st := prod_le_prod_of_subset_ge_one hstarts_sub hst_ge1
      have hprod_split : ∏ p ∈ A, ((p : ℚ) + 1) / p =
          (∏ p ∈ C, ((p : ℚ) + 1) / p) * (∏ p ∈ A', ((p : ℚ) + 1) / p) := by
        rw [mul_comm, Finset.prod_sdiff hCA]
      rw [hprod_split]
      have hnnA' : 0 ≤ ∏ p ∈ A', ((p : ℚ) + 1) / p :=
        Finset.prod_nonneg (fun p _ => by positivity)
      have hnnS : 0 ≤ ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
        have hs3 : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (hA_prime s hsA).2
        have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
        positivity
      calc (∏ p ∈ C, ((p : ℚ) + 1) / p) * (∏ p ∈ A', ((p : ℚ) + 1) / p)
          ≤ (((s : ℚ) + 1) / ((s : ℚ) - 1)) *
              (∏ u ∈ A'.filter (fun u => ∀ r ∈ A', ¬ r ∣ u + 1), ((u : ℚ) + 1) / ((u : ℚ) - 1)) :=
            mul_le_mul hchain hIH hnnA' hnnS
        _ ≤ (((s : ℚ) + 1) / ((s : ℚ) - 1)) *
              (∏ u ∈ (A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1)).erase s,
                ((u : ℚ) + 1) / ((u : ℚ) - 1)) :=
            mul_le_mul_of_nonneg_left hprod_st hnnS
        _ = ∏ u ∈ A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1), ((u : ℚ) + 1) / ((u : ℚ) - 1) :=
            Finset.mul_prod_erase _ (fun u : ℕ => ((u : ℚ) + 1) / ((u : ℚ) - 1)) hsStart

/- ### 3. Mersenne tail and pure `{Q, R}`-sink tail bounds -/

private lemma mersenne_tail_bound {S : Finset ℕ} {mk : ℕ}
    (hmk : 13 ≤ mk)
    (hS : ∀ s ∈ S, s + 1 = 2 ^ ((s + 1).factorization 2) ∧ mk ≤ (s + 1).factorization 2) :
    ∏ s ∈ S, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤
      ((2 ^ (mk - 1) : ℕ) : ℚ) / (((2 ^ (mk - 1) - 2 : ℕ) : ℚ)) := by
  let N := S.sup (fun s : ℕ => (s + 1).factorization 2) + 1
  let v : ℕ → ℚ := fun i => (((2 ^ (mk - 1 + i) - 2 : ℕ) : ℚ) + 2) / (((2 ^ (mk - 1 + i) - 2 : ℕ) : ℚ) + 1)
  have h2ge4 : ∀ i : ℕ, 4 ≤ 2 ^ (mk - 1 + i) := by
    intro i
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (mk - 1 + i) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle_range : ∏ s ∈ S, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ ∏ i ∈ Finset.range N, v i := by
    refine prod_le_prod_range_of_inj
      (g := fun s : ℕ => (s + 1).factorization 2 - mk)
      (u := fun s : ℕ => ((s : ℚ) + 1) / ((s : ℚ) - 1))
      (v := v) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      have hsup : (s + 1).factorization 2 ≤ S.sup (fun x : ℕ => (x + 1).factorization 2) :=
        Finset.le_sup (f := fun x : ℕ => (x + 1).factorization 2) hs
      omega
    · intro s₁ hs₁ s₂ hs₂ heq
      dsimp only at heq
      have h1 := hS s₁ hs₁
      have h2 := hS s₂ hs₂
      have hf : (s₁ + 1).factorization 2 = (s₂ + 1).factorization 2 := by omega
      have : s₁ + 1 = s₂ + 1 := by rw [h1.1, h2.1, hf]
      omega
    · intro s hs
      obtain ⟨hpow, hge⟩ := hS s hs
      set e := (s + 1).factorization 2
      have hexp : mk - 1 + (e - mk) = e - 1 := by omega
      have he4 : 4 ≤ 2 ^ (e - 1) := by rw [← hexp]; exact h2ge4 (e - mk)
      have hs_eq : (s : ℚ) + 1 = 2 * ((2 ^ (e - 1) : ℕ) : ℚ) := by
        have hnat : s + 1 = 2 * 2 ^ (e - 1) := by
          rw [hpow, ← pow_succ']
          congr 1; omega
        exact_mod_cast hnat
      have hs_sub : (s : ℚ) - 1 = 2 * (((2 ^ (e - 1) : ℕ) : ℚ) - 1) := by linarith
      dsimp only [v]
      rw [hexp, Nat.cast_sub (by omega : 2 ≤ 2 ^ (e - 1)), Nat.cast_ofNat]
      rw [hs_eq, hs_sub]
      apply le_of_eq
      have h4q : (4 : ℚ) ≤ ((2 ^ (e - 1) : ℕ) : ℚ) := by exact_mod_cast he4
      rw [div_eq_div_iff (by linarith) (by linarith)]
      ring
    · intro s hs
      obtain ⟨hpow, hge⟩ := hS s hs
      have h2s : 4 ≤ s + 1 := by
        rw [hpow]
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (s + 1).factorization 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hs3 : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (show 3 ≤ s by omega)
      have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
      positivity
    · intro i _
      dsimp only [v]
      have : (0 : ℚ) ≤ ((2 ^ (mk - 1 + i) - 2 : ℕ) : ℚ) := by positivity
      rw [one_le_div (by linarith)]
      linarith
  refine hle_range.trans ?_
  have h40 : 4 ≤ 2 ^ (mk - 1) := by simpa using h2ge4 0
  have hy0 : (0 : ℚ) < ((2 ^ (mk - 1) - 2 : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < 2 ^ (mk - 1) - 2 by omega)
  have hres := prod_ratio_le_of_doubling (n := N)
    (f := fun i => ((2 ^ (mk - 1 + i) - 2 : ℕ) : ℚ))
    (y0 := ((2 ^ (mk - 1) - 2 : ℕ) : ℚ)) hy0 (fun i _ => by
      have hnat : 2 ^ i * (2 ^ (mk - 1) - 2) ≤ 2 ^ (mk - 1 + i) - 2 := by
        have h1 : 2 ^ i * 2 ≥ 2 := by
          have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
          omega
        have hmul : 2 ^ i * (2 ^ (mk - 1) - 2) + 2 ^ i * 2 = 2 ^ i * 2 ^ (mk - 1) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 2 ≤ 2 ^ (mk - 1))]
        have hpow : 2 ^ i * 2 ^ (mk - 1) = 2 ^ (mk - 1 + i) := by
          rw [mul_comm, ← pow_add]
        omega
      have hq : ((2 ^ i * (2 ^ (mk - 1) - 2) : ℕ) : ℚ) ≤ ((2 ^ (mk - 1 + i) - 2 : ℕ) : ℚ) := by
        exact_mod_cast hnat
      simpa [Nat.cast_mul, Nat.cast_pow] using hq)
  refine hres.trans_eq ?_
  rw [Nat.cast_sub (by omega : 2 ≤ 2 ^ (mk - 1)), Nat.cast_ofNat]
  ring

private lemma qr_fiber_bound {F : Finset ℕ} {M : ℕ} (hM : 8 ≤ M)
    (hF : ∀ s ∈ F, s + 1 = 2 ^ ((s + 1).factorization 2) * M ∧ 1 ≤ (s + 1).factorization 2) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (M : ℚ) / ((M : ℚ) - 2) := by
  let N := F.sup (fun s : ℕ => (s + 1).factorization 2) + 1
  let v : ℕ → ℚ := fun i => (((2 ^ i * M - 2 : ℕ) : ℚ) + 2) / (((2 ^ i * M - 2 : ℕ) : ℚ) + 1)
  have hge8 : ∀ i : ℕ, 8 ≤ 2 ^ i * M := fun i => by
    have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    nlinarith
  have hle_range : ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ ∏ i ∈ Finset.range N, v i := by
    refine prod_le_prod_range_of_inj
      (g := fun s : ℕ => (s + 1).factorization 2 - 1)
      (u := fun s : ℕ => ((s : ℚ) + 1) / ((s : ℚ) - 1))
      (v := v) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      have hsup : (s + 1).factorization 2 ≤ F.sup (fun x : ℕ => (x + 1).factorization 2) :=
        Finset.le_sup (f := fun x : ℕ => (x + 1).factorization 2) hs
      omega
    · intro s₁ hs₁ s₂ hs₂ heq
      dsimp only at heq
      have h1 := hF s₁ hs₁
      have h2 := hF s₂ hs₂
      have hf : (s₁ + 1).factorization 2 = (s₂ + 1).factorization 2 := by omega
      have : s₁ + 1 = s₂ + 1 := by rw [h1.1, h2.1, hf]
      omega
    · intro s hs
      obtain ⟨hpow, hge1⟩ := hF s hs
      set i := (s + 1).factorization 2 - 1
      have hs_eq : (s : ℚ) + 1 = 2 * ((2 ^ i * M : ℕ) : ℚ) := by
        have hnat : s + 1 = 2 * (2 ^ i * M) := by
          rw [hpow, ← mul_assoc, ← pow_succ']
          congr 2; omega
        exact_mod_cast hnat
      have hs_sub : (s : ℚ) - 1 = 2 * (((2 ^ i * M : ℕ) : ℚ) - 1) := by linarith
      dsimp only [v]
      rw [Nat.cast_sub (by have := hge8 i; omega : 2 ≤ 2 ^ i * M), Nat.cast_ofNat]
      rw [hs_eq, hs_sub]
      apply le_of_eq
      have h8q : (8 : ℚ) ≤ ((2 ^ i * M : ℕ) : ℚ) := by exact_mod_cast hge8 i
      rw [div_eq_div_iff (by linarith) (by linarith)]
      ring
    · intro s hs
      obtain ⟨hpow, hge1⟩ := hF s hs
      have h8s : 8 ≤ s + 1 := by
        rw [hpow]
        have : 1 ≤ 2 ^ (s + 1).factorization 2 := Nat.one_le_two_pow
        nlinarith
      have hs7 : (7 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (show 7 ≤ s by omega)
      have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
      positivity
    · intro i _
      dsimp only [v]
      have : (0 : ℚ) ≤ ((2 ^ i * M - 2 : ℕ) : ℚ) := by positivity
      rw [one_le_div (by linarith)]
      linarith
  refine hle_range.trans ?_
  have hy0 : (0 : ℚ) < (M : ℚ) - 2 := by
    have : (8 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
    linarith
  have hres := prod_ratio_le_of_doubling (n := N)
    (f := fun i => ((2 ^ i * M - 2 : ℕ) : ℚ))
    (y0 := (M : ℚ) - 2) hy0 (fun i _ => by
      have hnat : 2 ^ i * (M - 2) ≤ 2 ^ i * M - 2 := by
        have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
        have hmul : 2 ^ i * (M - 2) + 2 ^ i * 2 = 2 ^ i * M := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 2 ≤ M)]
        omega
      have hq : ((2 ^ i * (M - 2) : ℕ) : ℚ) ≤ ((2 ^ i * M - 2 : ℕ) : ℚ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_sub (by omega : 2 ≤ M), Nat.cast_ofNat] at hq
      exact hq)
  refine hres.trans_eq ?_
  ring

private lemma prod_pow_div_sub_le (B : ℚ) (c : ℚ) (N : ℕ) (hc : 0 < c) (hB : 2 * c < B)
    (hstep : 2 ≤ B) :
    ∏ i ∈ Finset.range N, (B ^ (i + 1)) / (B ^ (i + 1) - c) ≤ B / (B - 2 * c) := by
  have hcongr : ∏ i ∈ Finset.range N, (B ^ (i + 1)) / (B ^ (i + 1) - c) =
      ∏ i ∈ Finset.range N, ((B ^ (i + 1) / c - 2) + 2) / ((B ^ (i + 1) / c - 2) + 1) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hc0 : c ≠ 0 := hc.ne'
    have hBi : c < B ^ (i + 1) := by
      calc c < 2 * c := by linarith
        _ < B := hB
        _ = B ^ 1 := (pow_one B).symm
        _ ≤ B ^ (i + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have h1 : B ^ (i + 1) - c ≠ 0 := by linarith
    have h2 : B ^ (i + 1) / c - 2 + 1 ≠ 0 := by
      have : 1 < B ^ (i + 1) / c := (one_lt_div hc).mpr hBi
      linarith
    rw [div_eq_div_iff h1 h2]
    have hmul : (B ^ (i + 1) / c - 2 + 1) * c = B ^ (i + 1) - c := by
      rw [add_mul, sub_mul, div_mul_cancel₀ _ hc0]; ring
    have hmul2 : (B ^ (i + 1) / c - 2 + 2) * c = B ^ (i + 1) := by
      rw [add_mul, sub_mul, div_mul_cancel₀ _ hc0]; ring
    apply mul_right_cancel₀ hc0
    calc B ^ (i + 1) * (B ^ (i + 1) / c - 2 + 1) * c
        = B ^ (i + 1) * ((B ^ (i + 1) / c - 2 + 1) * c) := by ring
      _ = B ^ (i + 1) * (B ^ (i + 1) - c) := by rw [hmul]
      _ = (B ^ (i + 1) / c - 2 + 2) * c * (B ^ (i + 1) - c) := by rw [hmul2]
      _ = (B ^ (i + 1) / c - 2 + 2) * (B ^ (i + 1) - c) * c := by ring
  rw [hcongr]
  have hy0 : 0 < B / c - 2 := by
    have : 2 < B / c := (lt_div_iff₀ hc).mpr (by linarith)
    linarith
  have hres := prod_ratio_le_of_doubling (n := N)
    (f := fun i => B ^ (i + 1) / c - 2) (y0 := B / c - 2) hy0 (fun i _ => by
      have hpow : (2 : ℚ) ^ i ≤ B ^ i := pow_le_pow_left₀ (by norm_num) hstep i
      have hBpos : 0 < B := by linarith
      have hmul : (2 : ℚ) ^ i * (B / c) ≤ B ^ (i + 1) / c := by
        rw [← mul_div_assoc, pow_succ]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hBpos.le) hc.le
      have h2ge1 : (1 : ℚ) ≤ (2 : ℚ) ^ i := one_le_pow₀ (by norm_num)
      nlinarith)
  refine hres.trans_eq ?_
  have hc0 : c ≠ 0 := hc.ne'
  have hne1 : B / c - 2 ≠ 0 := hy0.ne'
  have hne2 : B - 2 * c ≠ 0 := by linarith
  rw [div_eq_div_iff hne1 hne2]
  apply mul_right_cancel₀ hc0
  have h1 : (B / c - 2 + 2) * c = B := by rw [sub_add_cancel, div_mul_cancel₀ _ hc0]
  have h2 : (B / c - 2) * c = B - 2 * c := by rw [sub_mul, div_mul_cancel₀ _ hc0]
  calc (B / c - 2 + 2) * (B - 2 * c) * c
      = ((B / c - 2 + 2) * c) * (B - 2 * c) := by ring
    _ = B * ((B / c - 2) * c) := by rw [h1, h2]
    _ = B * (B / c - 2) * c := by ring

private lemma prod_pow_mul_div_sub_le (B M : ℚ) (N : ℕ) (hM : 4 < M) (hB : 2 ≤ B) :
    ∏ i ∈ Finset.range N, (B ^ i * M) / (B ^ i * M - 2) ≤ M / (M - 4) := by
  have hcongr : ∏ i ∈ Finset.range N, (B ^ i * M) / (B ^ i * M - 2) =
      ∏ i ∈ Finset.range N, ((B ^ i * M / 2 - 2) + 2) / ((B ^ i * M / 2 - 2) + 1) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hBi : (1 : ℚ) ≤ B ^ i := one_le_pow₀ (by linarith)
    have h1 : B ^ i * M - 2 ≠ 0 := by nlinarith
    have h2 : B ^ i * M / 2 - 2 + 1 ≠ 0 := by nlinarith
    rw [div_eq_div_iff h1 h2]
    ring
  rw [hcongr]
  have hy0 : 0 < M / 2 - 2 := by linarith
  have hres := prod_ratio_le_of_doubling (n := N)
    (f := fun i => B ^ i * M / 2 - 2) (y0 := M / 2 - 2) hy0 (fun i _ => by
      have hpow : (2 : ℚ) ^ i ≤ B ^ i := pow_le_pow_left₀ (by norm_num) hB i
      have h2ge1 : (1 : ℚ) ≤ (2 : ℚ) ^ i := one_le_pow₀ (by norm_num)
      nlinarith)
  refine hres.trans_eq ?_
  have hne1 : M / 2 - 2 ≠ 0 := hy0.ne'
  have hne2 : M - 4 ≠ 0 := by linarith
  rw [div_eq_div_iff hne1 hne2]
  ring

private lemma qr_sinks_tail_bound {R : ℕ} {S : Finset ℕ}
    (hR : R = 5704689200685129054721 ∨ R = 407477800048937789623)
    (hS : ∀ s ∈ S, s + 1 = 2 ^ ((s + 1).factorization 2) *
        Qval ^ ((s + 1).factorization Qval) * R ^ ((s + 1).factorization R) ∧
        1 ≤ (s + 1).factorization 2 ∧
        1 ≤ (s + 1).factorization Qval + (s + 1).factorization R) :
    ∏ s ∈ S, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤
      ((10 ^ 15 + 1 : ℕ) : ℚ) / ((10 ^ 15 : ℕ) : ℚ) := by
  classical
  have hQltR : Qval < R := Q_le_R hR
  have hQbig : 100 ≤ Qval := by norm_num [Qval]
  have hRbig : 100 ≤ R := by omega
  let key : ℕ → ℕ × ℕ := fun s => ((s + 1).factorization Qval, (s + 1).factorization R)
  let K : Finset (ℕ × ℕ) := S.image key
  have hfib : ∏ s ∈ S, ((s : ℚ) + 1) / ((s : ℚ) - 1) =
      ∏ ab ∈ K, ∏ s ∈ S.filter (fun s => key s = ab), ((s : ℚ) + 1) / ((s : ℚ) - 1) :=
    (Finset.prod_fiberwise_of_maps_to (fun s hs => Finset.mem_image_of_mem key hs) _).symm
  rw [hfib]
  have hMge : ∀ ab ∈ K, 8 ≤ Qval ^ ab.1 * R ^ ab.2 := by
    intro ab hab
    rcases Finset.mem_image.mp hab with ⟨s, hs, rfl⟩
    have hsum := (hS s hs).2.2
    rcases Nat.eq_zero_or_pos ((s + 1).factorization Qval) with hq0 | hqpos
    · have hrpos : 1 ≤ (s + 1).factorization R := by omega
      have h1 : 8 ≤ R ^ (s + 1).factorization R :=
        le_trans (by omega) (Nat.le_self_pow (by omega) R)
      have h2 : 1 ≤ Qval ^ (s + 1).factorization Qval := Nat.one_le_pow _ _ (by omega)
      exact le_trans (by omega : 8 ≤ 1 * 8) (Nat.mul_le_mul h2 h1)
    · have h1 : 8 ≤ Qval ^ (s + 1).factorization Qval :=
        le_trans (by omega) (Nat.le_self_pow (by omega) Qval)
      have h2 : 1 ≤ R ^ (s + 1).factorization R := Nat.one_le_pow _ _ (by omega)
      exact le_trans (by omega : 8 ≤ 8 * 1) (Nat.mul_le_mul h1 h2)
  have hstep1 : ∏ ab ∈ K, ∏ s ∈ S.filter (fun s => key s = ab), ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤
      ∏ ab ∈ K, ((Qval ^ ab.1 * R ^ ab.2 : ℕ) : ℚ) / (((Qval ^ ab.1 * R ^ ab.2 : ℕ) : ℚ) - 2) := by
    refine Finset.prod_le_prod (fun ab _ => Finset.prod_nonneg (fun s hs => ?_)) (fun ab hab => ?_)
    · have hsS := (Finset.mem_filter.mp hs).1
      have h8 := hMge (key s) (Finset.mem_image_of_mem key hsS)
      obtain ⟨hpow, he1, _⟩ := hS s hsS
      have h2p : 1 ≤ 2 ^ (s + 1).factorization 2 := Nat.one_le_two_pow
      have h8s : 8 ≤ s + 1 := by
        rw [hpow, mul_assoc]
        exact le_trans (by omega : 8 ≤ 1 * 8) (Nat.mul_le_mul h2p h8)
      have hs7 : (7 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (show 7 ≤ s by omega)
      have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
      positivity
    · refine qr_fiber_bound (hMge ab hab) (fun s hs => ?_)
      have ⟨hsS, hks⟩ := Finset.mem_filter.mp hs
      obtain ⟨hpow, he1, _⟩ := hS s hsS
      rcases ab with ⟨a, b⟩
      simp only [key, Prod.mk.injEq] at hks
      obtain ⟨h1, h2⟩ := hks
      refine ⟨?_, he1⟩
      dsimp only
      rw [← h1, ← h2, ← mul_assoc]
      exact hpow
  refine hstep1.trans ?_
  let N := K.sup (fun ab => max ab.1 ab.2) + 1
  let K0 := (Finset.range N).image (fun i => (i + 1, 0))
  let K1 := (Finset.range N ×ˢ Finset.range N).image (fun ij => (ij.1, ij.2 + 1))
  have hKsub : K ⊆ K0 ∪ K1 := by
    intro ab hab
    have hsup : max ab.1 ab.2 < N :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun x : ℕ × ℕ => max x.1 x.2) hab)
    have hsum : 1 ≤ ab.1 + ab.2 := by
      rcases Finset.mem_image.mp hab with ⟨s, hs, rfl⟩
      exact (hS s hs).2.2
    rcases Nat.eq_zero_or_pos ab.2 with hb0 | hbpos
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ab.1 - 1, ?_, ?_⟩)
      · exact Finset.mem_range.mpr (by omega)
      · ext <;> dsimp <;> omega
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(ab.1, ab.2 - 1), ?_, ?_⟩)
      · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      · ext <;> dsimp <;> omega
  have hdisj : Disjoint K0 K1 := by
    rw [Finset.disjoint_left]
    intro ab h0 h1
    rcases Finset.mem_image.mp h0 with ⟨i, _, hi⟩
    rcases Finset.mem_image.mp h1 with ⟨⟨a, b⟩, _, hj⟩
    have : (0 : ℕ) = b + 1 := by
      have := congrArg Prod.snd (hi.trans hj.symm)
      simp at this
    omega
  have hterm_ge1 : ∀ ab ∈ K0 ∪ K1,
      (1 : ℚ) ≤ ((Qval ^ ab.1 * R ^ ab.2 : ℕ) : ℚ) / (((Qval ^ ab.1 * R ^ ab.2 : ℕ) : ℚ) - 2) := by
    intro ab hab
    have h8 : 8 ≤ Qval ^ ab.1 * R ^ ab.2 := by
      rcases Finset.mem_union.mp hab with h0 | h1
      · rcases Finset.mem_image.mp h0 with ⟨i, _, rfl⟩
        have : 8 ≤ Qval ^ (i + 1) := le_trans (by omega) (Nat.le_self_pow (by omega) Qval)
        simp only [pow_zero, mul_one]; exact this
      · rcases Finset.mem_image.mp h1 with ⟨⟨a, b⟩, _, rfl⟩
        have h1' : 8 ≤ R ^ (b + 1) := le_trans (by omega) (Nat.le_self_pow (by omega) R)
        have h2' : 1 ≤ Qval ^ a := Nat.one_le_pow _ _ (by omega)
        exact le_trans (by omega : 8 ≤ 1 * 8) (Nat.mul_le_mul h2' h1')
    have h8q : (8 : ℚ) ≤ ((Qval ^ ab.1 * R ^ ab.2 : ℕ) : ℚ) := by exact_mod_cast h8
    rw [one_le_div (by linarith)]
    linarith
  have hsub_le := prod_le_prod_of_subset_ge_one hKsub hterm_ge1
  rw [Finset.prod_union hdisj] at hsub_le
  refine hsub_le.trans ?_
  have hK0_le : ∏ ab ∈ K0, ((Qval ^ ab.1 * R ^ ab.2 : ℕ) : ℚ) / (((Qval ^ ab.1 * R ^ ab.2 : ℕ) : ℚ) - 2) ≤
      (Qval : ℚ) / ((Qval : ℚ) - 4) := by
    rw [Finset.prod_image (fun i _ j _ hij => by
      have := congrArg Prod.fst hij; dsimp at this; omega)]
    have hcongr : ∏ i ∈ Finset.range N,
        ((Qval ^ (i + 1) * R ^ 0 : ℕ) : ℚ) / (((Qval ^ (i + 1) * R ^ 0 : ℕ) : ℚ) - 2) =
        ∏ i ∈ Finset.range N, ((Qval : ℚ) ^ (i + 1)) / ((Qval : ℚ) ^ (i + 1) - 2) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Nat.cast_pow]
    rw [hcongr]
    have hQq : (100 : ℚ) ≤ (Qval : ℚ) := by exact_mod_cast hQbig
    have h := prod_pow_div_sub_le (Qval : ℚ) 2 N (by norm_num) (by linarith) (by linarith)
    refine h.trans_eq ?_
    ring
  have hK1_le : ∏ ab ∈ K1, ((Qval ^ ab.1 * R ^ ab.2 : ℕ) : ℚ) / (((Qval ^ ab.1 * R ^ ab.2 : ℕ) : ℚ) - 2) ≤
      (R : ℚ) / ((R : ℚ) - 8) := by
    rw [Finset.prod_image (fun p₁ _ p₂ _ hij => by
      have h1 := congrArg Prod.fst hij
      have h2 := congrArg Prod.snd hij
      dsimp at h1 h2; ext <;> omega)]
    rw [Finset.prod_product_right]
    have hinner : ∀ b ∈ Finset.range N,
        ∏ a ∈ Finset.range N,
          ((Qval ^ a * R ^ (b + 1) : ℕ) : ℚ) / (((Qval ^ a * R ^ (b + 1) : ℕ) : ℚ) - 2) ≤
          ((R : ℚ) ^ (b + 1)) / ((R : ℚ) ^ (b + 1) - 4) := by
      intro b _
      have hcongr : ∏ a ∈ Finset.range N,
          ((Qval ^ a * R ^ (b + 1) : ℕ) : ℚ) / (((Qval ^ a * R ^ (b + 1) : ℕ) : ℚ) - 2) =
          ∏ a ∈ Finset.range N, ((Qval : ℚ) ^ a * (R : ℚ) ^ (b + 1)) /
            ((Qval : ℚ) ^ a * (R : ℚ) ^ (b + 1) - 2) := by
        refine Finset.prod_congr rfl fun a _ => ?_
        simp [Nat.cast_mul, Nat.cast_pow]
      rw [hcongr]
      have hQq : (100 : ℚ) ≤ (Qval : ℚ) := by exact_mod_cast hQbig
      have hRq : (100 : ℚ) ≤ (R : ℚ) := by exact_mod_cast hRbig
      have hRpow : (100 : ℚ) ≤ (R : ℚ) ^ (b + 1) := by
        calc (100 : ℚ) ≤ (R : ℚ) := hRq
          _ = (R : ℚ) ^ 1 := (pow_one _).symm
          _ ≤ (R : ℚ) ^ (b + 1) := pow_le_pow_right₀ (by linarith) (by omega)
      exact prod_pow_mul_div_sub_le (Qval : ℚ) ((R : ℚ) ^ (b + 1)) N (by linarith) (by linarith)
    have hnn_in : ∀ b ∈ Finset.range N,
        (0 : ℚ) ≤ ∏ a ∈ Finset.range N,
          ((Qval ^ a * R ^ (b + 1) : ℕ) : ℚ) / (((Qval ^ a * R ^ (b + 1) : ℕ) : ℚ) - 2) := by
      intro b _
      refine Finset.prod_nonneg fun a _ => ?_
      have h1' : 8 ≤ R ^ (b + 1) := le_trans (by omega) (Nat.le_self_pow (by omega) R)
      have h2' : 1 ≤ Qval ^ a := Nat.one_le_pow _ _ (by omega)
      have h8 : 8 ≤ Qval ^ a * R ^ (b + 1) :=
        le_trans (by omega : 8 ≤ 1 * 8) (Nat.mul_le_mul h2' h1')
      have : (8 : ℚ) ≤ ((Qval ^ a * R ^ (b + 1) : ℕ) : ℚ) := by exact_mod_cast h8
      have : (0 : ℚ) < ((Qval ^ a * R ^ (b + 1) : ℕ) : ℚ) - 2 := by linarith
      positivity
    refine (Finset.prod_le_prod hnn_in hinner).trans ?_
    have hRq : (100 : ℚ) ≤ (R : ℚ) := by exact_mod_cast hRbig
    have h := prod_pow_div_sub_le (R : ℚ) 4 N (by norm_num) (by linarith) (by linarith)
    refine h.trans_eq ?_
    ring
  have hnnK1 : (0 : ℚ) ≤ ∏ ab ∈ K1,
      ((Qval ^ ab.1 * R ^ ab.2 : ℕ) : ℚ) / (((Qval ^ ab.1 * R ^ ab.2 : ℕ) : ℚ) - 2) := by
    refine Finset.prod_nonneg fun ab hab => ?_
    linarith [hterm_ge1 ab (Finset.mem_union_right _ hab)]
  have hnnQ : (0 : ℚ) ≤ (Qval : ℚ) / ((Qval : ℚ) - 4) := by
    have : (100 : ℚ) ≤ (Qval : ℚ) := by exact_mod_cast hQbig
    have : (0 : ℚ) < (Qval : ℚ) - 4 := by linarith
    positivity
  exact (mul_le_mul hK0_le hK1_le hnnK1 hnnQ).trans (qr_tail_num_bound hR)

/- ### 4. Computable certificate checker and soundness -/

private inductive WTree
  | leaf
  | node (k v : ℕ) (l r : WTree)

private def WTree.find : WTree → ℕ → ℕ
  | .leaf, _ => 0
  | .node k v l r, x =>
    if x == k then v else if x < k then l.find x else r.find x

private def isComp (wt : WTree) (n : ℕ) : Bool :=
  let d := wt.find n
  decide (1 < d) && decide (d < n) && (n % d == 0)

private lemma not_prime_of_isComp {wt : WTree} {n : ℕ} (h : isComp wt n = true) : ¬ n.Prime := by
  simp only [isComp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, hmod⟩ := h
  have hdvd : wt.find n ∣ n := Nat.dvd_of_mod_eq_zero hmod
  exact Nat.not_prime_of_dvd_of_lt hdvd h1 h2

private def checkOddPows (wt : WTree) (m lo hi : ℕ) : ℕ → ℕ → Bool
  | 0, pow2 => decide (hi + 1 ≤ pow2 * m)
  | k + 1, pow2 =>
    if hi + 1 ≤ pow2 * m then true
    else
      let n := pow2 * m - 1
      (if decide (lo < n) && decide (5057 ≤ n) then isComp wt n else true) &&
      checkOddPows wt m lo hi k (4 * pow2)

private lemma checkOddPows_sound {wt : WTree} {m lo hi : ℕ} :
    ∀ k pow2, checkOddPows wt m lo hi k pow2 = true →
      ∀ t : ℕ, lo < 4 ^ t * pow2 * m - 1 → 5057 ≤ 4 ^ t * pow2 * m - 1 →
        4 ^ t * pow2 * m - 1 < hi → ¬ (4 ^ t * pow2 * m - 1).Prime := by
  intro k
  induction k with
  | zero =>
    intro pow2 hchk t _ _ hlt
    simp only [checkOddPows, decide_eq_true_eq] at hchk
    have h1 : 1 ≤ 4 ^ t := Nat.one_le_pow _ _ (by norm_num)
    have hmul : pow2 * m ≤ 4 ^ t * pow2 * m := by
      calc pow2 * m = 1 * (pow2 * m) := (one_mul _).symm
        _ ≤ 4 ^ t * (pow2 * m) := Nat.mul_le_mul_right _ h1
        _ = 4 ^ t * pow2 * m := by ring
    omega
  | succ k ih =>
    intro pow2 hchk t hlo h5057 hlt
    by_cases hge : hi + 1 ≤ pow2 * m
    · have h1 : 1 ≤ 4 ^ t := Nat.one_le_pow _ _ (by norm_num)
      have hmul : pow2 * m ≤ 4 ^ t * pow2 * m := by
        calc pow2 * m = 1 * (pow2 * m) := (one_mul _).symm
          _ ≤ 4 ^ t * (pow2 * m) := Nat.mul_le_mul_right _ h1
          _ = 4 ^ t * pow2 * m := by ring
      omega
    · simp only [checkOddPows, hge, ite_false, Bool.and_eq_true] at hchk
      cases t with
      | zero =>
        simp only [pow_zero, one_mul] at hlo h5057 ⊢
        have hc : isComp wt (pow2 * m - 1) = true := by
          simpa [hlo, h5057] using hchk.1
        exact not_prime_of_isComp hc
      | succ t' =>
        have hrew : 4 ^ (t' + 1) * pow2 * m = 4 ^ t' * (4 * pow2) * m := by
          rw [pow_succ]; ring
        rw [hrew] at hlo h5057 hlt ⊢
        exact ih (4 * pow2) hchk.2 t' hlo h5057 hlt

private lemma checkOddPows_odd_sound {wt : WTree} {m lo hi : ℕ}
    (hchk : checkOddPows wt m lo hi 60 2 = true) {e : ℕ} (he : Odd e)
    (hlo : lo < 2 ^ e * m - 1) (h5057 : 5057 ≤ 2 ^ e * m - 1) (hlt : 2 ^ e * m - 1 < hi) :
    ¬ (2 ^ e * m - 1).Prime := by
  obtain ⟨t, rfl⟩ := he
  have hpow : 2 ^ (2 * t + 1) = 4 ^ t * 2 := by
    rw [pow_succ, pow_mul]; norm_num
  rw [hpow] at hlo h5057 hlt ⊢
  exact checkOddPows_sound 60 2 hchk t hlo h5057 hlt

private def checkSubsets (wt : WTree) (lo hi : ℕ) : List ℕ → ℕ → Bool
  | [], acc => checkOddPows wt acc lo hi 60 2
  | q :: rest, acc =>
    checkSubsets wt lo hi rest acc &&
    (if hi + 1 ≤ 2 * (acc * q) then true
     else checkSubsets wt lo hi rest (acc * q))

private lemma checkSubsets_sound {wt : WTree} {lo hi : ℕ} :
    ∀ l : List ℕ, ∀ acc : ℕ, checkSubsets wt lo hi l acc = true →
      ∀ F : Finset ℕ, (∀ q ∈ F, q ∈ l ∧ 1 ≤ q) →
        ∀ e : ℕ, Odd e →
          lo < 2 ^ e * (acc * ∏ q ∈ F, q) - 1 →
          5057 ≤ 2 ^ e * (acc * ∏ q ∈ F, q) - 1 →
          2 ^ e * (acc * ∏ q ∈ F, q) - 1 < hi →
          ¬ (2 ^ e * (acc * ∏ q ∈ F, q) - 1).Prime := by
  intro l
  induction l with
  | nil =>
    intro acc hchk F hF e he hlo h5057 hlt
    have hFemp : F = ∅ := by
      ext q
      simp only [Finset.notMem_empty, iff_false]
      intro hq
      exact List.not_mem_nil (hF q hq).1
    subst hFemp
    simp only [Finset.prod_empty, mul_one] at hlo h5057 hlt ⊢
    exact checkOddPows_odd_sound hchk he hlo h5057 hlt
  | cons q rest ih =>
    intro acc hchk F hF e he hlo h5057 hlt
    simp only [checkSubsets, Bool.and_eq_true] at hchk
    by_cases hqF : q ∈ F
    · set F' := F.erase q
      have hprod : ∏ x ∈ F, x = q * ∏ x ∈ F', x := (Finset.mul_prod_erase F id hqF).symm
      have hF'mem : ∀ x ∈ F', x ∈ rest ∧ 1 ≤ x := by
        intro x hx
        have ⟨hne, hxF⟩ := Finset.mem_erase.mp hx
        have ⟨hmem, h1⟩ := hF x hxF
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact (hne rfl).elim
        · exact ⟨hrest, h1⟩
      have hprod1 : 1 ≤ ∏ x ∈ F', x :=
        Finset.one_le_prod' (fun x hx => (hF'mem x hx).2)
      have h2e : 2 ≤ 2 ^ e := by
        obtain ⟨t, rfl⟩ := he
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hrew : 2 ^ e * (acc * ∏ x ∈ F, x) = 2 ^ e * ((acc * q) * ∏ x ∈ F', x) := by
        rw [hprod]; ring
      rw [hrew] at hlo h5057 hlt ⊢
      have hr := hchk.2
      by_cases hge : hi + 1 ≤ 2 * (acc * q)
      · have hbig : hi + 1 ≤ 2 ^ e * ((acc * q) * ∏ x ∈ F', x) := by
          calc hi + 1 ≤ 2 * (acc * q) := hge
            _ ≤ 2 ^ e * (acc * q) := Nat.mul_le_mul_right _ h2e
            _ = 2 ^ e * ((acc * q) * 1) := by ring
            _ ≤ 2 ^ e * ((acc * q) * ∏ x ∈ F', x) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hprod1)
        omega
      · simp only [hge, ite_false] at hr
        exact ih (acc * q) hr F' hF'mem e he hlo h5057 hlt
    · have hFrest : ∀ x ∈ F, x ∈ rest ∧ 1 ≤ x := by
        intro x hx
        have ⟨hmem, h1⟩ := hF x hx
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact (hqF hx).elim
        · exact ⟨hrest, h1⟩
      exact ih acc hchk.1 F hFrest e he hlo h5057 hlt

private def checkLbs (wt : WTree) (B : ℕ) (allUnused : List ℕ) :
    List ℕ → List ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | [], [], tn, td => some (tn, td)
  | q :: qs, lb :: lbs, tn, td =>
    if !(decide (B < lb) && decide (3 ≤ lb)) then none
    else
      let ok :=
        if B + 1 < lb then
          decide (lb + 1 ≤ 2 * q * Qval) &&
          allUnused.all (fun r => (r == q) || decide (lb + 1 ≤ 2 * q * r)) &&
          checkOddPows wt q B lb 60 2
        else true
      if ok then checkLbs wt B allUnused qs lbs (tn * (lb + 1)) (td * (lb - 1))
      else none
  | _, _, _, _ => none

private inductive Cert
  | hi
  | lo (mk : ℕ) (lbs : List ℕ)
  | br (p : ℕ) (l r : Cert)

private def checkCert (wt : WTree) : Cert → ℕ → List ℕ → ℕ → ℕ → Bool
  | .hi, _, _, num, den => decide (num * Uden > den * Unum)
  | .lo mk lbs, B, unused, num, den =>
    decide (13 ≤ mk) && (mk % 2 == 1) &&
    checkOddPows wt 1 B (2 ^ mk - 1) 60 2 &&
    match checkLbs wt B unused unused lbs
            ((10 ^ 15 + 1) * 2 ^ (mk - 1)) (10 ^ 15 * (2 ^ (mk - 1) - 2)) with
    | none => false
    | some (tn, td) => decide (num * tn * Lden < den * td * Lnum)
  | .br p l r, B, unused, num, den =>
    decide (B < p) && decide (5057 ≤ p) && decide (p < Qval) &&
    checkSubsets wt B p unused 1 &&
    checkCert wt l p (p :: unused.filter (fun q => (p + 1) % q != 0))
      (num * (p + 1)) (den * p) &&
    checkCert wt r p unused num den

/- ### 5. Soundness of `checkLbs` and `checkCert` -/

private structure ValidP (R : ℕ) (P : Finset ℕ) : Prop where
  hR : R = 5704689200685129054721 ∨ R = 407477800048937789623
  hmem : ∀ p ∈ P, p.Prime ∧ 5057 ≤ p ∧ p % 3 = 1 ∧ p ≠ Qval ∧ p ≠ R
  hfac : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 →
    q ∈ P ∨ q = 223 ∨ q = 3967 ∨ q = 607 ∨ q = Qval ∨ q = R
  huniq : ∀ q : ℕ, (q ∈ P ∨ q = 223 ∨ q = 3967 ∨ q = 607) →
    ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂
  hsqf : ∀ q : ℕ, (q ∈ P ∨ q = 223 ∨ q = 3967 ∨ q = 607) →
    ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1
  hlo : (Lnum : ℚ) / (Lden : ℚ) ≤ ∏ p ∈ P, ((p : ℚ) + 1) / p
  hhi : ∏ p ∈ P, ((p : ℚ) + 1) / p ≤ (Unum : ℚ) / (Uden : ℚ)

private structure StateInv (P : Finset ℕ) (B : ℕ) (unused : List ℕ) (num den : ℕ) : Prop where
  hB : 5056 ≤ B
  hden : 0 < den
  hprod : ∏ p ∈ P.filter (· ≤ B), ((p : ℚ) + 1) / p = (num : ℚ) / den
  hsub : ∀ q ∈ unused, (q ∈ P.filter (· ≤ B) ∨ q = 223 ∨ q = 607 ∨ q = 3967) ∧
                       q.Prime ∧ 3 ≤ q ∧ q % 3 = 1 ∧ q ≤ B
  hnodup : unused.Nodup
  hcov : ∀ q, (q ∈ P.filter (· ≤ B) ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
              (∀ p ∈ P.filter (· ≤ B), ¬ q ∣ p + 1) → q ∈ unused

private lemma prod_mod_three_eq_one {F : Finset ℕ} (hF : ∀ q ∈ F, q % 3 = 1) :
    (∏ q ∈ F, q) % 3 = 1 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.mul_mod, hF a (Finset.mem_insert_self a s),
      ih (fun q hq => hF q (Finset.mem_insert_of_mem hq))]

private lemma odd_exp_of_mod_three {e m x : ℕ} (hx : x % 3 = 1) (hm : m % 3 = 1)
    (heq : x + 1 = 2 ^ e * m) : Odd e := by
  by_contra hnot
  rw [Nat.not_odd_iff_even] at hnot
  obtain ⟨t, rfl⟩ := hnot
  have h2t : 2 ^ (t + t) % 3 = 1 := by
    have : 2 ^ (t + t) = 4 ^ t := by rw [← two_mul, pow_mul]; norm_num
    rw [this, Nat.pow_mod]; simp
  have hl : (x + 1) % 3 = 2 := by omega
  have hr : (2 ^ (t + t) * m) % 3 = 1 := by rw [Nat.mul_mod, h2t, hm]
  omega

private lemma checkLbs_spec {wt : WTree} {B : ℕ} {allUnused : List ℕ} :
    ∀ qs lbs tn td tn' td',
      0 < td →
      checkLbs wt B allUnused qs lbs tn td = some (tn', td') →
      0 < td' ∧
      ∃ f : ℕ → ℕ,
        (∀ q ∈ qs, B < f q ∧ 3 ≤ f q ∧
          (B + 1 < f q →
            f q + 1 ≤ 2 * q * Qval ∧
            (∀ r ∈ allUnused, r ≠ q → f q + 1 ≤ 2 * q * r) ∧
            checkOddPows wt q B (f q) 60 2 = true)) ∧
        (qs.Nodup →
          ((tn' : ℚ) / (td' : ℚ)) =
            ((tn : ℚ) / (td : ℚ)) *
              ∏ q ∈ qs.toFinset, (((f q : ℚ) + 1) / ((f q : ℚ) - 1))) := by
  intro qs
  induction qs with
  | nil =>
    intro lbs tn td tn' td' htd hchk
    cases lbs with
    | nil =>
      simp only [checkLbs, Option.some.injEq, Prod.mk.injEq] at hchk
      obtain ⟨rfl, rfl⟩ := hchk
      exact ⟨htd, fun _ => 0, by simp, fun _ => by simp⟩
    | cons _ _ =>
      simp [checkLbs] at hchk
  | cons q rest ih =>
    intro lbs tn td tn' td' htd hchk
    cases lbs with
    | nil =>
      simp [checkLbs] at hchk
    | cons lb lbs' =>
      by_cases hblb : B < lb ∧ 3 ≤ lb
      · have hcond : (!(decide (B < lb) && decide (3 ≤ lb))) = false := by simp [hblb.1, hblb.2]
        simp only [checkLbs, hcond, Bool.false_eq_true, ite_false] at hchk
        set ok : Bool :=
          if B + 1 < lb then
            decide (lb + 1 ≤ 2 * q * Qval) &&
            allUnused.all (fun r => (r == q) || decide (lb + 1 ≤ 2 * q * r)) &&
            checkOddPows wt q B lb 60 2
          else true
        have hok : ok = true := by
          by_contra hokf
          have hfalse : ok = false := by cases h : ok <;> simp_all
          simp [hfalse] at hchk
        simp only [hok, ite_true] at hchk
        have htd1 : 0 < td * (lb - 1) := Nat.mul_pos htd (by omega)
        obtain ⟨htd', f', hf', hprod'⟩ := ih lbs' (tn * (lb + 1)) (td * (lb - 1)) tn' td' htd1 hchk
        have hq_prop : B < lb ∧ 3 ≤ lb ∧
            (B + 1 < lb →
              lb + 1 ≤ 2 * q * Qval ∧
              (∀ r ∈ allUnused, r ≠ q → lb + 1 ≤ 2 * q * r) ∧
              checkOddPows wt q B lb 60 2 = true) := by
          refine ⟨hblb.1, hblb.2, fun hgt => ?_⟩
          have hok' : (decide (lb + 1 ≤ 2 * q * Qval) &&
              allUnused.all (fun r => (r == q) || decide (lb + 1 ≤ 2 * q * r)) &&
              checkOddPows wt q B lb 60 2) = true := by
            simpa [ok, hgt] using hok
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
            beq_iff_eq] at hok'
          refine ⟨hok'.1.1, fun r hr hne => ?_, hok'.2⟩
          rcases hok'.1.2 r hr with heq | hle
          · exact (hne heq).elim
          · exact hle
        refine ⟨htd', fun x => if x = q then lb else f' x, ?_, ?_⟩
        · intro x hx
          by_cases hxq : x = q
          · subst hxq
            simpa using hq_prop
          · simp only [hxq, ite_false]
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact (hxq rfl).elim
            · exact hf' x hx'
        · intro hnd
          obtain ⟨hqn, hnd'⟩ := List.nodup_cons.mp hnd
          rw [hprod' hnd']
          have hto : (q :: rest).toFinset = insert q rest.toFinset := by simp
          rw [hto, Finset.prod_insert (by simpa [List.mem_toFinset] using hqn)]
          simp only [ite_true]
          have hcongr : ∏ x ∈ rest.toFinset,
              (((if x = q then lb else f' x : ℕ) : ℚ) + 1) /
                (((if x = q then lb else f' x : ℕ) : ℚ) - 1) =
              ∏ x ∈ rest.toFinset, ((f' x : ℚ) + 1) / ((f' x : ℚ) - 1) := by
            refine Finset.prod_congr rfl fun x hx => ?_
            have hne : x ≠ q := fun h => hqn (h ▸ List.mem_toFinset.mp hx)
            simp [hne]
          rw [hcongr]
          have hcast : ((tn * (lb + 1) : ℕ) : ℚ) / ((td * (lb - 1) : ℕ) : ℚ) =
              ((tn : ℚ) / (td : ℚ)) * (((lb : ℚ) + 1) / ((lb : ℚ) - 1)) := by
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ lb),
              Nat.cast_one, mul_div_mul_comm]
          rw [hcast]
          ring
      · have hcond : (!(decide (B < lb) && decide (3 ≤ lb))) = true := by
          simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
          tauto
        simp [checkLbs, hcond] at hchk

private lemma leaf_low_contradiction {wt : WTree} {R : ℕ} {P : Finset ℕ} {B : ℕ}
    {unused : List ℕ} {num den mk : ℕ} {lbs : List ℕ}
    (hV : ValidP R P) (hInv : StateInv P B unused num den)
    (hmk13 : 13 ≤ mk) (_hmkodd : mk % 2 = 1)
    (hmers : checkOddPows wt 1 B (2 ^ mk - 1) 60 2 = true)
    {tn td : ℕ}
    (hlbs : checkLbs wt B unused unused lbs
      ((10 ^ 15 + 1) * 2 ^ (mk - 1)) (10 ^ 15 * (2 ^ (mk - 1) - 2)) = some (tn, td))
    (hineq : num * tn * Lden < den * td * Lnum) : False := by
  classical
  have h2mk : 4 ≤ 2 ^ (mk - 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (mk - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have htd0 : 0 < 10 ^ 15 * (2 ^ (mk - 1) - 2) := Nat.mul_pos (by positivity) (by omega)
  obtain ⟨htd, flb, hflb, hflb_prod⟩ := checkLbs_spec unused lbs _ _ tn td htd0 hlbs
  have hflb_eq := hflb_prod hInv.hnodup
  set S := P.filter (· ≤ B)
  set Phi := P.filter (· > B)
  have hPsplit : ∏ p ∈ P, ((p : ℚ) + 1) / p =
      (∏ p ∈ S, ((p : ℚ) + 1) / p) * (∏ p ∈ Phi, ((p : ℚ) + 1) / p) := by
    have hdisj : Disjoint S Phi := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have := (Finset.mem_filter.mp hx1).2
      have := (Finset.mem_filter.mp hx2).2
      omega
    have hunion : S ∪ Phi = P := by
      ext x
      simp only [S, Phi, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases h : x ≤ B
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, by omega⟩
    rw [← hunion, Finset.prod_union hdisj]
  set Starts := Phi.filter (fun s => ∀ r ∈ Phi, ¬ r ∣ s + 1)
  have hPhi_le : ∏ p ∈ Phi, ((p : ℚ) + 1) / p ≤
      ∏ s ∈ Starts, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
    refine forest_prod_le
      (fun p hp => by
        have hpP := (Finset.mem_filter.mp hp).1
        have := hV.hmem p hpP
        exact ⟨this.1, by omega⟩)
      (fun q hq p₁ hp₁ p₂ hp₂ =>
        hV.huniq q (Or.inl (Finset.mem_filter.mp hq).1)
          p₁ (Finset.mem_filter.mp hp₁).1 p₂ (Finset.mem_filter.mp hp₂).1)
  set Sa := Starts.filter (fun s => ∃ q ∈ unused, q ∣ s + 1)
  set Srem := Starts \ Sa
  set Sb := Srem.filter (fun s => ordCompl[2] (s + 1) = 1)
  set Sc := Srem \ Sb
  have hStarts_split : ∏ s ∈ Starts, ((s : ℚ) + 1) / ((s : ℚ) - 1) =
      (∏ s ∈ Sa, ((s : ℚ) + 1) / ((s : ℚ) - 1)) *
      ((∏ s ∈ Sb, ((s : ℚ) + 1) / ((s : ℚ) - 1)) *
       (∏ s ∈ Sc, ((s : ℚ) + 1) / ((s : ℚ) - 1))) := by
    have h1 : Starts = Sa ∪ Srem := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
    have h2 : Srem = Sb ∪ Sc := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
    have hd1 : Disjoint Sa Srem := Finset.disjoint_sdiff
    have hd2 : Disjoint Sb Sc := Finset.disjoint_sdiff
    rw [h1, Finset.prod_union hd1, h2, Finset.prod_union hd2]
  have hStart_div : ∀ s ∈ Starts, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 →
      r ∈ unused ∨ r = Qval ∨ r = R := by
    intro s hs r hrp hr2 hrdvd
    have hsPhi := (Finset.mem_filter.mp hs).1
    have hsNoPhi := (Finset.mem_filter.mp hs).2
    have ⟨hsP, hsgt⟩ := Finset.mem_filter.mp hsPhi
    rcases hV.hfac s hsP r hrp hr2 hrdvd with hrP | hr223 | hr3967 | hr607 | hrQ | hrR
    · have hrle : r ≤ B := by
        by_contra hgt
        exact hsNoPhi r (Finset.mem_filter.mpr ⟨hrP, by omega⟩) hrdvd
      refine Or.inl (hInv.hcov r (Or.inl (Finset.mem_filter.mpr ⟨hrP, hrle⟩)) ?_)
      intro p hp hd
      have ⟨hpP, hple⟩ := Finset.mem_filter.mp hp
      have heq := hV.huniq r (Or.inl hrP) s hsP p hpP hrdvd hd
      omega
    · subst hr223
      refine Or.inl (hInv.hcov 223 (Or.inr (Or.inl rfl)) ?_)
      intro p hp hd
      have ⟨hpP, hple⟩ := Finset.mem_filter.mp hp
      have heq := hV.huniq 223 (Or.inr (Or.inl rfl)) s hsP p hpP hrdvd hd
      omega
    · subst hr3967
      refine Or.inl (hInv.hcov 3967 (Or.inr (Or.inr (Or.inr rfl))) ?_)
      intro p hp hd
      have ⟨hpP, hple⟩ := Finset.mem_filter.mp hp
      have heq := hV.huniq 3967 (Or.inr (Or.inr (Or.inl rfl))) s hsP p hpP hrdvd hd
      omega
    · subst hr607
      refine Or.inl (hInv.hcov 607 (Or.inr (Or.inr (Or.inl rfl))) ?_)
      intro p hp hd
      have ⟨hpP, hple⟩ := Finset.mem_filter.mp hp
      have heq := hV.huniq 607 (Or.inr (Or.inr (Or.inr rfl))) s hsP p hpP hrdvd hd
      omega
    · exact Or.inr (Or.inl hrQ)
    · exact Or.inr (Or.inr hrR)
  have hSa_le : ∏ s ∈ Sa, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤
      ∏ q ∈ unused.toFinset, ((flb q : ℚ) + 1) / ((flb q : ℚ) - 1) := by
    let pick : ℕ → ℕ := fun s =>
      if h : ∃ q ∈ unused, q ∣ s + 1 then Classical.choose h else 0
    have hpick_spec : ∀ s ∈ Sa, pick s ∈ unused ∧ pick s ∣ s + 1 := by
      intro s hs
      have hex : ∃ q ∈ unused, q ∣ s + 1 := (Finset.mem_filter.mp hs).2
      simpa [pick, hex] using Classical.choose_spec hex
    have hpick_inj : Set.InjOn pick Sa := by
      intro s₁ hs₁ s₂ hs₂ heq
      have h1 := hpick_spec s₁ hs₁
      have h2 := hpick_spec s₂ hs₂
      rw [heq] at h1
      have hqsub := (hInv.hsub (pick s₂) h2.1).1
      have hqU : pick s₂ ∈ P ∨ pick s₂ = 223 ∨ pick s₂ = 3967 ∨ pick s₂ = 607 := by
        rcases hqsub with hqS | h223 | h607 | h3967
        · exact Or.inl (Finset.mem_filter.mp hqS).1
        · exact Or.inr (Or.inl h223)
        · exact Or.inr (Or.inr (Or.inr h607))
        · exact Or.inr (Or.inr (Or.inl h3967))
      have hs₁P : s₁ ∈ P := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs₁).1).1).1
      have hs₂P : s₂ ∈ P := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs₂).1).1).1
      exact hV.huniq (pick s₂) hqU s₁ hs₁P s₂ hs₂P h1.2 h2.2
    have hlb_le_s : ∀ s ∈ Sa, flb (pick s) ≤ s := by
      intro s hs
      have hsSt := (Finset.mem_filter.mp hs).1
      have hsPhi := (Finset.mem_filter.mp hsSt).1
      have ⟨hsP, hsgt⟩ := Finset.mem_filter.mp hsPhi
      have hsInfo := hV.hmem s hsP
      set q := pick s
      have ⟨hqU, hqdvd⟩ := hpick_spec s hs
      have hqInfo := hInv.hsub q hqU
      have hflbq := hflb q hqU
      by_cases hgt : B + 1 < flb q
      · obtain ⟨hQle, hall, hoddchk⟩ := hflbq.2.2 hgt
        set e := (s + 1).factorization 2
        set oc := ordCompl[2] (s + 1)
        have hoc_eq : 2 ^ e * oc = s + 1 := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
        have hqoc : q ∣ oc :=
          ((Nat.coprime_primes hqInfo.2.1 Nat.prime_two).mpr (by omega)).pow_right e |>.dvd_of_dvd_mul_left (hoc_eq.symm ▸ hqdvd)
        obtain ⟨m, hm⟩ := hqoc
        by_cases hm1 : m = 1
        · have hs_eq : s + 1 = 2 ^ e * q := by rw [← hoc_eq, hm, hm1, mul_one]
          have heodd : Odd e := odd_exp_of_mod_three hsInfo.2.2.1 hqInfo.2.2.2.1 hs_eq
          by_contra hlt
          push Not at hlt
          have hsub : 2 ^ e * q - 1 = s := by omega
          have hnp := checkOddPows_odd_sound hoddchk heodd (by omega) (by omega) (by omega)
          rw [hsub] at hnp
          exact hnp hsInfo.1
        · obtain ⟨r, hrp, hrm⟩ := Nat.exists_prime_and_dvd hm1
          have hroc : r ∣ oc := hrm.trans (hm ▸ dvd_mul_left m q)
          have hr2 : r ≠ 2 := by
            intro h2
            subst h2
            exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : s + 1 ≠ 0) hroc
          have hrdvd : r ∣ s + 1 := hroc.trans (Nat.ordCompl_dvd (s + 1) 2)
          have hrneq : r ≠ q := by
            intro hrq
            have hq2 : q ^ 2 ∣ oc := by
              rw [hm, pow_two]
              exact mul_dvd_mul_left q (hrq ▸ hrm)
            have hq2s : q ^ 2 ∣ s + 1 := hq2.trans (Nat.ordCompl_dvd (s + 1) 2)
            have hqU' : q ∈ P ∨ q = 223 ∨ q = 3967 ∨ q = 607 := by
              rcases hqInfo.1 with hqS | h223 | h607 | h3967
              · exact Or.inl (Finset.mem_filter.mp hqS).1
              · exact Or.inr (Or.inl h223)
              · exact Or.inr (Or.inr (Or.inr h607))
              · exact Or.inr (Or.inr (Or.inl h3967))
            exact hV.hsqf q hqU' s hsP hq2s
          have h2qr : 2 * q * r ∣ s + 1 := by
            have h2s : 2 ∣ s + 1 := by
              obtain ⟨k, hk⟩ := hsInfo.1.odd_of_ne_two (by omega)
              exact ⟨k + 1, by omega⟩
            have hcop2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hqInfo.2.1).mpr (by omega)
            have hcop2r : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hrp).mpr hr2.symm
            have hcopqr : Nat.Coprime q r := (Nat.coprime_primes hqInfo.2.1 hrp).mpr hrneq.symm
            have h2q : 2 * q ∣ s + 1 := hcop2q.mul_dvd_of_dvd_of_dvd h2s hqdvd
            exact (hcop2r.mul_left hcopqr).mul_dvd_of_dvd_of_dvd h2q hrdvd
          have hle_s1 : 2 * q * r ≤ s + 1 := Nat.le_of_dvd (by omega) h2qr
          rcases hStart_div s hsSt r hrp hr2 hrdvd with hrU | hrQ | hrR
          · have := hall r hrU hrneq; omega
          · rw [hrQ] at hle_s1; omega
          · have hQR := Q_le_R hV.hR
            rw [hrR] at hle_s1
            have : 2 * q * Qval ≤ 2 * q * R := Nat.mul_le_mul_left (2 * q) (le_of_lt hQR)
            omega
      · omega
    have hstep_a : ∏ s ∈ Sa, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤
        ∏ s ∈ Sa, ((flb (pick s) : ℚ) + 1) / ((flb (pick s) : ℚ) - 1) := by
      refine Finset.prod_le_prod (fun s hs => ?_) (fun s hs => ?_)
      · have hsP := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1).1
        have hs3 : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (show 3 ≤ s by have := (hV.hmem s hsP).2.1; omega)
        have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
        positivity
      · have hle : (flb (pick s) : ℚ) ≤ (s : ℚ) := by exact_mod_cast hlb_le_s s hs
        have h3 : (3 : ℚ) ≤ (flb (pick s) : ℚ) := by exact_mod_cast (hflb (pick s) (hpick_spec s hs).1).2.1
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
    refine hstep_a.trans ?_
    have h_img : ∏ q ∈ Sa.image pick, ((flb q : ℚ) + 1) / ((flb q : ℚ) - 1) =
        ∏ s ∈ Sa, ((flb (pick s) : ℚ) + 1) / ((flb (pick s) : ℚ) - 1) :=
      Finset.prod_image (by simpa [Set.InjOn] using hpick_inj)
    rw [← h_img]
    refine prod_le_prod_of_subset_ge_one ?_ ?_
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨s, hs, rfl⟩
      exact List.mem_toFinset.mpr (hpick_spec s hs).1
    · intro q hq
      have h3 : (3 : ℚ) ≤ (flb q : ℚ) := by
        exact_mod_cast (hflb q (List.mem_toFinset.mp hq)).2.1
      rw [one_le_div (by linarith)]
      linarith
  have hSb_le : ∏ s ∈ Sb, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤
      ((2 ^ (mk - 1) : ℕ) : ℚ) / (((2 ^ (mk - 1) - 2 : ℕ) : ℚ)) := by
    refine mersenne_tail_bound hmk13 (fun s hs => ?_)
    have ⟨hsRem, hoc1⟩ := Finset.mem_filter.mp hs
    have hsSt := (Finset.mem_sdiff.mp hsRem).1
    have ⟨hsP, hsgt⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hsSt).1
    have hsInfo := hV.hmem s hsP
    have hpow : s + 1 = 2 ^ (s + 1).factorization 2 := by
      have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
      rw [hoc1, mul_one] at this
      exact this.symm
    refine ⟨hpow, ?_⟩
    have heodd : Odd ((s + 1).factorization 2) :=
      odd_exp_of_mod_three (m := 1) hsInfo.2.2.1 (by norm_num) (by rw [mul_one]; exact hpow)
    by_contra hlt
    push Not at hlt
    have hlt2 : 2 ^ (s + 1).factorization 2 < 2 ^ mk :=
      Nat.pow_lt_pow_right (by norm_num) hlt
    have hsub : 2 ^ (s + 1).factorization 2 * 1 - 1 = s := by omega
    have hnp := checkOddPows_odd_sound hmers heodd (by omega) (by omega) (by omega)
    rw [hsub] at hnp
    exact hnp hsInfo.1
  have hSc_le : ∏ s ∈ Sc, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤
      ((10 ^ 15 + 1 : ℕ) : ℚ) / ((10 ^ 15 : ℕ) : ℚ) := by
    refine qr_sinks_tail_bound hV.hR (fun s hs => ?_)
    have ⟨hsRem, hsNSb⟩ := Finset.mem_sdiff.mp hs
    have ⟨hsSt, hsNSa⟩ := Finset.mem_sdiff.mp hsRem
    have ⟨hsP, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hsSt).1
    have hsInfo := hV.hmem s hsP
    have hocne1 : ordCompl[2] (s + 1) ≠ 1 := fun h1 =>
      hsNSb (Finset.mem_filter.mpr ⟨hsRem, h1⟩)
    have hnoU : ∀ q ∈ unused, ¬ q ∣ s + 1 := fun q hq hd =>
      hsNSa (Finset.mem_filter.mpr ⟨hsSt, ⟨q, hq, hd⟩⟩)
    have hpf_sub : (s + 1).primeFactors ⊆ ({2, Qval, R} : Finset ℕ) := by
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrdvd := Nat.dvd_of_mem_primeFactors hr
      by_cases hr2 : r = 2
      · subst hr2; simp
      · rcases hStart_div s hsSt r hrp hr2 hrdvd with hrU | hrQ | hrR
        · exact (hnoU r hrU hrdvd).elim
        · rw [hrQ]; simp
        · rw [hrR]; simp
    have hQltR := Q_le_R hV.hR
    have h2ltQ : 2 < Qval := by norm_num [Qval]
    have h2Q : (2 : ℕ) ≠ Qval := by omega
    have h2R : (2 : ℕ) ≠ R := by omega
    have hQR : Qval ≠ R := ne_of_lt hQltR
    have hpow : s + 1 = 2 ^ ((s + 1).factorization 2) *
        Qval ^ ((s + 1).factorization Qval) * R ^ ((s + 1).factorization R) := by
      have hself := Nat.prod_factorization_pow_eq_self (by omega : s + 1 ≠ 0)
      rw [Finsupp.prod, Nat.support_factorization] at hself
      have hsub := Finset.prod_subset hpf_sub (f := fun p => p ^ (s + 1).factorization p) (fun p _ hp => by
        have h0 : (s + 1).factorization p = 0 := by
          rw [← Nat.support_factorization] at hp
          exact Finsupp.notMem_support_iff.mp hp
        rw [h0, pow_zero])
      rw [hself] at hsub
      conv_lhs => rw [hsub]
      rw [Finset.prod_insert (by simp [h2Q, h2R]),
          Finset.prod_insert (by simp [hQR]),
          Finset.prod_singleton, ← mul_assoc]
    have h2s : 2 ∣ s + 1 := by
      obtain ⟨k, hk⟩ := hsInfo.1.odd_of_ne_two (by omega)
      exact ⟨k + 1, by omega⟩
    have he1 : 1 ≤ (s + 1).factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd (by omega) h2s
    obtain ⟨r, hrp, hroc⟩ := Nat.exists_prime_and_dvd hocne1
    have hr2 : r ≠ 2 := by
      intro h2
      subst h2
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : s + 1 ≠ 0) hroc
    have hrdvd : r ∣ s + 1 := hroc.trans (Nat.ordCompl_dvd (s + 1) 2)
    have hqr_pos : 1 ≤ (s + 1).factorization Qval + (s + 1).factorization R := by
      rcases hStart_div s hsSt r hrp hr2 hrdvd with hrU | hrQ | hrR
      · exact (hnoU r hrU hrdvd).elim
      · rw [← hrQ]; have := hrp.factorization_pos_of_dvd (by omega) hrdvd; omega
      · rw [← hrR]; have := hrp.factorization_pos_of_dvd (by omega) hrdvd; omega
    exact ⟨hpow, he1, hqr_pos⟩
  have hnn_Sa : 0 ≤ ∏ s ∈ Sa, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
    refine Finset.prod_nonneg fun s hs => ?_
    have hsP := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1).1
    have : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (show 3 ≤ s by have := (hV.hmem s hsP).2.1; omega)
    have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
    positivity
  have hnn_Sb : 0 ≤ ∏ s ∈ Sb, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
    refine Finset.prod_nonneg fun s hs => ?_
    have hsP := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hs).1).1).1).1
    have : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (show 3 ≤ s by have := (hV.hmem s hsP).2.1; omega)
    have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
    positivity
  have hnn_Sc : 0 ≤ ∏ s ∈ Sc, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
    refine Finset.prod_nonneg fun s hs => ?_
    have hsP := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hs).1).1).1).1
    have : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (show 3 ≤ s by have := (hV.hmem s hsP).2.1; omega)
    have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
    positivity
  have hnn_S : 0 ≤ (num : ℚ) / den := by positivity
  have hnn_mb : (0 : ℚ) ≤ ((2 ^ (mk - 1) : ℕ) : ℚ) / (((2 ^ (mk - 1) - 2 : ℕ) : ℚ)) := by
    have : (0 : ℚ) < ((2 ^ (mk - 1) - 2 : ℕ) : ℚ) := by exact_mod_cast (show 0 < 2 ^ (mk - 1) - 2 by omega)
    positivity
  have hnn_ab : (0 : ℚ) ≤ ∏ q ∈ unused.toFinset, ((flb q : ℚ) + 1) / ((flb q : ℚ) - 1) := by
    refine Finset.prod_nonneg fun q hq => ?_
    have h3 : (3 : ℚ) ≤ (flb q : ℚ) := by exact_mod_cast (hflb q (List.mem_toFinset.mp hq)).2.1
    have : (0 : ℚ) < (flb q : ℚ) - 1 := by linarith
    positivity
  have hSbc := mul_le_mul hSb_le hSc_le hnn_Sc hnn_mb
  have hSabc := mul_le_mul hSa_le hSbc (mul_nonneg hnn_Sb hnn_Sc) hnn_ab
  have htail_eq :
      (∏ q ∈ unused.toFinset, ((flb q : ℚ) + 1) / ((flb q : ℚ) - 1)) *
        ((((2 ^ (mk - 1) : ℕ) : ℚ) / (((2 ^ (mk - 1) - 2 : ℕ) : ℚ))) *
         (((10 ^ 15 + 1 : ℕ) : ℚ) / ((10 ^ 15 : ℕ) : ℚ))) =
      (tn : ℚ) / (td : ℚ) := by
    rw [hflb_eq]
    have hcast : ((((10 ^ 15 + 1) * 2 ^ (mk - 1) : ℕ) : ℚ) /
        (((10 ^ 15 * (2 ^ (mk - 1) - 2) : ℕ) : ℚ))) =
        ((((2 ^ (mk - 1) : ℕ) : ℚ) / (((2 ^ (mk - 1) - 2 : ℕ) : ℚ))) *
         (((10 ^ 15 + 1 : ℕ) : ℚ) / ((10 ^ 15 : ℕ) : ℚ))) := by
      push_cast; ring
    rw [hcast]; ring
  have hPhi_tail : ∏ p ∈ Phi, ((p : ℚ) + 1) / p ≤ (tn : ℚ) / (td : ℚ) := by
    calc ∏ p ∈ Phi, ((p : ℚ) + 1) / p
        ≤ ∏ s ∈ Starts, ((s : ℚ) + 1) / ((s : ℚ) - 1) := hPhi_le
      _ = (∏ s ∈ Sa, ((s : ℚ) + 1) / ((s : ℚ) - 1)) *
          ((∏ s ∈ Sb, ((s : ℚ) + 1) / ((s : ℚ) - 1)) *
           (∏ s ∈ Sc, ((s : ℚ) + 1) / ((s : ℚ) - 1))) := hStarts_split
      _ ≤ (∏ q ∈ unused.toFinset, ((flb q : ℚ) + 1) / ((flb q : ℚ) - 1)) *
          ((((2 ^ (mk - 1) : ℕ) : ℚ) / (((2 ^ (mk - 1) - 2 : ℕ) : ℚ))) *
           (((10 ^ 15 + 1 : ℕ) : ℚ) / ((10 ^ 15 : ℕ) : ℚ))) := hSabc
      _ = (tn : ℚ) / (td : ℚ) := htail_eq
  have hP_le : ∏ p ∈ P, ((p : ℚ) + 1) / p ≤ ((num : ℚ) / den) * ((tn : ℚ) / td) := by
    rw [hPsplit, hInv.hprod]
    exact mul_le_mul_of_nonneg_left hPhi_tail hnn_S
  have hstrict : ((num : ℚ) / den) * ((tn : ℚ) / td) < (Lnum : ℚ) / (Lden : ℚ) := by
    have hden_pos : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hInv.hden
    have htd_pos : (0 : ℚ) < (td : ℚ) := by exact_mod_cast htd
    have hLden_pos : (0 : ℚ) < (Lden : ℚ) := by norm_num [Lden]
    rw [div_mul_div_comm, div_lt_div_iff₀ (mul_pos hden_pos htd_pos) hLden_pos]
    have hq : ((num * tn * Lden : ℕ) : ℚ) < ((den * td * Lnum : ℕ) : ℚ) := by
      exact_mod_cast hineq
    push_cast at hq
    linarith
  linarith [hV.hlo]

private lemma no_prime_between {wt : WTree} {R : ℕ} {P : Finset ℕ} {B p : ℕ}
    {unused : List ℕ} {num den : ℕ}
    (hV : ValidP R P) (hInv : StateInv P B unused num den)
    (hpQ : p < Qval)
    (hsub : checkSubsets wt B p unused 1 = true) :
    ∀ x ∈ P, B < x → p ≤ x := by
  classical
  by_contra h
  push Not at h
  set Mid := P.filter (fun x => B < x ∧ x < p)
  have hne : Mid.Nonempty := by
    obtain ⟨x, hxP, hBx, hxp⟩ := h
    exact ⟨x, Finset.mem_filter.mpr ⟨hxP, hBx, hxp⟩⟩
  set x := Mid.min' hne
  have hxMid : x ∈ Mid := Finset.min'_mem Mid hne
  have ⟨hxP, hBx, hxp⟩ := Finset.mem_filter.mp hxMid
  have hxInfo := hV.hmem x hxP
  set e := (x + 1).factorization 2
  set m := ordCompl[2] (x + 1)
  have hm_eq : 2 ^ e * m = x + 1 := Nat.ordProj_mul_ordCompl_eq_self (x + 1) 2
  have hm_ne0 : m ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hm_eq; omega
  have hQltR := Q_le_R hV.hR
  have hF_mem : ∀ q ∈ m.primeFactors, q ∈ unused ∧ 1 ≤ q := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqm := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := by
      intro h2
      subst h2
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : x + 1 ≠ 0) hqm
    have hqdvd : q ∣ x + 1 := hqm.trans (Nat.ordCompl_dvd (x + 1) 2)
    have hq3 : 3 ≤ q := by have := hqp.two_le; omega
    have h2q : 2 * q ≤ x + 1 :=
      two_mul_le_succ_of_dvd hqp hq3 hxInfo.1 (by omega) hqdvd
    have hqlt : q < x := by omega
    have hqU : q ∈ unused := by
      rcases hV.hfac x hxP q hqp hq2 hqdvd with hqP | hq223 | hq3967 | hq607 | hqQ | hqR
      · have hqle : q ≤ B := by
          by_contra hgt
          have hqMid : q ∈ Mid := Finset.mem_filter.mpr ⟨hqP, by omega, lt_trans hqlt hxp⟩
          have := Finset.min'_le Mid q hqMid
          omega
        refine hInv.hcov q (Or.inl (Finset.mem_filter.mpr ⟨hqP, hqle⟩)) ?_
        intro y hy hd
        have ⟨hyP, hyle⟩ := Finset.mem_filter.mp hy
        have := hV.huniq q (Or.inl hqP) x hxP y hyP hqdvd hd
        omega
      · subst hq223
        refine hInv.hcov 223 (Or.inr (Or.inl rfl)) ?_
        intro y hy hd
        have ⟨hyP, hyle⟩ := Finset.mem_filter.mp hy
        have := hV.huniq 223 (Or.inr (Or.inl rfl)) x hxP y hyP hqdvd hd
        omega
      · subst hq3967
        refine hInv.hcov 3967 (Or.inr (Or.inr (Or.inr rfl))) ?_
        intro y hy hd
        have ⟨hyP, hyle⟩ := Finset.mem_filter.mp hy
        have := hV.huniq 3967 (Or.inr (Or.inr (Or.inl rfl))) x hxP y hyP hqdvd hd
        omega
      · subst hq607
        refine hInv.hcov 607 (Or.inr (Or.inr (Or.inl rfl))) ?_
        intro y hy hd
        have ⟨hyP, hyle⟩ := Finset.mem_filter.mp hy
        have := hV.huniq 607 (Or.inr (Or.inr (Or.inr rfl))) x hxP y hyP hqdvd hd
        omega
      · rw [hqQ] at hqlt; omega
      · rw [hqR] at hqlt; omega
    exact ⟨hqU, by omega⟩
  have hm_prod : m = ∏ q ∈ m.primeFactors, q := by
    have hself := Nat.prod_factorization_pow_eq_self hm_ne0
    rw [Finsupp.prod, Nat.support_factorization] at hself
    conv_lhs => rw [← hself]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqm := Nat.dvd_of_mem_primeFactors hq
    have hqU := (hF_mem q hq).1
    have hqsub := (hInv.hsub q hqU).1
    have hqU' : q ∈ P ∨ q = 223 ∨ q = 3967 ∨ q = 607 := by
      rcases hqsub with hqS | h223 | h607 | h3967
      · exact Or.inl (Finset.mem_filter.mp hqS).1
      · exact Or.inr (Or.inl h223)
      · exact Or.inr (Or.inr (Or.inr h607))
      · exact Or.inr (Or.inr (Or.inl h3967))
    have hpos : 1 ≤ m.factorization q := hqp.factorization_pos_of_dvd hm_ne0 hqm
    have hlt2 : m.factorization q < 2 := by
      by_contra hge2
      push Not at hge2
      have hq2m : q ^ 2 ∣ m :=
        (pow_dvd_pow q hge2).trans (Nat.ordProj_dvd m q)
      exact hV.hsqf q hqU' x hxP (hq2m.trans (Nat.ordCompl_dvd (x + 1) 2))
    have heq1 : m.factorization q = 1 := by omega
    rw [heq1, pow_one]
  have hm_mod3 : m % 3 = 1 := by
    rw [hm_prod]
    exact prod_mod_three_eq_one (fun q hq => (hInv.hsub q (hF_mem q hq).1).2.2.2.1)
  have heodd : Odd e := odd_exp_of_mod_three hxInfo.2.2.1 hm_mod3 hm_eq.symm
  have hval : 2 ^ e * (1 * ∏ q ∈ m.primeFactors, q) - 1 = x := by
    rw [one_mul, ← hm_prod, hm_eq]
    omega
  have hnp := checkSubsets_sound unused 1 hsub m.primeFactors hF_mem e heodd
    (by omega) (by omega) (by omega)
  rw [hval] at hnp
  exact hnp hxInfo.1

private lemma checkCert_sound {wt : WTree} {R : ℕ} {P : Finset ℕ} (hV : ValidP R P) :
    ∀ c B unused num den,
      StateInv P B unused num den →
      checkCert wt c B unused num den = true → False := by
  intro c
  induction c with
  | hi =>
    intro B unused num den hInv hchk
    simp only [checkCert, decide_eq_true_eq] at hchk
    have hS_le_P : ∏ p ∈ P.filter (· ≤ B), ((p : ℚ) + 1) / p ≤ ∏ p ∈ P, ((p : ℚ) + 1) / p := by
      refine prod_le_prod_of_subset_ge_one (Finset.filter_subset _ _) (fun p hp => ?_)
      have hp1 : (0 : ℚ) < (p : ℚ) := by
        have := (hV.hmem p hp).2.1
        exact_mod_cast (show 0 < p by omega)
      rw [one_le_div hp1]
      linarith
    rw [hInv.hprod] at hS_le_P
    have hnum_le : (num : ℚ) / den ≤ (Unum : ℚ) / Uden := hS_le_P.trans hV.hhi
    have hden_pos : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hInv.hden
    have hUden_pos : (0 : ℚ) < (Uden : ℚ) := by norm_num [Uden]
    rw [div_le_div_iff₀ hden_pos hUden_pos] at hnum_le
    have hq : ((den * Unum : ℕ) : ℚ) < ((num * Uden : ℕ) : ℚ) := by exact_mod_cast hchk
    push_cast at hq
    linarith
  | lo mk lbs =>
    intro B unused num den hInv hchk
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨⟨⟨hmk13, hmkodd⟩, hmers⟩, hmatch⟩ := hchk
    cases hres : checkLbs wt B unused unused lbs
        ((10 ^ 15 + 1) * 2 ^ (mk - 1)) (10 ^ 15 * (2 ^ (mk - 1) - 2)) with
    | none => rw [hres] at hmatch; simp at hmatch
    | some p =>
      rcases p with ⟨tn, td⟩
      rw [hres] at hmatch
      simp only [decide_eq_true_eq] at hmatch
      exact leaf_low_contradiction hV hInv hmk13 hmkodd hmers hres hmatch
  | br p l r ihl ihr =>
    intro B unused num den hInv hchk
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hBp, hp5057⟩, hpQ⟩, hsub⟩, hl⟩, hr⟩ := hchk
    have hno := no_prime_between hV hInv hpQ hsub
    by_cases hpP : p ∈ P
    · have hpInfo := hV.hmem p hpP
      have hfilt : P.filter (· ≤ p) = insert p (P.filter (· ≤ B)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hxP, hxp⟩
          by_cases hle : x ≤ B
          · exact Or.inr ⟨hxP, hle⟩
          · have hpx := hno x hxP (by omega)
            exact Or.inl (by omega)
        · rintro (rfl | ⟨hxP, hxB⟩)
          · exact ⟨hpP, le_rfl⟩
          · exact ⟨hxP, by omega⟩
      have hpnot : p ∉ P.filter (· ≤ B) := by simp [not_le.mpr hBp]
      have hnew_prod : ∏ x ∈ P.filter (· ≤ p), ((x : ℚ) + 1) / x =
          ((num * (p + 1) : ℕ) : ℚ) / ((den * p : ℕ) : ℚ) := by
        rw [hfilt, Finset.prod_insert hpnot, hInv.hprod]
        push_cast; ring
      set newU := p :: unused.filter (fun q => (p + 1) % q != 0)
      have hnew_inv : StateInv P p newU (num * (p + 1)) (den * p) := by
        refine ⟨by omega, Nat.mul_pos hInv.hden (by omega), hnew_prod, ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨Or.inl (Finset.mem_filter.mpr ⟨hpP, le_rfl⟩),
              hpInfo.1, by omega, hpInfo.2.2.1, le_rfl⟩
          · have hqU := (List.mem_filter.mp hq').1
            have hi := hInv.hsub q hqU
            refine ⟨?_, hi.2.1, hi.2.2.1, hi.2.2.2.1, by omega⟩
            rcases hi.1 with hqS | h2 | h3 | h4
            · exact Or.inl (by rw [hfilt]; exact Finset.mem_insert_of_mem hqS)
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr h4))
        · refine List.nodup_cons.mpr ⟨?_, hInv.hnodup.filter _⟩
          intro hpm
          have := (hInv.hsub p (List.mem_filter.mp hpm).1).2.2.2.2
          omega
        · intro q hq hnodvd
          by_cases hqp : q = p
          · subst hqp; exact List.mem_cons_self
          · have hqold : q ∈ P.filter (· ≤ B) ∨ q = 223 ∨ q = 607 ∨ q = 3967 := by
              rcases hq with hqS' | h2 | h3 | h4
              · rw [hfilt] at hqS'
                rcases Finset.mem_insert.mp hqS' with rfl | hqS
                · exact (hqp rfl).elim
                · exact Or.inl hqS
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr (Or.inl h3))
              · exact Or.inr (Or.inr (Or.inr h4))
            have hqU : q ∈ unused := hInv.hcov q hqold (fun y hy =>
              hnodvd y (by rw [hfilt]; exact Finset.mem_insert_of_mem hy))
            have hndp : ¬ q ∣ p + 1 := hnodvd p (Finset.mem_filter.mpr ⟨hpP, le_rfl⟩)
            have hmod : (p + 1) % q ≠ 0 := fun h0 => hndp (Nat.dvd_of_mod_eq_zero h0)
            exact List.mem_cons_of_mem p (List.mem_filter.mpr ⟨hqU, by simp [hmod]⟩)
      exact ihl p newU (num * (p + 1)) (den * p) hnew_inv hl
    · have hfilt : P.filter (· ≤ p) = P.filter (· ≤ B) := by
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hxP, hxp⟩
          refine ⟨hxP, ?_⟩
          by_contra hgt
          have hpx := hno x hxP (by omega)
          have hxeq : x = p := by omega
          exact hpP (hxeq ▸ hxP)
        · rintro ⟨hxP, hxB⟩
          exact ⟨hxP, by omega⟩
      have hnew_inv : StateInv P p unused num den := by
        refine ⟨by omega, hInv.hden, by rw [hfilt]; exact hInv.hprod, ?_, hInv.hnodup, ?_⟩
        · intro q hq
          have hi := hInv.hsub q hq
          rw [hfilt]
          exact ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, by omega⟩
        · intro q hq hnodvd
          rw [hfilt] at hq hnodvd
          exact hInv.hcov q hq hnodvd
      exact ihr p unused num den hnew_inv hr

/- ### 6. Concrete witness tree and proof certificate -/
private def compWTree : WTree :=
  (.node 1039917055 5 (.node 16775071 1447 (.node 1826815 5 (.node 262141 11 (.node 65527 7 (.node 31735 5 (.node 15865 5 (.node 7135 5 .leaf .leaf) (.node 28543 17 .leaf .leaf)) (.node 32767 7 (.node 32761 181 .leaf .leaf) (.node 38845 5 .leaf .leaf))) (.node 131047 7 (.node 114175 5 (.node 77695 5 .leaf .leaf) (.node 126925 5 .leaf .leaf)) (.node 253885 5 (.node 253855 5 .leaf .leaf) .leaf))) (.node 621535 5 (.node 456703 13 (.node 310765 5 (.node g6 11 .leaf .leaf) (.node 310783 11 .leaf .leaf)) (.node 507775 5 (.node 507703 7 .leaf .leaf) (.node 524191 19 .leaf .leaf))) (.node 1082887 13 (.node 1048441 17 (.node 1015543 211 .leaf .leaf) (.node 1048567 13 .leaf .leaf)) (.node 1243135 5 (.node 1243063 89 .leaf .leaf) .leaf)))) (.node 4194295 5 (.node 3538561 13 (.node 2096887 13 (.node 2030845 5 (.node 2030815 5 .leaf .leaf) (.node 2096767 233 .leaf .leaf)) (.node 2097151 7 (.node 2097145 5 .leaf .leaf) (.node 2486143 11 .leaf .leaf))) (.node 4193767 41 (.node 4062175 5 (.node f3 5 .leaf .leaf) (.node 4062205 5 .leaf .leaf)) (.node 4193791 7 (.node 4193785 5 .leaf .leaf) .leaf))) (.node 8387551 137 (.node f4 5 (.node 4972255 5 (.node 4331551 7 .leaf .leaf) (.node 4972543 29 .leaf .leaf)) (.node 8123263 17 (.node 7307263 17 .leaf .leaf) (.node 8387071 7 .leaf .leaf))) (.node 8388607 47 (.node 8388541 7 (.node 8387575 5 .leaf .leaf) (.node 8388583 7 .leaf .leaf)) (.node 14612743 37 (.node 9944575 5 .leaf .leaf) .leaf))))) (.node 134217463 19 (.node 58450975 5 (.node 33550303 29 (.node 19889023 7 (.node 16775167 1531 (.node 16775143 7 .leaf .leaf) (.node 16777087 71 .leaf .leaf)) (.node 32497405 5 (.node 29229055 5 .leaf .leaf) (.node 33550207 761 .leaf .leaf))) (.node 34650631 97 (.node 33554365 5 (.node 33554335 5 .leaf .leaf) (.node 33554431 31 .leaf .leaf)) (.node d8 59 (.node 39778303 2693 .leaf .leaf) .leaf))) (.node a2 23 (.node 67100575 5 (.node 64994815 5 (.node f1 5 .leaf .leaf) (.node 67100287 29 .leaf .leaf)) (.node 67108333 17 (.node 67100671 11 .leaf .leaf) (.node 67108735 5 .leaf .leaf))) (.node 134216671 229 (.node 129989623 2239 (.node 79556095 5 .leaf .leaf) (.node 134201215 5 .leaf .leaf)) (.node 134217343 13 (.node 134216701 31 .leaf .leaf) .leaf)))) (.node 277203271 31 (.node 233832445 5 (.node 226466311 3041 (.node 138602527 7 (.node 134217727 7 .leaf .leaf) (.node 159113215 5 .leaf .leaf)) (.node 233830663 11 (.node b3 5 .leaf .leaf) (.node e0 13 .leaf .leaf))) (.node 268433335 5 (.node 268402303 13 (.node 268401151 17 .leaf .leaf) (.node 268402687 7 .leaf .leaf)) (.node 268434943 7 (.node 268433407 11 .leaf .leaf) .leaf))) (.node 536869375 5 (.node 467664895 5 (.node 467607805 5 (.node 318224383 37 .leaf .leaf) (.node b9 17 .leaf .leaf)) (.node 519958525 5 (.node 519958495 5 .leaf .leaf) (.node 536866687 7 .leaf .leaf))) (.node 935215615 5 (.node 536870911 233 (.node 536869855 5 .leaf .leaf) (.node 905865247 7 .leaf .leaf)) (.node 935329783 17 (.node 935328007 113 .leaf .leaf) .leaf)))))) (.node 34359670783 33773 (.node 4435252351 19379 (.node 2147467231 7 (.node 1272905725 5 (.node 1073733631 8941 (.node 1073610751 19 (.node 1073604607 43 .leaf .leaf) (.node 1073733613 29 .leaf .leaf)) (.node 1108820221 19 (.node 1073739775 5 .leaf .leaf) (.node 1272897535 5 .leaf .leaf))) (.node 2079834103 4021 (.node 1870659583 13 (.node 1870431223 47 .leaf .leaf) (.node c9 5 .leaf .leaf)) (.node 2147466751 31 (.node 2147466685 5 .leaf .leaf) .leaf))) (.node 4294418431 37 (.node 3740862463 13 (.node 2217626173 7 (.node 2147479423 17 .leaf .leaf) (.node e3 5 .leaf .leaf)) (.node 3741319135 5 (.node 3741312031 107 .leaf .leaf) (.node 4159667965 5 .leaf .leaf))) (.node 4294934527 13 (.node 4294933375 5 (.node 4294443007 33601 .leaf .leaf) (.node 4294934455 5 .leaf .leaf)) (.node 4294967293 9241 (.node 4294959103 59 .leaf .leaf) .leaf)))) (.node 17177673727 73 (.node 8589868927 761 (.node 8319335935 5 (.node 5091622903 3623 (.node 4435280887 31 .leaf .leaf) (.node 7481724895 5 .leaf .leaf)) (.node 8589866743 17 (.node 8319336415 5 .leaf .leaf) (.node 8589867007 43 .leaf .leaf))) (.node 10183180285 5 (.node 8589934591 7 (.node 8589917695 5 .leaf .leaf) (.node 8870504695 5 .leaf .leaf)) (.node 16638671863 11 (.node 14965276543 7 .leaf .leaf) .leaf))) (.node 20366360575 5 (.node 17179738111 61 (.node 17179733503 17 (.node 17177772031 7 .leaf .leaf) (.node 17179737823 59 .leaf .leaf)) (.node 17179869175 5 (.node 17179836415 5 .leaf .leaf) (.node 17741123551 17 .leaf .leaf))) (.node 34359466975 5 (.node 29926899583 7 (.node 20366491615 5 .leaf .leaf) (.node 33277343743 7 .leaf .leaf)) (.node 34359475711 11 (.node 34359468031 7 .leaf .leaf) .leaf))))) (.node 549751471615 5 (.node 119707598335 5 (.node 68718934015 5 (.node 59861106175 5 (.node 35482018783 28201 (.node 34359738367 31 .leaf .leaf) (.node 40732721143 281 .leaf .leaf)) (.node 68710694911 17 (.node 66554687455 5 .leaf .leaf) (.node 68711088127 11 .leaf .leaf))) (.node 70964494207 73 (.node 68719345663 20897 (.node 68718951295 5 .leaf .leaf) (.node 68719476703 17 .leaf .leaf)) (.node 81465966463 7 (.node 81465442303 7 .leaf .leaf) .leaf))) (.node 239444424703 11 (.node 137438683135 5 (.node 137437867903 7 (.node 133109374975 5 .leaf .leaf) (.node 137437902847 7 .leaf .leaf)) (.node 141928075135 5 (.node 137438953471 223 .leaf .leaf) (.node 162930884575 5 .leaf .leaf))) (.node 274877906815 5 (.node 274875736063 79 (.node 266218749823 13 .leaf .leaf) (.node 274875805183 7 .leaf .leaf)) (.node 532437499903 3697 (.node 283857976831 11 .leaf .leaf) .leaf)))) (.node 3831110795263 19 (.node 1099503220735 5 (.node 651723538303 137 (.node 549754732543 17 (.node 549751611391 18583 .leaf .leaf) (.node 549755813887 7 .leaf .leaf)) (.node 1064874999295 5 (.node 957777698815 5 .leaf .leaf) (.node 1099502944255 5 .leaf .leaf))) (.node 2199005886463 17 (.node 1135431907327 179 (.node 1099511627263 7 .leaf .leaf) (.node 2129749999615 5 .leaf .leaf)) (.node 2199023255551 13367 (.node 2199018930175 5 .leaf .leaf) .leaf))) (.node 140737488355327 2351 (.node 4541727629311 17 (.node 4398012882943 2297 (.node 4398011777023 17 .leaf .leaf) (.node 4398046509055 5 .leaf .leaf)) (.node 8796093022207 431 (.node 8796023545855 5 .leaf .leaf) (.node 35184372088831 7 .leaf .leaf))) (.node 36028797018963967 23 (.node 2251799813685247 7 (.node 562949953421311 127 .leaf .leaf) (.node 9007199254740991 6361 .leaf .leaf)) (.node 576460752303423487 179951 (.node 144115188075855871 7 .leaf .leaf) .leaf)))))))

private def mainCert : Cert :=
  (.br 7933
  (.br 8191
    .hi
    (.br 19423
      (.br 63463
        (.br i5
          .hi
          (.br i1
            .hi
            (.br d3
              (.lo 31 [c1, 28304497, b0, b0])
              (.lo 31 [28304497, b0, b0]))))
        (.br i5
          (.br i1
            (.br d3
              (.br g9
                (.lo 31 [8123383, c1, a2, a4, f1])
                (.lo 31 [c1, a2, a4, h5, h5]))
              (.lo 31 [a2, a4, g9, h5]))
            (.lo 19 [a4, b0, g9, h5]))
          (.br i1
            (.lo 19 [a2, g9, h5])
            (.lo 19 [b0, g9, h5]))))
      (.br 63463
        (.lo 17 [28304497, g6, g6])
        (.lo 17 [g9, g6, g6]))))
  (.br 8191
    (.br 16381
      (.br 19423
        .hi
        (.br 126943
          (.br i5
            .hi
            (.br d3
              (.br c1
                (.br a6
                  (.lo 31 [a3, b9, c5, c5, c5])
                  (.lo 31 [b9, d8, c5, c5, c5]))
                (.lo 31 [b7, a6, f4, 1048574, 1048574]))
              (.br a6
                (.lo 31 [a3, c5, c5, c5])
                (.lo 31 [d8, c5, c5, c5]))))
          (.br i5
            (.br d3
              (.br c1
                (.br a5
                  (.lo 31 [h6, 1272967621, a4, f7, f7])
                  (.br 2031103
                    (.lo 31 [16248823, b9, a4, f4, i4, i4])
                    (.lo 31 [b9, a4, f4, i4, i4, i4])))
                (.br a5
                  (.lo 31 [h6, b7, a4, f7, f7])
                  (.lo 31 [b7, a4, f4, h7, h7, h7])))
              (.br a5
                (.lo 31 [h6, a4, f7, f7])
                (.lo 31 [a4, f4, h7, h7, h7])))
            (.br d3
              (.lo 31 [c1, f4, 524288, 524288, a5])
              (.lo 31 [f4, 524288, 524288, a5])))))
      (.br 19423
        (.br 126943
          (.br i5
            (.br i1
              (.br f8
                .hi
                (.br d3
                  (.br e7
                    .hi
                    (.br c1
                      .hi
                      (.br a4
                        (.br a6
                          (.br b7
                            .hi
                            (.br f9
                              (.br c7
                                .hi
                                (.br g3
                                  (.br d0
                                    (.br a3
                                      .hi
                                      (.br b5
                                        .hi
                                        (.br a7
                                          .hi
                                          (.lo 61 [g0, b4, g5, c2, c2]))))
                                    (.br a3
                                      (.br b5
                                        (.br a7
                                          .hi
                                          (.lo 61 [e4, i9, b4, e5, c2, c2]))
                                        (.lo 61 [i9, b4, e5, c2, a7]))
                                      (.br b5
                                        (.lo 61 [e4, b4, e5, g5, c2, a7])
                                        (.lo 61 [b4, e5, g5, c2, a7]))))
                                  (.br d0
                                    (.br d4
                                      (.lo 31 [c3, e6, a3, c6, c6])
                                      (.br a3
                                        (.br b5
                                          (.br a7
                                            (.lo 61 [d6, b1, d9, b2, a1, a1, a1])
                                            (.lo 61 [b1, d9, b2, a1, a1, a1, a1]))
                                          (.lo 61 [d9, b2, a0, a0, a0, a0]))
                                        (.br b5
                                          (.br a7
                                            (.lo 61 [d6, b1, b2, f5, a1, a1, a1])
                                            (.lo 61 [b1, b2, f5, a1, a1, a1, a1]))
                                          (.lo 61 [b2, f5, a0, a0, a0, a0]))))
                                    (.br d4
                                      (.lo 31 [c3, h9, a3, c6, c6])
                                      (.br a3
                                        (.br b5
                                          (.lo 61 [b1, d9, c0, a0, a0, a0, a0])
                                          (.lo 61 [d9, c0, a0, a0, a0, a0]))
                                        (.br b5
                                          (.lo 61 [b1, c0, f5, a0, a0, a0, a0])
                                          (.lo 61 [c0, f5, a0, a0, a0, a0])))))))
                              (.br c7
                                (.lo 31 [e9, a3, g1, c6, e3, e3])
                                (.br g3
                                  (.lo 31 [b4, a3, 137437872127, c2, a7])
                                  (.br d4
                                    (.lo 31 [c3, a3, g1, c6, c6])
                                    (.lo 31 [a3, g7, g8, g8, g8, g8]))))))
                          (.br b7
                            (.br f9
                              (.br c7
                                .hi
                                (.br g3
                                  (.br c8
                                    .hi
                                    (.br d0
                                      (.br b5
                                        (.lo 61 [e4, g0, b4, f0, a7, i6])
                                        (.lo 61 [g0, b4, f0, a7, i6]))
                                      (.lo 31 [b4, 8518933242961, f0, a7, i6])))
                                  (.br c8
                                    (.br d0
                                      (.br d4
                                        (.br b5
                                          (.lo 61 [e4, c3, e6, b6, b8, b8])
                                          (.lo 61 [c3, e6, b6, b8, b8]))
                                        (.br b5
                                          (.br a7
                                            (.lo 61 [d6, b1, b2, b6, a9, a1, a1])
                                            (.lo 61 [b1, b2, b6, a9, a1, a1, a1]))
                                          (.br a7
                                            (.lo 61 [d6, b2, b6, a9, a1, a1])
                                            (.lo 61 [b2, b6, a9, a1, a1, a1]))))
                                      (.br d4
                                        (.lo 31 [c3, b6, h9, b8, b8])
                                        (.br b5
                                          (.br a7
                                            (.lo 61 [d6, b1, b6, c0, a9, a1, a1])
                                            (.lo 61 [b1, b6, c0, a9, a1, a1, a1]))
                                          (.lo 61 [b6, c0, a9, a0, a0, a0]))))
                                    (.br d0
                                      (.br d4
                                        (.lo 31 [c3, e6, b8, c9, c9])
                                        (.br b5
                                          (.lo 61 [b1, b2, a9, a0, a0, a0, a0])
                                          (.lo 61 [b2, a9, a0, a0, a0, a0])))
                                      (.br d4
                                        (.lo 31 [c3, h9, b8, c9, c9])
                                        (.br b5
                                          (.lo 61 [b1, c0, a9, a0, a0, a0, a0])
                                          (.lo 61 [c0, a9, a0, a0, a0, a0])))))))
                              (.br c7
                                (.lo 31 [e9, b8, g1, e3, c8, c9])
                                (.br g3
                                  (.lo 31 [b4, f0, 137437872127, a7, c8])
                                  (.br c8
                                    (.lo 31 [b6, a9, g7, e1, e1, e1])
                                    (.lo 31 [a9, g7, e1, e1, e1, e1])))))
                            (.br f9
                              (.br c7
                                (.lo 31 [e9, d0, c6, e3, c8, c9])
                                (.br g3
                                  (.lo 31 [b4, d0, 133109129281, a7, c8])
                                  (.lo 31 [d0, e0, i2, i2, i2, i2])))
                              (.br c7
                                (.lo 31 [e9, g1, c6, e3, c8, c9])
                                (.lo 31 [g7, e0, c4, c4, c4, c4])))))
                        (.br a6
                          (.br b7
                            (.br g2
                              (.lo 31 [d5, a9, a3, a2, a8, a8])
                              (.lo 31 [a9, a3, a2, a8, a8, a8]))
                            (.br g2
                              (.lo 31 [d5, a3, e0, a2, a8, a8])
                              (.lo 31 [a3, e0, a2, a8, a8, a8])))
                          (.br b7
                            (.br g2
                              (.lo 31 [d5, a9, a2, a8, a8, a8])
                              (.lo 31 [a9, a2, a8, a8, a8, a8]))
                            (.br g2
                              (.lo 31 [d5, e0, a2, a8, a8, a8])
                              (.lo 31 [e0, a2, a8, a8, a8, a8])))))))
                  (.br e7
                    (.br 2096893
                      (.lo 31 [935214277, a2, a4, a6, d8])
                      (.lo 31 [467607361, a2, a4, a6, d8]))
                    (.lo 31 [a2, a4, a6, f3, f3]))))
              (.br f8
                (.br 524221
                  (.br d3
                    (.br c1
                      (.br a4
                        .hi
                        (.br b0
                          .hi
                          (.br a6
                            (.br g2
                              (.br c7
                                (.br d5
                                  (.lo 31 [i7, d7, a3, d1, e8, f2])
                                  (.lo 31 [d7, 2199006445567, a3, d1, e8, f2]))
                                (.br d5
                                  (.br 554410111
                                    (.lo 31 [i8, i7, a3, d1, 274842779647])
                                    (.br f2
                                      (.lo 31 [283857976897, 239442595921, a3, e2, e2, e2])
                                      (.lo 31 [239442595921, a3, e2, e2, e2, e2])))
                                  (.lo 31 [29930324545, a3, i3, i3, i3, i3])))
                              (.br c7
                                (.lo 31 [d7, a3, d1, e8, 5091584065, f2])
                                (.br 554410111
                                  (.lo 31 [i8, a3, d1, i0, 68718952447])
                                  (.lo 31 [a3, g4, g4, g4, g4, g4]))))
                            (.br g2
                              (.br c7
                                (.lo 31 [d7, d5, d1, e8, c8, f2])
                                (.lo 31 [d5, b9, b3, c4, c4, c4]))
                              (.br c7
                                (.lo 31 [d7, d1, e8, 5091584065, c8, f2])
                                (.lo 31 [b9, b3, c4, c4, c4, c4]))))))
                      (.br a4
                        (.lo 31 [f9, b7, b3, a6, b0, b0])
                        (.lo 31 [b7, b3, f1, a6, b0, b0])))
                    (.lo 31 [b3, a4, a6, b0, b0]))
                  (.br d3
                    (.br c1
                      (.lo 31 [b9, d2, a4, a6, b0, b0])
                      (.lo 31 [b7, d2, a4, a6, b0, b0]))
                    (.lo 31 [d2, a4, a6, b0, b0])))
                (.br d3
                  (.lo 31 [c1, a4, a6, b0, e7, f3])
                  (.lo 31 [a4, a6, b0, e7, f3]))))
            (.br i1
              (.br f8
                (.br 524221
                  (.br d3
                    (.lo 31 [c1, b3, a2, a6, d8])
                    (.lo 31 [b3, a2, a6, d8]))
                  (.br d3
                    (.lo 31 [c1, d2, a2, a6, d8])
                    (.lo 31 [d2, a2, a6, d8])))
                (.br d3
                  (.lo 31 [c1, a2, a6, e7, f3])
                  (.lo 31 [a2, a6, e7, f3])))
              (.lo 19 [a6, b0, f8, f3])))
          (.br i5
            (.br i1
              (.br f8
                (.br 524221
                  (.br d3
                    (.br c1
                      (.br a5
                        (.lo 31 [h6, d1, i0, a7, a4])
                        (.br 2031103
                          (.lo 31 [16248823, b9, b3, a2, a4, f1])
                          (.br a4
                            (.lo 31 [f9, b9, b3, a2, f6, f6])
                            (.lo 31 [b9, b3, a2, f1, f6, f6]))))
                      (.br a5
                        (.lo 31 [h6, b7, i0, a7, a4])
                        (.br 2031103
                          (.lo 31 [16248823, b7, b3, a2, a4, f1])
                          (.br a4
                            (.lo 31 [f9, b7, b3, a2, f6, f6])
                            (.lo 31 [b7, b3, a2, f1, f6, f6])))))
                    (.lo 31 [b3, a2, a4, a5, a5]))
                  (.br d3
                    (.br c1
                      (.lo 31 [b9, d2, a2, a4, a5, a5])
                      (.lo 31 [b7, d2, a2, a4, a5, a5]))
                    (.lo 31 [d2, a2, a4, a5, a5])))
                (.br d3
                  (.lo 31 [c1, a2, a4, e7, a5, a5])
                  (.lo 31 [a2, a4, e7, a5, a5])))
              (.br f8
                (.br 524221
                  (.lo 19 [b3, a4, b0, a5, a5])
                  (.lo 19 [d2, a4, b0, a5, a5]))
                (.lo 19 [a4, b0, e7, a5, a5])))
            (.br i1
              (.lo 19 [a2, f8, a5, a5])
              (.lo 19 [b0, f8, a5, a5]))))
        (.lo 17 [f8, g6, g6, 126943])))
    (.lo 17 [g6, 19423, 126943])))

private lemma mainCert_ok : checkCert compWTree mainCert 5056 [223, 607, 3967] 1 1 = true := by
  decide

private lemma init_state_inv {R : ℕ} {P : Finset ℕ} (hV : ValidP R P) :
    StateInv P 5056 [223, 607, 3967] 1 1 := by
  have hemp : P.filter (· ≤ 5056) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
    intro hx
    have := (hV.hmem x hx).2.1
    omega
  refine ⟨le_rfl, by norm_num, ?_, ?_, by decide, ?_⟩
  · rw [hemp]; simp
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨Or.inr (Or.inl rfl), by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro q hq _
    rw [hemp] at hq
    rcases hq with h0 | rfl | rfl | rfl
    · exact (Finset.notMem_empty q h0).elim
    · simp
    · simp
    · simp

end H4PackingProof

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1.H4 := by
  intro R hR P hmem hfac huniq hsqf hlo hhi
  have hV : H4PackingProof.ValidP R P :=
    ⟨hR, hmem, hfac, huniq, hsqf,
      (H4PackingProof.L_le_bound hR).trans hlo,
      by simpa [H4PackingProof.Unum, H4PackingProof.Uden] using hhi⟩
  exact H4PackingProof.checkCert_sound hV H4PackingProof.mainCert 5056 [223, 607, 3967] 1 1
    (H4PackingProof.init_state_inv hV) H4PackingProof.mainCert_ok
