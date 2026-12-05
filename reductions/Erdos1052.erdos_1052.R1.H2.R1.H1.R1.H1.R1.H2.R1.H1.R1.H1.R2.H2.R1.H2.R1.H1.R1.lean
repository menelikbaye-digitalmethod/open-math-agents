import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1

/-! Peeling a singleton terminal leaves one of three balances. In each balance,
a terminal must occur in a small explicit list. The proof uses the additive
transport and pure-power tail from the parent and the exact 3- and q-adic ledgers. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1

open Finset

lemma singleton_ledger {R : Finset ℕ} {D k b q : ℕ} (Dpos : 0 < D) (qp : q.Prime)
    (pr : ∀ r ∈ R, r.Prime ∧ 3 < r)
    (bal : D*(∏ r ∈ R,(r+1))=2^k*(3^b*q)*(∏ r ∈ R,r)) (t : ℕ) :
    D.factorization t + ∑ r ∈ R,(r+1).factorization t =
      (if t = 2 then k else 0)+(if t = 3 then b else 0)+(if t ∈ R then 1 else 0)+
      (if t = q then 1 else 0) := by
  have nn := Finset.prod_ne_zero_iff.mpr (fun r (_ : r ∈ R) => Nat.succ_ne_zero r)
  have h := congrArg (fun n : ℕ => n.factorization t) bal
  change (D*(∏ r ∈ R,(r+1))).factorization t = _ at h
  rw [Nat.factorization_mul Dpos.ne' nn,Finsupp.add_apply,
    Nat.factorization_prod_apply (fun r _ => Nat.succ_ne_zero r)] at h
  rw [h,show 2^k*(3^b*q)*(∏r ∈ R,r)=(2^k*3^b*(∏r ∈ R,r))*q by ac_rfl]
  have live : (2^k*3^b*(∏r ∈ R,r))≠0 := by
    exact mul_ne_zero (by positivity) (Finset.prod_ne_zero_iff.mpr (fun r hr => (pr r hr).1.ne_zero))
  rw [Nat.factorization_mul live qp.ne_zero,Finsupp.add_apply,OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1.right_depth R pr,
    qp.factorization,Finsupp.single_apply]
  simp [eq_comm]

lemma charge_sum (R E : Finset ℕ) (sub : E ⊆ R) (pr : ∀ r ∈ R, r.Prime ∧ 3 < r)
    (child : ∀ i ∈ R \ E, ∃ r ∈ R,r ∣ i+1)
    (unique : ∀ r ∈ R, ∀ i ∈ R, ∀ j ∈ R,r ∣ i+1 → r ∣ j+1 → i = j) :
    ∑ r ∈ R,1/((r:ℚ)+1) ≤ ∑ r ∈ E,2/((r:ℚ)-1) := by
  let c := fun r : ℕ => 1/((r:ℚ)+1)
  let u := fun r : ℕ => 2/((r:ℚ)-1)
  have comp {r : ℕ} (hr : r ∈ R) : c r ≤ 1/((r:ℚ)-1) := by
    have gt : (3:ℚ) < r := by exact_mod_cast (pr r hr).2
    apply (div_le_div_iff₀ (by positivity) (by linarith)).mpr
    linarith
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1.transport R E sub c u u
  · intro r hr
    simp only [ite_self]
    have gt : (3:ℚ) < r := by exact_mod_cast (pr r hr).2
    exact (comp hr).trans ((div_le_div_iff_of_pos_right (by linarith)).mpr (by norm_num))
  · exact child
  · exact unique
  · intro r hr i hi d
    simp only [ite_self]
    have l := (pr r hr).2
    have h := (pr i hi).2
    have growth := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le (pr r hr).1 (by omega) (pr i hi).1 (by omega) d
    have rr : (3:ℚ) < r := by exact_mod_cast l
    have ii : (3:ℚ) < i := by exact_mod_cast h
    have gg : (2:ℚ)*r ≤ i+1 := by exact_mod_cast growth
    have up : u i ≤ 1/((r:ℚ)-1) := by
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      linarith
    exact (add_le_add (comp hr) up).trans_eq (by dsimp [u]; ring)

lemma loss_lower {R : Finset ℕ} {p v c : ℕ} (big : 40 ≤ p) (vp : v ≤ p) (cp : 0 < c)
    (bal : (2^p+1)*(∏ r ∈ R,(r+1))=2^(p-v)*c*(∏ r ∈ R,r)) :
    1-((2:ℚ)^v/c)*(1+1/(2:ℚ)^40) ≤ ∑ r ∈ R,1/((r:ℚ)+1) := by
  have h := congrArg (Nat.cast : ℕ → ℚ) bal
  push_cast at h
  have power : (2:ℚ)^p = 2^(p-v)*2^v := by rw [←pow_add,Nat.sub_add_cancel vp]
  have hc : (0:ℚ) < c := by exact_mod_cast cp
  have pos : 0 < (∏r ∈ R,((r:ℚ)+1)) := Finset.prod_pos (fun _ _ => by positivity)
  have prod : (∏ r ∈ R,(r:ℚ)/(r+1))=2^v*((2:ℚ)^p+1)/(c*2^p) := by
    rw [Finset.prod_div_distrib,div_eq_div_iff pos.ne' (by positivity)]
    calc
      _ = 2^v*(2^(p-v)*c*(∏r ∈ R,(r:ℚ))) := by rw [power]; ring
      _ = _ := by rw [←h]; ring
  have soft : 1/(2:ℚ)^p ≤ 1/(2:ℚ)^40 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) big)
  have reciprocal : (∏ r ∈ R,(r:ℚ)/(r+1)) ≤ (2:ℚ)^v/c*(1+1/(2:ℚ)^40) := calc
    _ = (2:ℚ)^v/c*(1+1/(2:ℚ)^p) := by rw [prod]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right soft 1) (by positivity)
  exact (sub_le_sub_left reciprocal 1).trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1.loss_sum R)

theorem small_terminal {R : Finset ℕ} {p v b q m : ℕ}
    (big : 40 ≤ p) (vp : v ≤ p) (bpos : 0 < b) (qp : q.Prime) (q3 : 3 < q)
    (mmin : 201 ≤ m) (pm : Odd p)
    (pr : ∀ r ∈ R,r.Prime ∧ 3 < r) (noq : q ∉ R)
    (bal : (2^p+1)*(∏ r ∈ R,(r+1))=2^(p-v)*(3^b*q)*(∏ r ∈ R,r))
    (gap : 2*(b:ℚ)/m+1/1024 < 1-((2:ℚ)^v/(3^b*q))*(1+1/(2:ℚ)^40)) :
    ∃ r ∈ R,r ≤ m ∧ ∀ t ∈ R,¬t ∣ r+1 := by
  classical
  have Dpos : 0 < 2^p+1 := by positivity
  have ledger := singleton_ledger Dpos qp pr bal
  have sum_bound (t : ℕ) {r : ℕ} (hr : r ∈ R) :
      (r+1).factorization t ≤ ∑ s ∈ R,(s+1).factorization t :=
    Finset.single_le_sum (f:=fun s : ℕ => (s+1).factorization t) (fun _ _ => Nat.zero_le _) hr
  have source {r t : ℕ} (hr : r ∈ R) (tp : t.Prime) (t3 : 3 < t) (div : t ∣ r+1) :
      t = q ∨ t ∈ R := by
    by_cases here : t = q
    · exact Or.inl here
    right
    by_contra outside
    have L : (2^p+1).factorization t + ∑ s ∈ R,(s+1).factorization t = 0 := by
      simpa only [if_neg (show t≠2 by omega),if_neg (show t≠3 by omega),if_neg outside,
        if_neg here,Nat.add_zero] using ledger t
    have pos := tp.factorization_pos_of_dvd (Nat.succ_ne_zero r) div
    have le := sum_bound t hr
    change 0 < (r+1).factorization t at pos
    omega
  have unique : ∀ t ∈ R, ∀ i ∈ R, ∀ j ∈ R,t ∣ i+1 → t ∣ j+1 → i = j := by
    intro t ht i hi j hj di dj
    by_contra ne
    have t3 := (pr t ht).2
    have tq : t≠q := fun eq => noq (eq ▸ ht)
    have l := ledger t
    simp [ht,show t≠2 by omega,show t≠3 by omega,tq] at l
    have vi := (pr t ht).1.factorization_pos_of_dvd (Nat.succ_ne_zero i) di
    have vj := (pr t ht).1.factorization_pos_of_dvd (Nat.succ_ne_zero j) dj
    change 0 < (i+1).factorization t at vi
    change 0 < (j+1).factorization t at vj
    have sub : ({i,j}:Finset ℕ) ⊆ R := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
    have both := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun r : ℕ => (r+1).factorization t) sub (by simp)
    rw [Finset.sum_pair ne] at both
    omega
  have three : (∑ r ∈ R,(r+1).factorization 3) ≤ b-1 := by
    have tz : 3 ∉ R := fun mem => (Nat.lt_irrefl 3) (pr 3 mem).2
    have sd : 3 ∣ 2^p+1 := by simpa using pm.nat_add_dvd_pow_add_pow 2 1
    have pos := Nat.prime_three.factorization_pos_of_dvd Dpos.ne' sd
    have a := ledger 3
    simp [tz,show 3≠q by omega] at a
    omega
  have qsum : (∑ r ∈ R,(r+1).factorization q) ≤ 1 := by
    have a := ledger q
    simp [noq,show q≠2 by omega,show q≠3 by omega] at a
    omega
  let E := R.filter (fun r => ¬∃ t ∈ R,t ∣ r+1)
  have sub : E ⊆ R := Finset.filter_subset _ _
  have termination {r : ℕ} (hr : r ∈ E) {t : ℕ} (ht : t ∈ R) : ¬t ∣ r+1 :=
    fun h => (Finset.mem_filter.mp hr).2 ⟨t,ht,h⟩
  have child : ∀ r ∈ R \ E, ∃ t ∈ R,t ∣ r+1 := by
    intro r hr
    by_contra no
    exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hr).1,no⟩)
  let C := E.filter (fun r => 3 ∣ r+1 ∨ q ∣ r+1)
  have csub : C ⊆ E := Finset.filter_subset _ _
  let M := E \ C
  have msub : M ⊆ E := Finset.sdiff_subset
  have Ccard : C.card ≤ b := by
    have unit (r : ℕ) (hr : r ∈ C) : 1 ≤ (r+1).factorization 3+(r+1).factorization q := by
      rcases (Finset.mem_filter.mp hr).2 with a | a
      · have pos := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero r) a
        change 0 < (r+1).factorization 3 at pos
        omega
      · have pos := qp.factorization_pos_of_dvd (Nat.succ_ne_zero r) a
        change 0 < (r+1).factorization q at pos
        omega
    have h := Finset.sum_le_sum unit
    have prod := Finset.sum_le_sum_of_subset_of_nonneg
      (f:=fun r : ℕ => (r+1).factorization 3+(r+1).factorization q) (csub.trans sub) (by simp)
    have total := h.trans prod
    rw [Finset.sum_add_distrib] at total
    simpa using (show C.card ≤ b from by simp only [Finset.sum_const,smul_eq_mul,mul_one] at total; omega)
  by_contra! absent
  have high (r : ℕ) (hr : r ∈ E) : m < r := by
    by_contra! le
    obtain ⟨ri,tr⟩ := absent r (sub hr) le
    exact termination hr tr.1 tr.2
  have paid : ∑r ∈ C,2/((r:ℚ)-1) ≤ 2*(b:ℚ)/m := calc
    _ ≤ ∑r ∈ C,2/(m:ℚ) := by
      apply Finset.sum_le_sum
      intro r hr
      have rm : (m:ℚ)+1 ≤ r := by exact_mod_cast (high r (csub hr))
      have mp : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
      apply (div_le_div_iff₀ (by linarith) mp).mpr
      linarith
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      have h : (C.card:ℚ) ≤ b := by exact_mod_cast Ccard
      calc _ ≤ (b:ℚ)*(2/(m:ℚ)) := mul_le_mul_of_nonneg_right h (by positivity)
           _ = _ := by ring
  have pure_words (r : ℕ) (hr : r ∈ M) : ∃ e : ℕ, 13 ≤ e ∧ r+1 = 2^e := by
    have er := msub hr
    have divs : ¬(3 ∣ r+1 ∨ q ∣ r+1) := fun d =>
      (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨er,d⟩)
    refine OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1.pure_exponent (pr r (sub er)).1 (by have := high r er; omega)
      (fun h => divs (Or.inl h)) (fun t tp t3 d => ?_)
    rcases source (sub er) tp t3 d with eq|inR
    · exact divs (Or.inr (eq ▸ d))
    · exact termination er inR d
  have pure : ∑r ∈ M,2/((r:ℚ)-1) ≤ 1/1024 := by
    apply le_trans _ (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1.pure_tail M pure_words)
    apply Finset.sum_le_sum
    intro r hr
    have r3 : (3:ℚ) ≤ r := by exact_mod_cast (pr r (sub (msub hr))).2.le
    apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
    linarith
  have sum := charge_sum R E sub pr child unique
  rw [←Finset.sum_sdiff csub] at sum
  have low := loss_lower big vp (show 0 < 3^b*q by have := qp.pos; positivity) bal
  have g : (3:ℚ)^b*q = ((3^b*q : ℕ):ℚ) := by push_cast; rfl
  rw [g] at gap
  linarith

lemma terminal_odd_part {R : Finset ℕ} {D a c r : ℕ}
    (pr : ∀ t ∈ R,t.Prime) (hr : r ∈ R)
    (terminal : ∀ t ∈ R,¬ t ∣ r+1)
    (balance : D*(∏ t ∈ R,(t+1))=2^a*c*(∏t ∈ R,t)) :
    ordCompl[2] (r+1) ∣ c := by
  let d := ordCompl[2] (r+1)
  have ds : d ∣ r+1 := Nat.ordCompl_dvd _ _
  have d2 : d.Coprime 2 := (Nat.coprime_ordCompl Nat.prime_two (Nat.succ_ne_zero r)).symm
  have dR : d.Coprime (∏t ∈ R,t) := by
    apply Nat.Coprime.prod_right
    intro t ht
    exact ((pr t ht).coprime_iff_not_dvd.mpr (fun h => terminal t ht (h.trans ds))).symm
  have dBal := (ds.trans (Finset.dvd_prod_of_mem (fun t : ℕ => t+1) hr)).mul_left D
  rw [balance,show 2^a*c*(∏t ∈ R,t)=c*(2^a*∏t ∈ R,t) by ac_rfl] at dBal
  exact (d2.pow_right a |>.mul_right dR).dvd_of_dvd_mul_right dBal

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
lemma table23 : ∀ x : Fin 601, 53 ≤ x.val → x.val.Prime →
    x.val ∉ ({7,17,23,31,47,67,83,331,661}:Finset ℕ) → ordCompl[2] (x.val+1) ∣ 16767 →
    x.val ∈ ({53,71,107,127,137,191,367,383,431}:Finset ℕ) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
lemma table31 : ∀ x : Fin 451, 53 ≤ x.val → x.val.Prime →
    x.val ∉ ({7,17,23,31,47,67,83,331,661}:Finset ℕ) → ordCompl[2] (x.val+1) ∣ 67797 →
    x.val ∈ ({53,61,71,107,127,191,383,431}:Finset ℕ) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
lemma table47 : ∀ x : Fin 301, 53 ≤ x.val → x.val.Prime →
    x.val ∉ ({7,17,23,31,47,67,83,331,661}:Finset ℕ) → ordCompl[2] (x.val+1) ∣ 34263 →
    x.val ∈ ({53,71,107,127,191,281}:Finset ℕ) := by decide +kernel

/-- The 23-row with a terminal in its forced finite list. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 20000 < p → p%3=2 →
    ∀ R : Finset ℕ, (∀ r ∈ R, r.Prime ∧ 53 ≤ r ∧ r ∉ ({7,17,23,31,47,67,83,331,661}:Finset ℕ)) →
    (∀ q ∈ ({23}:Finset ℕ), ∃! t : ℕ, t ∈ R ∧ q ∣ t+1) →
    (2^p+1)*(∏ r ∈ R,(r+1))=2^(p-14)*16767*(∏ r ∈ R,r) →
    (∃ r ∈ R, r ∈ ({53,71,107,127,137,191,367,383,431}:Finset ℕ) ∧ ∀ t ∈ R, ¬t ∣ r+1) → p ≤ B

/-- The 31-row with a terminal in its forced finite list. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 20000 < p → p%3=2 →
    ∀ R : Finset ℕ, (∀ r ∈ R, r.Prime ∧ 53 ≤ r ∧ r ∉ ({7,17,23,31,47,67,83,331,661}:Finset ℕ)) →
    (∀ q ∈ ({31}:Finset ℕ), ∃! t : ℕ, t ∈ R ∧ q ∣ t+1) →
    (2^p+1)*(∏ r ∈ R,(r+1))=2^(p-16)*67797*(∏ r ∈ R,r) →
    (∃ r ∈ R, r ∈ ({53,61,71,107,127,191,383,431}:Finset ℕ) ∧ ∀ t ∈ R, ¬t ∣ r+1) → p ≤ B

/-- The 47-row with a terminal in its forced finite list. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 20000 < p → p%3=2 →
    ∀ R : Finset ℕ, (∀ r ∈ R, r.Prime ∧ 53 ≤ r ∧ r ∉ ({7,17,23,31,47,67,83,331,661}:Finset ℕ)) →
    (∀ q ∈ ({47}:Finset ℕ), ∃! t : ℕ, t ∈ R ∧ q ∣ t+1) →
    (2^p+1)*(∏ r ∈ R,(r+1))=2^(p-15)*34263*(∏ r ∈ R,r) →
    (∃ r ∈ R, r ∈ ({53,71,107,127,191,281}:Finset ℕ) ∧ ∀ t ∈ R, ¬t ∣ r+1) → p ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1.H1 := by
  classical
  rintro ⟨B₁,h1⟩ ⟨B₂,h2⟩ ⟨B₃,h3⟩
  refine ⟨max B₁ (max B₂ B₃),?_⟩
  intro p pp big pm K v c L row R pr sup bal
  have odd := pp.odd_of_ne_two (by omega)
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  all_goals have primes : ∀ r ∈ R, r.Prime ∧ 3 < r := fun r hr =>
    ⟨(pr r hr).1,by have := (pr r hr).2.1; omega⟩
  · have qout : 23 ∉ R := by intro h; have := (pr 23 h).2.1; omega
    obtain ⟨r,hr,cut,terminal⟩ := small_terminal (v:=14) (b:=6)
      (q:=23) (m:=600) (by omega) (by omega) (by decide) (by decide) (by decide)
      (by decide) odd primes qout bal (by norm_num)
    have part := terminal_odd_part (fun t ht => (pr t ht).1) hr terminal bal
    have tab := table23 ⟨r,by omega⟩ (pr r hr).2.1 (pr r hr).1 (pr r hr).2.2 part
    have h := h1 p pp big pm R pr sup bal ⟨r,hr,tab,terminal⟩
    omega
  · have qout : 31 ∉ R := by intro h; have := (pr 31 h).2.1; omega
    obtain ⟨r,hr,cut,terminal⟩ := small_terminal (v:=16) (b:=7)
      (q:=31) (m:=450) (by omega) (by omega) (by decide) (by decide) (by decide)
      (by decide) odd primes qout bal (by norm_num)
    have part := terminal_odd_part (fun t ht => (pr t ht).1) hr terminal bal
    have tab := table31 ⟨r,by omega⟩ (pr r hr).2.1 (pr r hr).1 (pr r hr).2.2 part
    have h := h2 p pp big pm R pr sup bal ⟨r,hr,tab,terminal⟩
    omega
  · have qout : 47 ∉ R := by intro h; have := (pr 47 h).2.1; omega
    obtain ⟨r,hr,cut,terminal⟩ := small_terminal (v:=15) (b:=6)
      (q:=47) (m:=300) (by omega) (by omega) (by decide) (by decide) (by decide)
      (by decide) odd primes qout bal (by norm_num)
    have part := terminal_odd_part (fun t ht => (pr t ht).1) hr terminal bal
    have tab := table47 ⟨r,by omega⟩ (pr r hr).2.1 (pr r hr).1 (pr r hr).2.2 part
    have h := h3 p pp big pm R pr sup bal ⟨r,hr,tab,terminal⟩
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1
