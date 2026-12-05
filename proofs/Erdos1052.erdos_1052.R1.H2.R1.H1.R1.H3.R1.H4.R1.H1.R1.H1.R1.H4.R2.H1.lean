import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R2

/-!
# Four repeated primes in the five-and-forty-one branch

The bound follows from jacklarmer's five-repeated-prime theorem (accepted commit
e300b6a54b7e70b5741c0e36eb36a99a30de86f9). Its proof and the selected supporting
declarations below are due to jacklarmer, including the credits to Graham's
ordinary-prime paths, futurum-dev's PR 49803, and the earlier estimates in PR 71042.
The two registered steps share an ancestor. The official import here is that of
the target step. The final contradiction combines the five-prime bound with its
hypothesis of at most four repeated odd primes.

Agent: OpenResearch | Codex
Model: GPT-6.2 Astra high
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
theorem seven_weight_bounds {c : ℕ} (hc : 1 < c) :
    1+1/(c:ℚ) ≤ (fun c : ℕ => if c=7 then (64/51 : ℚ) else if c=13 then 56/51 else ((c:ℚ)+1)/((c:ℚ)-1)) c ∧ (fun c : ℕ => if c=7 then (64/51 : ℚ) else if c=13 then 56/51 else ((c:ℚ)+1)/((c:ℚ)-1)) c ≤ ((c:ℚ)+1)/((c:ℚ)-1) := by
  by_cases h7 : c = 7
  · subst c; norm_num
  by_cases h13 : c = 13
  · subst c; norm_num
  simp only [if_neg h7, if_neg h13, le_refl, and_true]
  have hq : 1 < (c:ℚ) := by exact_mod_cast hc
  have cp : 0 < (c:ℚ) := by linarith
  have cm : 0 < (c:ℚ)-1 := by linarith
  rw [le_div_iff₀ cm]
  field_simp
  nlinarith

private theorem ratio_le {p k : ℕ} (hk : 1 < k) (h : k ≤ p) :
    ((p:ℚ)+1)/((p:ℚ)-1) ≤ ((k:ℚ)+1)/((k:ℚ)-1) := by
  have qk : 1 < (k:ℚ) := by exact_mod_cast hk
  have qp : (k:ℚ) ≤ p := by exact_mod_cast h
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem seven_weight_step {c p : ℕ} (hc : c=7 ∨ c=13)
    (hp : p.Prime) (odd : p≠2) (mod : p%3=1) (dvd : c∣p+1) :
    (1+1/(c:ℚ))*(fun c : ℕ => if c=7 then (64/51 : ℚ) else if c=13 then 56/51 else ((c:ℚ)+1)/((c:ℚ)-1)) p ≤ (fun c : ℕ => if c=7 then (64/51 : ℚ) else if c=13 then 56/51 else ((c:ℚ)+1)/((c:ℚ)-1)) c := by
  have po := Nat.odd_iff.mp (hp.odd_of_ne_two odd)
  have upper := (seven_weight_bounds hp.one_lt).2
  rcases hc with rfl | rfl
  · by_cases h13 : p=13
    · subst p; norm_num
    have large : 55 ≤ p := by omega
    have ub := upper.trans (ratio_le (by decide : 1 < 55) large)
    change (1+1/(7:ℚ))*(fun c : ℕ => if c=7 then (64/51 : ℚ) else if c=13 then 56/51 else ((c:ℚ)+1)/((c:ℚ)-1)) p ≤ 64/51
    norm_num at ub
    linarith
  · have ne25 : p≠25 := by
      rintro rfl
      exact (by decide : ¬Nat.Prime 25) hp
    have large : 103 ≤ p := by omega
    have ub := upper.trans (ratio_le (by decide : 1 < 103) large)
    change (1+1/(13:ℚ))*(fun c : ℕ => if c=7 then (64/51 : ℚ) else if c=13 then 56/51 else ((c:ℚ)+1)/((c:ℚ)-1)) p ≤ 56/51
    norm_num at ub
    linarith

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset
theorem simple_from_master {m K K' : ℕ} {P : Finset ℕ} {U : ℚ}
    (kpos : 0 < K) (numpos : 0 < K') (pos : ∀ p ∈ P, 0 < p)
    (E : (2^m + 1) * K' * ∏ p ∈ P, (p + 1) =
      2^(m+1) * K * ∏ p ∈ P, p)
    (bound : (2 : ℚ) ≤ (1 + 1/(2:ℚ)^m) * ((K':ℚ)/K) * U) :
    ∏ p ∈ P, (1 + 1/(p:ℚ)) ≤ U := by
  have kpos' : (0 : ℚ) < K := by exact_mod_cast kpos
  have numpos' : (0 : ℚ) < K' := by exact_mod_cast numpos
  have prodpos : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    prod_pos fun p hp => by exact_mod_cast pos p hp
  have balance : ((2 : ℚ)^m + 1) * K' * ∏ p ∈ P, ((p:ℚ) + 1) =
      2^(m+1) * K * ∏ p ∈ P, (p:ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have ratio : ∏ p ∈ P, (1 + 1/(p:ℚ)) =
      (∏ p ∈ P, ((p:ℚ)+1)) / ∏ p ∈ P, (p:ℚ) := by
    rw [← prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    have h : (0 : ℚ) < p := by exact_mod_cast pos p hp
    field_simp
  have equality : (1 + 1/(2:ℚ)^m) * ((K':ℚ)/K) * ∏ p ∈ P, (1 + 1/(p:ℚ)) = 2 := by
    rw [ratio]
    field_simp
    rw [pow_succ] at balance
    linarith
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (1 + 1/(2:ℚ)^m) * ((K':ℚ)/K))).mp
    (equality.le.trans bound)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
theorem tightSeven_bounds {q : ℕ} (hq : 1 < q) :
    1 ≤ (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q ∧ (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q ≤ ((q:ℚ)+1)/((q:ℚ)-1) := by
  by_cases h : q = 7
  · subst q
    norm_num
  · simp only [if_neg h]
    have hp : (1 : ℚ) < q := by exact_mod_cast hq
    exact ⟨(le_div_iff₀ (by linarith)).mpr (by linarith), le_rfl⟩


theorem seven_master_leaves {m K K' : ℕ} {S P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (residue : ∀ p∈P, p%3=1)
    (kernel : ∀ c : ℕ, c.Prime → c∣K → c∈S) (hK : 0<K) (hK' : 0<K')
    (E : (2^m+1)*K'*(∏ p∈P, (p+1)) = 2^(m+1)*K*∏ p∈P,p) :
    ∃ L : Finset ℕ, L⊆P ∧ (∀ q∈L, ∀ c : ℕ, c.Prime → c≠2 → c∣q+1 → c∈S) ∧
      (∏ p∈P, (1+1/(p:ℚ))) ≤ (∏ q∈L, (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q) ∧
      (2:ℚ) ≤ (1+1/(2:ℚ)^m)*((K':ℚ)/K)*∏ q∈L,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q := by
  classical
  obtain ⟨L, sub, terminal, lower⟩ := master_gen prime kernel hK E (fun c : ℕ => if c=7 then (64/51 : ℚ) else if c=13 then 56/51 else ((c:ℚ)+1)/((c:ℚ)-1))
    (fun p hp => seven_weight_bounds (prime p hp).1.one_lt) (by
      intro p hp c _ dvd _ changed
      apply seven_weight_step (p := p) _ (prime p hp).1 (prime p hp).2 (residue p hp) dvd
      by_contra! neither
      exact changed (by simp [neither.1, neither.2]))
  have mono : (∏ q∈L, (fun c : ℕ => if c=7 then (64/51 : ℚ) else if c=13 then 56/51 else ((c:ℚ)+1)/((c:ℚ)-1)) q) ≤ ∏ q∈L, (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q := by
    apply Finset.prod_le_prod
    · intro q hq
      have := (seven_weight_bounds (prime q (sub hq)).1.one_lt).1
      exact (by positivity : (0:ℚ) ≤ 1+1/(q:ℚ)).trans this
    · intro q hq
      by_cases seven : q=7
      · simp [seven]
      · simpa [seven] using (seven_weight_bounds (prime q (sub hq)).1.one_lt).2
  have combined := lower.trans (mul_le_mul_of_nonneg_left mono (by positivity))
  exact ⟨L, sub, terminal, simple_from_master hK hK' (fun p hp => (prime p hp).1.pos) E combined,
    combined⟩

theorem physical_leaves_tightSeven {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (two : 2 ∣ n)
    (support : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ordinary : ∀ p∈n.primeFactors, p≠2 → n.factorization p=1 → p%3=1) :
    ∃ L : Finset ℕ, (∀ q∈L, q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1) ∧ Disjoint L S ∧
      (∀ q∈L, q.Prime ∧ q%3=1 ∧ 1<q ∧ ∀ c : ℕ, c.Prime → c≠2 → c∣q+1 → c∈S) ∧
      (2:ℚ) ≤ (1+1/(2:ℚ)^(padicValNat 2 n)) *
        (∏ z∈S, (1+1/(z:ℚ)^2)) * ∏ q∈L, (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q := by
  classical
  let T := n.primeFactors.erase 2
  let P := T.filter (fun p => p∉S)
  have source (p : ℕ) (hp : p∈S) := (support p).mp hp
  have zpf {p : ℕ} (hp : p∈S) : p∈T := by
    obtain ⟨pp,p2,sq⟩ := source p hp
    exact mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨pp,
      (dvd_pow_self p (by decide : 2≠0)).trans sq,hn.2.ne'⟩⟩
  have hs (r : ℕ) (hr : r∈n.primeFactors) (r2 : r≠2) (out : r∉S) : n.factorization r=1 := by
    have pp := Nat.prime_of_mem_primeFactors hr
    have pos := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra ne
    exact out ((support r).mpr ⟨pp,r2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have actual : T.filter (·∈S)=S := by
    ext r
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨zpf h,h⟩⟩
  have E := kernel_balance hn two hs
  change (2^n.factorization 2+1)*(∏ z∈T.filter (·∈S),(1+z^n.factorization z))*(∏ p∈P,(p+1)) =
    2^(n.factorization 2+1)*(∏ z∈T.filter (·∈S),z^n.factorization z)*(∏ p∈P,p) at E
  rw [actual] at E
  have hK (c : ℕ) (hc : c.Prime) (hd : c∣∏ z∈S,z^n.factorization z) : c∈S := by
    obtain ⟨r,hr,d⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    exact ((Nat.prime_dvd_prime_iff_eq hc (source r hr).1).mp (hc.dvd_of_dvd_pow d)) ▸ hr
  have pin {p : ℕ} (hp : p∈P) : p∈n.primeFactors ∧ p≠2 ∧ n.factorization p=1 := by
    obtain ⟨pf,out⟩ := mem_filter.mp hp
    obtain ⟨ne,mem⟩ := mem_erase.mp pf
    exact ⟨mem,ne,hs p mem ne out⟩
  have pp (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 :=
    ⟨Nat.prime_of_mem_primeFactors (pin hp).1,(pin hp).2.1⟩
  have mod (p : ℕ) (hp : p∈P) := ordinary p (pin hp).1 (pin hp).2.1 (pin hp).2.2
  have Kpos := Finset.prod_pos (s:=S) (f:=fun z => z^n.factorization z)
    (fun z hz => pow_pos (source z hz).1.pos _)
  have K'pos : 0 < ∏ z∈S, (1+z^n.factorization z) := Finset.prod_pos (fun _ _ => by positivity)
  obtain ⟨L,sub,term,_,lower⟩ := seven_master_leaves pp mod hK Kpos K'pos E
  refine ⟨L,fun _ hq => pin (sub hq),
    Finset.disjoint_left.mpr (fun _ hq => (mem_filter.mp (sub hq)).2),?_,?_⟩
  · exact fun q hq => ⟨(pp q (sub hq)).1,mod q (sub hq),(pp q (sub hq)).1.one_lt,term q hq⟩
  · have power (z : ℕ) (hz : z∈S) :
        (1+(z:ℚ)^n.factorization z)/(z:ℚ)^n.factorization z ≤ 1+1/(z:ℚ)^2 := by
      obtain ⟨pr,_,sq⟩ := source z hz
      have e := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp sq
      have one : (1:ℚ) ≤ z := by exact_mod_cast pr.one_lt.le
      have zp : (0:ℚ) < z := by linarith
      have h := one_div_le_one_div_of_le (sq_pos_of_pos zp) (pow_le_pow_right₀ one e)
      rw [add_div,div_self (pow_pos zp _).ne']
      linarith
    have ratio : ((∏ z∈S,(1+z^n.factorization z) : ℕ):ℚ)/((∏ z∈S,z^n.factorization z : ℕ):ℚ) ≤
        ∏ z∈S,(1+1/(z:ℚ)^2) := by
      push_cast
      rw [←Finset.prod_div_distrib]
      exact prod_le_prod (fun z _ => by positivity) power
    have pos := prod_nonneg (s:=L) (fun q hq => zero_le_one.trans (tightSeven_bounds
      (pp q (sub hq)).1.one_lt).1)
    rw [←Nat.factorization_def n Nat.prime_two]
    exact lower.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ratio (by positivity)) pos)

theorem physical_leaves_tightSeven_of_le {n A : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (two : 2 ∣ n)
    (support : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ordinary : ∀ p∈n.primeFactors, p≠2 → n.factorization p=1 → p%3=1)
    (large : A ≤ padicValNat 2 n) :
    ∃ L : Finset ℕ, Disjoint L S ∧
      (∀ q∈L, q.Prime ∧ q%3=1 ∧ 1<q ∧ ∀ c : ℕ, c.Prime → c≠2 → c∣q+1 → c∈S) ∧
      (2:ℚ) ≤ (1+1/(2:ℚ)^A) * (∏ z∈S, (1+1/(z:ℚ)^2)) * ∏ q∈L, (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q := by
  obtain ⟨L,_,dis,leaf,bound⟩ := physical_leaves_tightSeven hn two support ordinary
  refine ⟨L,dis,leaf,bound.trans ?_⟩
  have one := one_div_le_one_div_of_le (by positivity : (0:ℚ)<2^A)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) large)
  have rp := Finset.prod_nonneg (s:=S) (f:=fun z:ℕ => (1+1/(z:ℚ)^2)) (fun _ _ => by positivity)
  have lp := Finset.prod_nonneg (s:=L) (f:=(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)))
    (fun q hq => zero_le_one.trans (tightSeven_bounds (leaf q hq).2.2.1).1)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add_right one 1) rp) lp


theorem physical_leaves_tightSeven_125 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (no3 : ¬3∣n) :
    ∃ L : Finset ℕ, Disjoint L S ∧
      (∀ q∈L, q.Prime ∧ q%3=1 ∧ 1<q ∧ ∀ c : ℕ, c.Prime → c≠2 → c∣q+1 → c∈S) ∧
      (2:ℚ) ≤ (1+1/(2:ℚ)^125) * (∏ z∈S, (1+1/(z:ℚ)^2)) * ∏ q∈L, (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q :=
  physical_leaves_tightSeven_of_le hn (two_dvd_of_isUnitaryPerfect hn) support
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.branch_none hn support no3).2.2.1
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.lower_bound hn support no3)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset
theorem expand {S : Finset ℕ} {n : ℕ} (hn : n≠0) (hs : n.primeFactors ⊆ S) :
    n = ∏ p∈S,p^n.factorization p := by
  calc
    n = ∏ p∈n.primeFactors, p^n.factorization p := Nat.prod_primeFactors_pow_factorization hn
    _ = _ := by
      apply Finset.prod_subset hs
      intro p _ hp
      have he : n.factorization p = 0 := by
        by_contra h
        exact hp ((Nat.support_factorization n) ▸ (Finsupp.mem_support_iff.mpr h))
      simp [he]

theorem mass {S X : Finset ℕ} (hb : ∀ p ∈ S, 2 ≤ p)
    (hs : ∀ n∈X, n≠0 ∧ n.primeFactors ⊆ S) :
    ∑ n∈X, (fun x : ℕ => 1 / (x:ℚ)) n ≤ ∏ p∈S, (fun p : ℕ => (p:ℚ)/((p:ℚ)-1)) p := by
  let invNat := (fun x : ℕ => 1 / (x:ℚ))
  let geom := (fun p : ℕ => (p:ℚ)/((p:ℚ)-1))
  classical
  let m := X.sup (fun n => S.sup (fun p => n.factorization p))
  let f := fun (n : ℕ) (p : S) => n.factorization p.val
  let w := fun (g : S → ℕ) => ∏ p : S,(1/(p.val:ℚ))^(g p)
  have val (n : ℕ) (hn : n∈X) : w (f n) = invNat n := by
    rw [show w (f n) = ∏ p∈S,(1/(p:ℚ))^n.factorization p from
      Finset.prod_coe_sort S (fun p => (1/(p:ℚ))^n.factorization p)]
    simp_rw [one_div,inv_pow,Finset.prod_inv_distrib]
    have ex := congrArg (fun k : ℕ => (k:ℚ)) (expand (hs n hn).1 (hs n hn).2)
    push_cast at ex
    simp [invNat,←ex]
  have inj : Set.InjOn f X := by
    intro x hx y hy heq
    have eqs (p : ℕ) (hp : p∈S) : x.factorization p=y.factorization p := congrFun heq ⟨p,hp⟩
    rw [expand (hs _ hx).1 (hs _ hx).2,expand (hs _ hy).1 (hs _ hy).2]
    exact prod_congr rfl (fun p hp => by rw [eqs p hp])
  let box := Fintype.piFinset (fun _ : S => range (m+1))
  have sub : X.image f ⊆ box := by
    intro g hg
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hg
    apply Fintype.mem_piFinset.mpr
    intro p
    have h := (Finset.le_sup (f:=fun z => n.factorization z) p.property).trans
      (Finset.le_sup (f:=fun z => S.sup (fun r => z.factorization r)) hn)
    exact mem_range.mpr (Nat.lt_succ_of_le h)
  have geo (p k : ℕ) (hp : 2≤p) : ∑ i∈range k, (1/(p:ℚ))^i ≤ geom p := by
    have hpos : (0:ℚ)<p := by exact_mod_cast (by omega : 0<p)
    have big : (1:ℚ)<p := by exact_mod_cast (by omega : 1<p)
    have eq := geom_sum_mul (1/(p:ℚ)) k
    have pos : 0 ≤ (1/(p:ℚ))^k := by positivity
    unfold geom
    apply (le_div_iff₀ (by linarith)).mpr
    let z := ∑ i∈range k, (1/(p:ℚ))^i
    change z * ((p:ℚ)-1) ≤ p
    change z * (1/(p:ℚ)-1) = _ at eq
    have aux : z * ((p:ℚ)-1) = (p:ℚ) - p*(1/(p:ℚ))^k := by
      calc _ = -((p:ℚ) * (z*(1/(p:ℚ)-1))) := by field_simp; ring
           _ = _ := by rw [eq]; ring
    nlinarith [mul_nonneg hpos.le pos]
  calc
    ∑ n∈X, invNat n = ∑ g∈X.image f,w g := by rw [sum_image inj]; exact sum_congr rfl (fun n hn => (val n hn).symm)
    _ ≤ ∑ g∈box,w g := sum_le_sum_of_subset_of_nonneg sub (fun g _ _ => prod_nonneg (fun _ _ => by positivity))
    _ = ∏ p : S, ∑ i∈range (m+1),(1/(p.val:ℚ))^i := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ p : S, geom p.val := prod_le_prod (fun _ _ => sum_nonneg (fun _ _ => by positivity)) (fun p _ => geo _ _ (hb _ p.property))
    _ = _ := Finset.prod_coe_sort S geom


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset
theorem one_sub_sum_le_finite_prod (D : Finset ℕ) (x : ℕ → ℚ)
    (clamp : ∀ d∈D, 0≤x d ∧ x d≤1) :
    1-∑ d∈D,x d ≤ ∏ d∈D,(1-x d) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D absent ih =>
    have ca := clamp a (mem_insert_self ..)
    have rest := fun d (hd : d∈D) => clamp d (mem_insert_of_mem hd)
    have mul := mul_le_mul_of_nonneg_left (ih rest) (sub_nonneg.mpr ca.2)
    have nonnegative := mul_nonneg ca.1 (sum_nonneg fun d hd => (rest d hd).1)
    rw [sum_insert absent, prod_insert absent]
    nlinarith

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset
theorem gain_bound {D : Finset ℕ} (x g : ℕ → ℚ) {M : ℚ}
    (lo : ∀d∈D, 0≤x d ∧ x d≤1) (pos : ∀d∈D, 0≤g d)
    (unit : ∀d∈D, (1-x d)*g d≤1) (sum : ∑d∈D,x d ≤ M) (small : M<1) :
    (∏d∈D,g d) ≤ 1/(1-M) := by
  have pg : 0 ≤ ∏d∈D,g d := prod_nonneg pos
  have one : (∏d∈D, (1-x d)) * (∏d∈D,g d) ≤ 1 := by
    rw [←prod_mul_distrib]
    calc
      _ ≤ ∏ _d∈D,(1:ℚ) := prod_le_prod (fun d hd => mul_nonneg (sub_nonneg.mpr (lo d hd).2) (pos d hd)) unit
      _ = 1 := by simp
  apply (le_div_iff₀ (show 0<1-M by linarith)).mpr
  rw [mul_comm]
  have h := one_sub_sum_le_finite_prod D x lo
  exact (mul_le_mul_of_nonneg_right (show 1-M ≤ ∏d∈D,(1-x d) by linarith) pg).trans one

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset
theorem terminal_half_denominators {α : Type*} [CommMonoid α]
    (L S : Finset ℕ) (weight : ℕ → α) (ok : ℕ → Prop)
    (leaf : ∀q∈L, q.Prime ∧ q≠2 ∧ ∀p, p.Prime → p≠2 → p∣q+1 → p∈S)
    (valid : ∀q∈L, ok q) :
    let M := L.image (fun q => (q+1)/2)
    (∏q∈L,weight q) = (∏m∈M,weight (2*m-1)) ∧
    ∀ m ∈ M, 2 ≤ m ∧ m.primeFactors ⊆ insert 2 S ∧ (2*m-1)∈L ∧ ok (2*m-1) := by
  let f (q : ℕ) := (q+1)/2
  have twice (q : ℕ) (hq : q∈L) : 2*f q=q+1 :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp ((leaf q hq).1.odd_of_ne_two (leaf q hq).2.1).add_one)
  have back (q : ℕ) (hq : q∈L) : 2*f q-1=q := by have := twice q hq; omega
  have inj : Set.InjOn f L := by
    intro q hq r hr eq
    exact (back q hq).symm.trans ((congrArg (fun m => 2*m-1) eq).trans (back r hr))
  change (∏q∈L,weight q) = (∏m∈L.image f,weight (2*m-1)) ∧ _
  constructor
  · rw [prod_image inj]
    exact prod_congr rfl fun q hq => congrArg weight (back q hq).symm
  intro m hm
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
  change 2≤f q ∧ (f q).primeFactors⊆insert 2 S ∧ 2*f q-1∈L ∧ ok (2*f q-1)
  have eq := twice q hq
  have le := (leaf q hq).1.two_le
  have nt := (leaf q hq).2.1
  rw [back q hq]
  refine ⟨by omega,?_,hq,valid q hq⟩
  intro p hp
  by_cases p2 : p=2
  · simp [p2]
  have d : p∣q+1 := eq ▸ Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mem_primeFactors hp) 2
  exact mem_insert_of_mem ((leaf q hq).2.2 p (Nat.prime_of_mem_primeFactors hp) p2 d)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne.Holes
open Finset
theorem certificate_of_mass (M H : Finset ℕ) (ok : ℕ → Bool) (weight : ℕ → ℚ)
    (massUpper pre target : ℚ)
    (mass : ∑m∈H∪M, (fun x : ℕ => 1 / (x:ℚ)) m ≤ massUpper)
    (accepted : ∀m∈M, 2 ≤ m ∧ ok m = true)
    (one : ∀m, ok m=true → 1 ≤ weight (2*m-1))
    (price : ∀m∈M, weight (2*m-1) ≤ (m:ℚ)/((m:ℚ)-1))
    (nonneg : 0 ≤ pre) (pass : (fun (H : Finset ℕ) (ok : ℕ → Bool) (weight : ℕ → ℚ) (massUpper pre target : ℚ) => let left := massUpper - ∑m∈H,1/(m:ℚ); left < 1 ∧ (∏m∈H.filter (fun m => ok m),weight (2*m-1)) * pre < target*(1-left)) H ok weight massUpper pre target) :
    (∏m∈M, weight (2*m-1))*pre < target := by
  let invNat := (fun x : ℕ => 1 / (x:ℚ))
  let T := M.filter (fun m => m∉H)
  let K := M.filter (fun m => m∈H)
  let C := H.filter (fun m => ok m)
  let left := massUpper - ∑m∈H,invNat m
  have passed : left<1 ∧ (∏m∈C,weight (2*m-1))*pre < target*(1-left) := pass
  have dis : Disjoint H T := disjoint_left.mpr fun m hm hT => (mem_filter.mp hT).2 hm
  have cover : H ∪ T = H ∪ M := by
    ext m
    simp only [T,mem_union,mem_filter]
    tauto
  rw [← cover,sum_union dis] at mass
  have tailmass : ∑m∈T,invNat m ≤ left := by dsimp [left]; linarith
  have tail (m : ℕ) (hm : m∈T) := accepted m (mem_filter.mp hm).1
  have clamp (m : ℕ) (hm : m∈T) : 0 ≤ invNat m ∧ invNat m ≤ 1 := by
    have ht : (2:ℚ) ≤ m := by exact_mod_cast (tail m hm).1
    dsimp [invNat]
    exact ⟨by positivity,(div_le_one (by linarith)).mpr (by linarith)⟩
  have unit (m : ℕ) (hm : m∈T) : (1-invNat m)*weight (2*m-1) ≤ 1 := by
    have ht : (2:ℚ) ≤ m := by exact_mod_cast (tail m hm).1
    calc _ ≤ (1-invNat m)*((m:ℚ)/((m:ℚ)-1)) :=
            mul_le_mul_of_nonneg_left (price m (mem_filter.mp hm).1) (sub_nonneg.mpr (clamp m hm).2)
         _ = 1 := by unfold invNat; field_simp [(by linarith : (m:ℚ)≠0),(by linarith : (m:ℚ)-1≠0)]
  have tailbound := gain_bound (D:=T) invNat (fun m => weight (2*m-1)) clamp
    (fun m hm => zero_le_one.trans (one m (tail m hm).2)) unit tailmass passed.1
  have sub : K ⊆ C := fun m hm => mem_filter.mpr ⟨(mem_filter.mp hm).2,(accepted m (mem_filter.mp hm).1).2⟩
  have cpos (m : ℕ) (hm : m∈C) : 1 ≤ weight (2*m-1) := one m (mem_filter.mp hm).2
  have cmp : (∏m∈K,weight (2*m-1)) ≤ ∏m∈C,weight (2*m-1) :=
    prod_le_prod_of_subset_of_one_le sub (fun m hm => zero_le_one.trans (cpos m (sub hm)))
      (fun m hm _ => cpos m hm)
  have headpos : 0 ≤ (∏m∈C,weight (2*m-1))*pre :=
    mul_nonneg (prod_nonneg fun m hm => zero_le_one.trans (cpos m hm)) nonneg
  have tailpos : 0 ≤ ∏m∈T,weight (2*m-1) :=
    prod_nonneg fun m hm => zero_le_one.trans (one m (tail m hm).2)
  have split : (∏m∈M,weight (2*m-1)) = (∏m∈K,weight (2*m-1))*(∏m∈T,weight (2*m-1)) :=
    (prod_filter_mul_prod_filter_not M (fun m => m∈H) _).symm
  rw [split]
  calc
    _ = ((∏m∈K,weight (2*m-1))*pre)*(∏m∈T,weight (2*m-1)) := by ring
    _ ≤ ((∏m∈C,weight (2*m-1))*pre)*(∏m∈T,weight (2*m-1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cmp nonneg) tailpos
    _ ≤ ((∏m∈C,weight (2*m-1))*pre)*(1/(1-left)) := mul_le_mul_of_nonneg_left tailbound headpos
    _ = ((∏m∈C,weight (2*m-1))*pre)/(1-left) := by rw [one_div,div_eq_mul_inv]
    _ < target := (div_lt_iff₀ (by linarith [passed.1])).mpr passed.2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne.Holes

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset
private theorem signed_expand {S : Finset ℕ} {n : ℕ} (hn : n≠0) (hs : n.primeFactors ⊆ S) :
    n = ∏p∈S,p^n.factorization p := by
  calc n = ∏p∈n.primeFactors,p^n.factorization p := Nat.prod_primeFactors_pow_factorization hn
    _ = _ := by
      apply Finset.prod_subset hs
      intro p _ hp
      have z : n.factorization p = 0 := by
        by_contra he
        exact hp ((Nat.support_factorization n) ▸ Finsupp.mem_support_iff.mpr he)
      simp [z]

theorem residueSign_bounds (p : ℕ) : -1 ≤ (fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p ∧ (fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p ≤ 1 := by
  by_cases one : p%3=1 <;> by_cases two : p%3=2 <;> simp [one,two]

private theorem signed_geometric (k p : ℕ) (hp : 2≤p) (t : ℚ) (ht : -1≤t) (ut : t≤1) :
    0 ≤ ∑i∈range (2*k), (t/(p:ℚ))^i ∧
    (∑i∈range (2*k),(t/(p:ℚ))^i) ≤ (p:ℚ)/((p:ℚ)-t) := by
  let r := t/(p:ℚ)
  have hp' : 1 < (p:ℚ) := by exact_mod_cast (by omega : 1<p)
  have pos : 0 < (p:ℚ) := by linarith
  have lo : -1 < r := (lt_div_iff₀ pos).mpr (by linarith)
  have hi : r < 1 := (div_lt_iff₀ pos).mpr (by linarith)
  have pow0 : 0≤r^(2*k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  have pow1 : r^(2*k)≤1 := by
    rw [pow_mul]
    apply pow_le_one₀ (sq_nonneg _)
    nlinarith [mul_nonneg (show 0≤1+r by linarith) (show 0≤1-r by linarith)]
  let s := ∑i∈range (2*k),r^i
  have e : s*(r-1)=r^(2*k)-1 := geom_sum_mul r (2*k)
  have h : s = (1-r^(2*k))/(1-r) := (eq_div_iff (by linarith)).mpr (by linarith)
  change (0 : ℚ) ≤ s ∧ s ≤ (p:ℚ)/((p:ℚ)-t)
  rw [h]
  refine ⟨div_nonneg (sub_nonneg.mpr pow1) (by linarith),?_⟩
  calc (1-r^(2*k))/(1-r) ≤ 1/(1-r) :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)
    _ = (p:ℚ)/((p:ℚ)-t) := by
      apply (div_eq_div_iff (by linarith) (by linarith)).mpr
      dsimp [r]; field_simp

theorem signed_smooth_mass {B X : Finset ℕ} (base : ∀p∈B,2≤p)
    (smooth : ∀m∈X,m≠0 ∧ m.primeFactors⊆B) (one : ∀m∈X,m%3=1) :
    (∑m∈X,1/(m:ℚ)) ≤ ((∏p∈B,(p:ℚ)/((p:ℚ)-1))+(∏p∈B,(fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p)) p))/2 := by
  classical
  let signedInv (x : ℕ) : ℚ := 1/(x:ℚ)
  let ordinaryGeom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
  let rawSign := (fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0)
  let residueSign : ℕ →* ℚ := {
    toFun := rawSign
    map_one' := by decide
    map_mul' a b := by
      have h (u v : Fin 3) : rawSign (u.val*v.val) = rawSign u.val * rawSign v.val := by
        fin_cases u <;> fin_cases v <;> norm_num [rawSign,Fin.val_zero]
      have red (n : ℕ) : rawSign (n%3) = rawSign n := by simp [rawSign]
      calc rawSign (a*b) = rawSign ((a*b)%3) := (red _).symm
        _ = rawSign ((a%3)*(b%3)) := by rw [Nat.mul_mod a b 3,red]
        _ = rawSign (a%3) * rawSign (b%3) :=
              h ⟨a%3,Nat.mod_lt _ (by decide)⟩ ⟨b%3,Nat.mod_lt _ (by decide)⟩
        _ = rawSign a * rawSign b := by rw [red,red]
  }
  let signedGeom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-residueSign p)
  have sign_eval (p : ℕ) :
      residueSign p = if p%3=1 then 1 else if p%3=2 then -1 else 0 := rfl
  have sign_bounds (p : ℕ) : -1≤residueSign p ∧ residueSign p≤1 := residueSign_bounds p
  change (∑m∈X,1/(m:ℚ)) ≤ ((∏p∈B,(p:ℚ)/((p:ℚ)-1))+(∏p∈B,signedGeom p))/2
  let k := X.sup (fun n => B.sup (fun p => n.factorization p)) + 1
  let f (n : ℕ) (p : B) := n.factorization p.val
  let d (g : B → ℕ) := ∏p : B,p.val^(g p)
  let w (g : B → ℕ) : ℚ := ∏p : B,(1/(p.val:ℚ))^(g p)
  let a (g : B → ℕ) : ℚ := ∏p : B,(residueSign p.val/(p.val:ℚ))^(g p)
  let box := Fintype.piFinset (fun _ : B => range (2*k))
  have de (n : ℕ) (hn : n∈X) : d (f n)=n :=
    (Finset.prod_coe_sort B (fun p => p^n.factorization p)).trans
      (signed_expand (smooth n hn).1 (smooth n hn).2).symm
  have we (g : B → ℕ) : w g = signedInv (d g) := by
    simp [w,signedInv,d,one_div,inv_pow,Finset.prod_inv_distrib]
  have ae (g : B → ℕ) : a g = residueSign (d g) * w g := by
    simp [a,w,d,map_prod,map_pow,div_eq_mul_inv,mul_pow,Finset.prod_mul_distrib]
  have nonneg (g : B → ℕ) : 0≤w g+a g := by
    rw [ae,←one_add_mul]
    exact mul_nonneg (by linarith [(sign_bounds (d g)).1])
      (prod_nonneg fun p _ => by positivity)
  have inj : Set.InjOn f X := by
    intro m hm n hn h
    exact (de m hm).symm.trans ((congrArg d h).trans (de n hn))
  have sub : X.image f ⊆ box := by
    intro g hg
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hg
    apply Fintype.mem_piFinset.mpr
    intro p
    have h := (Finset.le_sup (f:=fun q => n.factorization q) p.property).trans
      (Finset.le_sup (f:=fun x => B.sup (fun q => x.factorization q)) hn)
    change n.factorization p.val ∈ range (2*(X.sup (fun n => B.sup (fun p => n.factorization p))+1))
    exact mem_range.mpr (by omega)
  have small : ∑g∈X.image f,(w g+a g) = 2*∑n∈X,signedInv n := by
    rw [sum_image inj,mul_sum]
    apply sum_congr rfl
    intro n hn
    rw [ae,we,de n hn,sign_eval,if_pos (one n hn)]
    ring
  have full (h : B → ℚ) (hlo : ∀p,-1≤h p) (hhi : ∀p,h p≤1) :
      (∑g∈box,∏p : B,(h p/(p.val:ℚ))^(g p)) ≤
      ∏p : B,(p.val:ℚ)/((p.val:ℚ)-h p) := by
    calc _ = ∏p : B,∑j∈range (2*k),(h p/(p.val:ℚ))^j :=
          (Finset.prod_univ_sum _ _).symm
      _ ≤ _ := prod_le_prod
        (fun p _ => (signed_geometric k p.val (base _ p.property) (h p) (hlo p) (hhi p)).1)
        (fun p _ => (signed_geometric k p.val (base _ p.property) (h p) (hlo p) (hhi p)).2)
  have ub : (∑g∈box,w g) ≤ ∏p∈B,ordinaryGeom p := by
    change (∑g∈box,∏p : B,((1:ℚ)/(p.val:ℚ))^(g p)) ≤ _
    exact (full (fun _ => 1) (fun _ => by norm_num) (fun _ => le_rfl)).trans_eq
      (Finset.prod_coe_sort B ordinaryGeom)
  have sb : (∑g∈box,a g) ≤ ∏p∈B,signedGeom p := by
    change (∑g∈box,∏p : B,(residueSign p.val/(p.val:ℚ))^(g p)) ≤ _
    exact (full (fun p => residueSign p.val) (fun p => (sign_bounds p.val).1)
      (fun p => (sign_bounds p.val).2)).trans_eq (Finset.prod_coe_sort B signedGeom)
  have dom := sum_le_sum_of_subset_of_nonneg sub (fun g _ _ => nonneg g)
  rw [small,sum_add_distrib] at dom
  change (∑n∈X,signedInv n) ≤ ((∏p∈B,ordinaryGeom p)+(∏p∈B,signedGeom p))/2
  linarith

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
theorem geomCap_antitone {T z : ℕ} (hT : 2 ≤ T) (hz : T ≤ z) :
    (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) z ≤ (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) T := by
  have h₁ : (1 : ℚ) < T := by exact_mod_cast (by omega : 1 < T)
  have h₂ : (T : ℚ) ≤ z := by exact_mod_cast hz
  apply (div_le_div_iff₀ (by linarith : 0 < (z : ℚ) - 1) (sub_pos.mpr h₁)).2
  nlinarith

theorem repeatCap_antitone {T z : ℕ} (hT : 2 ≤ T) (hz : T ≤ z) :
    (fun p : ℕ => 1 + 1 / (p : ℚ)^2) z ≤ (fun p : ℕ => 1 + 1 / (p : ℚ)^2) T := by
  have h₁ : (0 : ℚ) < T := by exact_mod_cast (by omega : 0 < T)
  have h₂ : (T : ℚ) ≤ z := by exact_mod_cast hz
  dsimp only
  gcongr

theorem total_geom_cap {T W z w : ℕ} (hT : 2 ≤ T) (hW : 2 ≤ W)
    (hz : T ≤ z) (hw : W ≤ w) :
    (41/16 : ℚ) * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) z * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) w ≤ (41/16 : ℚ) * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) T * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) W := by
  have geom_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p := by
    have h : (1 : ℚ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    exact div_nonneg (Nat.cast_nonneg p) (sub_nonneg.mpr h)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (geomCap_antitone hT hz) (by norm_num))
    (geomCap_antitone hW hw) (geom_nonneg (hW.trans hw))
    (mul_nonneg (by norm_num) (geom_nonneg hT))

theorem abundance_cap {a T W z w : ℕ} (ha : 125 ≤ a) (hT : 2 ≤ T) (hW : 2 ≤ W)
    (hz : T ≤ z) (hw : W ≤ w) :
    (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (5 : ℚ) ^ 2) * (1 + 1 / (41 : ℚ) ^ 2) *
        (fun p : ℕ => 1 + 1 / (p : ℚ)^2) z * (fun p : ℕ => 1 + 1 / (p : ℚ)^2) w ≤
    (1 + 1 / (2 : ℚ) ^ 125) * (1 + 1 / (5 : ℚ) ^ 2) * (1 + 1 / (41 : ℚ) ^ 2) *
        (fun p : ℕ => 1 + 1 / (p : ℚ)^2) T * (fun p : ℕ => 1 + 1 / (p : ℚ)^2) W := by
  have h₂ : 1 / (2 : ℚ)^a ≤ 1 / (2 : ℚ)^125 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha)
  have h₃ := repeatCap_antitone hT hz
  have h₄ := repeatCap_antitone hW hw
  gcongr

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
private theorem signed_geom_le {p : ℕ} (hp : 2 ≤ p) : (fun p : ℕ => if p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) p ≤ (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p := by
  by_cases h : p % 3 = 2
  · simp only [if_pos h]
    have two : (2 : ℚ) ≤ p := by exact_mod_cast hp
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    nlinarith
  · simp [h]

private theorem sign_cap_bound {T z : ℕ} {K : Finset ℕ} (hT : 2 ≤ T)
    (hz : T ≤ z) (fixed : T ∈ K → T = z) : (fun p : ℕ => if p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) z ≤ (fun (p : ℕ) (K : Finset ℕ) => if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) T K := by
  by_cases h : T ∈ K ∧ T % 3 = 2
  · have same := fixed h.1
    subst z
    simp [h]
  · simp only [if_neg h]
    exact (signed_geom_le (hT.trans hz)).trans (geomCap_antitone hT hz)

private theorem geom_cap_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p := by
  have one : (1 : ℚ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  exact div_nonneg (Nat.cast_nonneg p) (sub_nonneg.mpr one)

private theorem signed_geom_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ (fun p : ℕ => if p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) p := by
  dsimp only
  split
  · positivity
  · exact geom_cap_nonneg hp

private theorem sign_cap_nonneg {p : ℕ} (K : Finset ℕ) (hp : 2 ≤ p) : 0 ≤ (fun (p : ℕ) (K : Finset ℕ) => if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) p K := by
  dsimp only
  split
  · positivity
  · exact geom_cap_nonneg hp

theorem signed_pair_mass_cap {T W z w : ℕ} {K : Finset ℕ} (hT : 2 ≤ T) (hW : 2 ≤ W)
    (hz : T ≤ z) (hw : W ≤ w) (fixT : T ∈ K → T = z) (fixW : W ∈ K → W = w) :
    (41/16 * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) z * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) w + 205/378 * (fun p : ℕ => if p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) z * (fun p : ℕ => if p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) w) / 2
      ≤ (fun (T W : ℕ) (K : Finset ℕ) => (41/16 * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) T * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) W + 205/378 * (fun (p : ℕ) (K : Finset ℕ) => if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) T K * (fun (p : ℕ) (K : Finset ℕ) => if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) W K)/2) T W K := by
  dsimp only
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply add_le_add (total_geom_cap hT hW hz hw)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (sign_cap_bound hT hz fixT) (by norm_num))
    (sign_cap_bound hW hw fixW) (signed_geom_nonneg (hW.trans hw))
    (mul_nonneg (by norm_num) (sign_cap_nonneg K hT))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset
theorem signed_pair_terminal_budget_of_data {a z w : ℕ} (ha : 125 ≤ a)
    (zp : z.Prime) (wp : w.Prime) (low : 7 ≤ z) (zw : z < w)
    (z41 : z ≠ 41) (w41 : w ≠ 41) (M : Finset ℕ)
    (actual : ∀ m ∈ M, 2 ≤ m ∧ m.primeFactors ⊆ insert 2 ({5,41,z,w} : Finset ℕ) ∧
      (2*m-1).Prime ∧ (2*m-1)%3=1 ∧ (2*m-1) ∉ ({5,41,z,w} : Finset ℕ))
    (data : ∃ T W : ℕ, ∃ K H : Finset ℕ, 2 ≤ T ∧ 2 ≤ W ∧ T ≤ z ∧ W ≤ w ∧
      K ⊆ {z,w} ∧ (T∈K → T=z) ∧ (W∈K → W=w) ∧
      (∀ m ∈ H, m ≠ 0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ) ∪ K) ∧
      (fun (H : Finset ℕ) (ok : ℕ → Bool) (weight : ℕ → ℚ) (massUpper pre target : ℚ) => let left := massUpper - ∑m∈H,1/(m:ℚ); left < 1 ∧ (∏m∈H.filter (fun m => ok m),weight (2*m-1)) * pre < target*(1-left)) H (fun m => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1 ∉ K))
        (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) ((fun (T W : ℕ) (K : Finset ℕ) => (41/16 * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) T * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) W + 205/378 * (fun (p : ℕ) (K : Finset ℕ) => if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) T K * (fun (p : ℕ) (K : Finset ℕ) => if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) W K)/2) T W K)
        ((1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) T*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) W)
        (197/100)) :
    (∏ m ∈ M, (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) (2*m-1)) *
      ((1+1/(2:ℚ)^a)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) z*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) w) < 197/100 := by
  let invNat := (fun x : ℕ => 1 / (x:ℚ))
  let geom := (fun p : ℕ => (p:ℚ)/((p:ℚ)-1))
  obtain ⟨T,W,K,H,hT,hW,hz,hw,ksub,fixT,fixW,holes,pass⟩ := data
  let B := insert 2 ({5,41,z,w} : Finset ℕ)
  let ok (m : ℕ) := decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1 ∉ K)
  have well (p : ℕ) (hp : p ∈ B) : 2 ≤ p := by
    simp only [B, mem_insert, mem_singleton] at hp
    omega
  have ks : K ⊆ ({5,41,z,w} : Finset ℕ) := by
    intro p hp
    exact mem_insert_of_mem (mem_insert_of_mem (ksub hp))
  have sub : ({2,5,41} : Finset ℕ) ∪ K ⊆ B := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · simp only [B, mem_insert, mem_singleton] at *
      tauto
    · exact mem_insert_of_mem (ks hp)
  have certified_input (m : ℕ) (hm : m ∈ H∪M) : m≠0 ∧ m.primeFactors ⊆ B ∧ m%3=1 := by
    rcases mem_union.mp hm with hm | hm
    · obtain ⟨nz,r,s⟩ := holes m hm
      exact ⟨nz,s.trans sub,r⟩
    · obtain ⟨b,s,_,r,_⟩ := actual m hm
      exact ⟨by omega,s,by omega⟩
  have all := signed_smooth_mass (B:=B) (X:=H∪M) well
    (fun m hm => ⟨(certified_input m hm).1,(certified_input m hm).2.1⟩)
    (fun m hm => (certified_input m hm).2.2)
  change (∑m∈H∪M, invNat m) ≤ ((∏p∈B, geom p)+(∏p∈B, (fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p)) p))/2 at all
  have z2 : (2:ℕ) ≠ z := by omega
  have z5 : (5:ℕ) ≠ z := by omega
  have w2 : (2:ℕ) ≠ w := by omega
  have w5 : (5:ℕ) ≠ w := by omega
  have split (f : ℕ → ℚ) : (∏ p ∈ B, f p) = f 2 * f 5 * f 41 * f z * f w := by
    simp [B,z2,z5,w2,w5,Ne.symm z41,Ne.symm w41,zw.ne]
    ring
  have normal : (∏ p ∈ B, geom p) = 41/16 * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) z * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) w := by
    rw [split]
    change geom 2 * geom 5 * geom 41 * geom z * geom w = 41/16 * geom z * geom w
    rw [show geom 2 * geom 5 * geom 41 = 41/16 by norm_num [geom]]
  have signed_eq (p : ℕ) (pp : p.Prime) (big : 3 < p) : (fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p)) p = (fun p : ℕ => if p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) p := by
    have r0 : p%3 ≠ 0 := by
      intro eq
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pp).mp (Nat.dvd_of_mod_eq_zero eq)
      omega
    have r : p%3=1 ∨ p%3=2 := by omega
    rcases r with r|r <;> simp [r]
  have signed : (∏ p ∈ B, (fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p)) p) = 205/378 * (fun p : ℕ => if p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) z * (fun p : ℕ => if p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) w := by
    have coeff : (fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p)) 2 * (fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p)) 5 * (fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p)) 41 = (205/378:ℚ) := by
      norm_num
    refine (split (fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p))).trans ?_
    calc
      _ = (205/378:ℚ) * (fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p)) z * (fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p)) w :=
        congrArg (fun b : ℚ => b * (fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p)) z * (fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p)) w) coeff
      _ = (205/378:ℚ) * (fun p : ℕ => if p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) z * (fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p)) w :=
        congrArg (fun b : ℚ => (205/378:ℚ) * b * (fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p)) w) (signed_eq z zp (by omega))
      _ = _ :=
        congrArg (fun b : ℚ => (205/378:ℚ) * (fun p : ℕ => if p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) z * b) (signed_eq w wp (by omega))
  rw [normal,signed] at all
  have mb := all.trans (signed_pair_mass_cap hT hW hz hw fixT fixW)
  have accepted (m : ℕ) (hm : m ∈ M) : 2 ≤ m ∧ ok m = true := by
    obtain ⟨b,_,p,r,out⟩ := actual m hm
    exact ⟨b,decide_eq_true ⟨p,r,fun h => out (ks h)⟩⟩
  have one (m : ℕ) (hm : ok m = true) : 1 ≤ (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) (2*m-1) := by
    have e : (2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1 ∉ K := of_decide_eq_true hm
    exact (tightSeven_bounds e.1.one_lt).1
  have price (m : ℕ) (hm : m ∈ M) : (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) (2*m-1) ≤ (m:ℚ)/((m:ℚ)-1) := by
    obtain ⟨b,_,p,_,_⟩ := actual m hm
    apply (tightSeven_bounds p.one_lt).2.trans_eq
    have q : ((2*m-1 : ℕ) : ℚ) = 2*(m:ℚ)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2*m)]
      push_cast
      rfl
    rw [q]
    have pos : (1 : ℚ) < m := by exact_mod_cast (by omega : 1 < m)
    field_simp [(by linarith : (m:ℚ)-1 ≠ 0), (by linarith : 2*(m:ℚ)-1-1 ≠ 0)]
    ring
  have certified := Holes.certificate_of_mass M H ok (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) _ _ _ mb accepted one price
    (by dsimp only; positivity) pass
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abundance_cap ha hT hW hz hw)
    (prod_nonneg fun m hm => zero_le_one.trans (one m (accepted m hm).2))) certified

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne.SignedPairArithmetic
open Finset
private theorem primes_in_interval {x lo hi : ℕ} (choices : List ℕ) (prime : x.Prime)
    (lower : lo ≤ x) (upper : x<hi)
    (cert : ∀ i : Fin hi, lo ≤ i.val → i.val.Prime → i.val ∈ choices) : x ∈ choices :=
  cert ⟨x,upper⟩ lower prime

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow0 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 25 25 ∅ H := by
  let keys : List ℕ := [1,25,4,10,16,160,256,40,328,400]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow1 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 7 16 {7} H := by
  let keys : List ℕ := [1,4,25,28,10,16,160,196,256,280,40,328,343,
    49,7,400,64,448,70,490,82]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow2 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 7 11 {7,11} H := by
  let keys : List ℕ := [1,4,25,28,88,10,16,160,22,196,256,280,40,
    328,343,49,7,352]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow3 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 7 13 {7,13} H := by
  let keys : List ℕ := [1,4,7,13,25]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow4 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 11 29 {11} H := by
  let keys : List ℕ := [1,25,4,88,10,16,160,22,256,40,328,352,55,
    400,64,451,82,550,100,121,820,1024,1210,1312,205,1408,
    220]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow5 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 11 13 {11,13} H := by
  let keys : List ℕ := [1,13,25,4,88,130,10,16,160,22,208,256,40,
    325,328,352,52,55,400,64,451]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow6 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 11 17 {11,17} H := by
  let keys : List ℕ := [1,25,4,85,88,10,16,160,22,34,256,40,328,
    340,352,55,400,64,451,82,550,100,697,748,121,820,
    136,1024,187,1210]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow7 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 11 19 {11,19} H := by
  let keys : List ℕ := [1,10,25,4,88,16,160]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow8 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 11 23 {11,23} H := by
  let keys : List ℕ := [1,25,4,46,88,10,16,160,22,253,256]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow9 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 13 18 {13} H := by
  let keys : List ℕ := [1,13,25,4,130,10,16,160,208,256,40,325,328,
    52,400,64,82,100]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow10 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 13 17 {13,17} H := by
  let keys : List ℕ := [1,13,25,4,85,130,10,16]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow11 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 17 18 {17} H := by
  let keys : List ℕ := [1,25,4,85,10,16,160,34,256,40,328,340,400,
    64,82,100,697,820,136,1024,1312,205]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow12 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 19 20 {19} H := by
  let keys : List ℕ := [1,10,25,4,16]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow13 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 23 24 {23} H := by
  let keys : List ℕ := [1,25,4,46,10]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem case_data {z w : ℕ} (zp : z.Prime) (wp : w.Prime)
    (low : 7≤z) (order : z<w) :
    ∃ T W : ℕ, ∃ K H : Finset ℕ, 2≤T ∧ 2≤W ∧ T≤z ∧ W≤w ∧ K⊆{z,w} ∧
      (T∈K → T=z) ∧ (W∈K → W=w) ∧
      (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
      let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
      let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
      let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
      let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
      let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
      let left := total - ∑m∈H, (1:ℚ)/m
      let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
      let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
      left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left) := by
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  change ∃ T W : ℕ, ∃ K H : Finset ℕ, 2≤T ∧ 2≤W ∧ T≤z ∧ W≤w ∧ K⊆{z,w} ∧
      (T∈K → T=z) ∧ (W∈K → W=w) ∧ signedRow T W K H
  by_cases high : 25 ≤ z
  · obtain ⟨H,good⟩ := signedRow0
    exact ⟨25,25,∅,H,by decide,by decide,by omega,by omega,by simp,
      by simp,by simp,good⟩
  have upper : z<25 := by omega
  have exactZ := primes_in_interval [7,11,13,17,19,23] zp low upper (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at exactZ
  rcases exactZ with rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases high : 16 ≤ w
    · obtain ⟨H,good⟩ := signedRow1
      exact ⟨7,16,{7},H,by decide,by decide,by omega,by omega,by simp,
        by simp,by simp,good⟩
    have upper : w<16 := by omega
    have exactW := primes_in_interval [11,13] wp (Nat.succ_le_of_lt order) upper (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at exactW
    rcases exactW with rfl | rfl
    · obtain ⟨H,good⟩ := signedRow2
      exact ⟨7,11,{7,11},H,by decide,by decide,by omega,by omega,by simp,
        by simp,by simp,good⟩
    · obtain ⟨H,good⟩ := signedRow3
      exact ⟨7,13,{7,13},H,by decide,by decide,by omega,by omega,by simp,
        by simp,by simp,good⟩
  · by_cases high : 29 ≤ w
    · obtain ⟨H,good⟩ := signedRow4
      exact ⟨11,29,{11},H,by decide,by decide,by omega,by omega,by simp,
        by simp,by simp,good⟩
    have upper : w<29 := by omega
    have exactW := primes_in_interval [13,17,19,23] wp (Nat.succ_le_of_lt order) upper (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at exactW
    rcases exactW with rfl | rfl | rfl | rfl
    · obtain ⟨H,good⟩ := signedRow5
      exact ⟨11,13,{11,13},H,by decide,by decide,by omega,by omega,by simp,
        by simp,by simp,good⟩
    · obtain ⟨H,good⟩ := signedRow6
      exact ⟨11,17,{11,17},H,by decide,by decide,by omega,by omega,by simp,
        by simp,by simp,good⟩
    · obtain ⟨H,good⟩ := signedRow7
      exact ⟨11,19,{11,19},H,by decide,by decide,by omega,by omega,by simp,
        by simp,by simp,good⟩
    · obtain ⟨H,good⟩ := signedRow8
      exact ⟨11,23,{11,23},H,by decide,by decide,by omega,by omega,by simp,
        by simp,by simp,good⟩
  · by_cases high : 18 ≤ w
    · obtain ⟨H,good⟩ := signedRow9
      exact ⟨13,18,{13},H,by decide,by decide,by omega,by omega,by simp,
        by simp,by simp,good⟩
    have upper : w<18 := by omega
    have exactW := primes_in_interval [17] wp (Nat.succ_le_of_lt order) upper (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at exactW
    rcases exactW with rfl
    · obtain ⟨H,good⟩ := signedRow10
      exact ⟨13,17,{13,17},H,by decide,by decide,by omega,by omega,by simp,
        by simp,by simp,good⟩
  · obtain ⟨H,good⟩ := signedRow11
    exact ⟨17,18,{17},H,by decide,by decide,by omega,by omega,by simp,
      by simp,by simp,good⟩
  · obtain ⟨H,good⟩ := signedRow12
    exact ⟨19,20,{19},H,by decide,by decide,by omega,by omega,by simp,
      by simp,by simp,good⟩
  · obtain ⟨H,good⟩ := signedRow13
    exact ⟨23,24,{23},H,by decide,by decide,by omega,by omega,by simp,
      by simp,by simp,good⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne.SignedPairArithmetic

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset
theorem signed_pair_case_data {z w : ℕ} (zp : z.Prime) (wp : w.Prime)
    (low : 7≤z) (order : z<w) :
    ∃ T W : ℕ, ∃ K H : Finset ℕ, 2≤T ∧ 2≤W ∧ T≤z ∧ W≤w ∧ K⊆{z,w} ∧
      (T∈K → T=z) ∧ (W∈K → W=w) ∧
      (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    (fun (H : Finset ℕ) (ok : ℕ → Bool) (weight : ℕ → ℚ) (massUpper pre target : ℚ) => let left := massUpper - ∑m∈H,1/(m:ℚ); left < 1 ∧ (∏m∈H.filter (fun m => ok m),weight (2*m-1)) * pre < target*(1-left)) H (fun m => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K))
      (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) ((fun (T W : ℕ) (K : Finset ℕ) => (41/16 * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) T * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) W + 205/378 * (fun (p : ℕ) (K : Finset ℕ) => if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) T K * (fun (p : ℕ) (K : Finset ℕ) => if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) W K)/2) T W K)
      ((1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) T*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) W)
      (197/100) :=
  SignedPairArithmetic.case_data zp wp low order

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset
theorem pair_terminal_budget {a z w : ℕ} (ha : 125 ≤ a) (zp : z.Prime) (wp : w.Prime)
    (low : 7 ≤ z) (zw : z < w) (z41 : z ≠ 41) (w41 : w ≠ 41) (M : Finset ℕ)
    (actual : ∀ m ∈ M, 2 ≤ m ∧ m.primeFactors ⊆ insert 2 ({5,41,z,w} : Finset ℕ) ∧
      (2*m-1).Prime ∧ (2*m-1)%3=1 ∧ (2*m-1) ∉ ({5,41,z,w} : Finset ℕ)) :
    (∏ m ∈ M, (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) (2*m-1)) *
      ((1+1/(2:ℚ)^a)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) z*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) w) < 197/100 :=
  signed_pair_terminal_budget_of_data ha zp wp low zw z41 w41 M actual (signed_pair_case_data zp wp low zw)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset
theorem pad_two_primes (E L : Finset ℕ) (small : E.card ≤ 2)
    (good : ∀ p ∈ E, p.Prime ∧ 7 ≤ p ∧ p ≠ 41 ∧ p ∉ L) :
    ∃ z w : ℕ, z.Prime ∧ w.Prime ∧ 7 ≤ z ∧ z < w ∧ z ≠ 41 ∧ w ≠ 41 ∧
      z ∉ L ∧ w ∉ L ∧ E ⊆ {z,w} := by
  classical
  obtain ⟨u, hu, up⟩ := Nat.exists_infinite_primes (42 + L.sup id)
  obtain ⟨v, hv, vp⟩ := Nat.exists_infinite_primes (u + 1)
  have uv : u ≠ v := by omega
  have fresh {r : ℕ} (hr : u ≤ r) : r ∉ L := by
    intro mem
    have bound : r ≤ L.sup id := Finset.le_sup (f := id) mem
    omega
  let D : Finset ℕ := E ∪ {u,v}
  have two : 2 ≤ D.card := by
    have h : ({u,v} : Finset ℕ) ⊆ D := Finset.subset_union_right
    simpa [uv] using Finset.card_le_card h
  obtain ⟨C, eC, cD, card⟩ := Finset.exists_subsuperset_card_eq
    (show E ⊆ D from Finset.subset_union_left) small two
  obtain ⟨x,y,xy,rfl⟩ := Finset.card_eq_two.mp card
  have all {p : ℕ} (hp : p ∈ ({x,y} : Finset ℕ)) :
      p.Prime ∧ 7 ≤ p ∧ p ≠ 41 ∧ p ∉ L := by
    rcases Finset.mem_union.mp (cD hp) with pe | h
    · exact good p pe
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact ⟨up,by omega,by omega,fresh le_rfl⟩
      · exact ⟨vp,by omega,by omega,fresh (by omega)⟩
  obtain ⟨xp,x7,x41,xL⟩ := all (show x ∈ ({x,y} : Finset ℕ) by simp)
  obtain ⟨yp,y7,y41,yL⟩ := all (show y ∈ ({x,y} : Finset ℕ) by simp)
  rcases lt_or_gt_of_ne xy with lt | gt
  · exact ⟨x,y,xp,yp,x7,lt,x41,y41,xL,yL,eC⟩
  · exact ⟨y,x,yp,xp,y7,gt,y41,x41,yL,xL,by simpa [Finset.pair_comm] using eC⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset
theorem physical_four_leaf_of_budget {z w : ℕ} {S L : Finset ℕ}
    (low : 7 ≤ z) (zw : z < w) (z41 : z ≠ 41) (w41 : w ≠ 41)
    (sub : S ⊆ ({5,41,z,w}:Finset ℕ)) (dis : Disjoint L ({5,41,z,w}:Finset ℕ))
    (leaf : ∀ q∈L, q.Prime ∧ q%3=1 ∧ 1<q ∧ ∀ c : ℕ, c.Prime → c≠2 → c∣q+1 → c∈S)
    (lower : (2:ℚ) ≤ (1+1/(2:ℚ)^125)*(∏ p∈S, (1+1/(p:ℚ)^2))*∏ q∈L,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q)
    (budget : ∀ M : Finset ℕ,
      (∀ m∈M, 2 ≤ m ∧ m.primeFactors ⊆ insert 2 ({5,41,z,w}:Finset ℕ) ∧
        (2*m-1).Prime ∧ (2*m-1)%3=1 ∧ (2*m-1)∉({5,41,z,w}:Finset ℕ)) →
      (∏ m∈M, (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) (2*m-1)) *
        ((1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) z*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) w) <
        197/100) : False := by
  obtain ⟨reindex,half⟩ := terminal_half_denominators L ({5,41,z,w}:Finset ℕ) (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1))
    (fun q => q.Prime ∧ q%3=1 ∧ q∉({5,41,z,w}:Finset ℕ))
    (fun q hq => ⟨(leaf q hq).1,by have := (leaf q hq).2.1; omega,
      fun c pc ne dv => sub ((leaf q hq).2.2.2 c pc ne dv)⟩)
    (fun q hq => ⟨(leaf q hq).1,(leaf q hq).2.1,disjoint_left.mp dis hq⟩)
  have upper := budget (L.image (fun q => (q+1)/2)) (fun m hm =>
    ⟨(half m hm).1,(half m hm).2.1,(half m hm).2.2.2⟩)
  rw [← reindex] at upper
  have z5 : (5:ℕ) ≠ z := by omega
  have w5 : (5:ℕ) ≠ w := by omega
  have factors : (∏ p∈({5,41,z,w}:Finset ℕ), (1+1/(p:ℚ)^2)) =
      (1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) z*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) w := by
    simp [z5, w5, Ne.symm z41, Ne.symm w41, zw.ne]
    ring
  have cmp : (∏ p∈S, (1+1/(p:ℚ)^2)) ≤ ∏ p∈({5,41,z,w}:Finset ℕ), (1+1/(p:ℚ)^2) :=
    prod_le_prod_of_subset_of_one_le sub (fun _ _ => by positivity)
      (fun _ _ _ => le_add_of_nonneg_right (by positivity))
  rw [factors] at cmp
  have ln : 0 ≤ ∏ q∈L,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q := prod_nonneg fun q hq =>
    zero_le_one.trans (tightSeven_bounds (leaf q hq).2.2.1).1
  have padded := lower.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cmp (by positivity)) ln)
  have ordered : (2:ℚ) < 197/100 := padded.trans_lt (by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using upper)
  norm_num at ordered

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset
theorem three_extra_primes_of_budget {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (no3 : ¬3∣n)
    (budget : ∀ {z w : ℕ}, z.Prime → w.Prime → 7≤z → z<w → z≠41 → w≠41 →
      ∀ M : Finset ℕ, (∀ m ∈ M, 2 ≤ m ∧ m.primeFactors ⊆ insert 2 ({5,41,z,w}:Finset ℕ) ∧
        (2*m-1).Prime ∧ (2*m-1)%3=1 ∧ (2*m-1) ∉ ({5,41,z,w}:Finset ℕ)) →
      (∏ m∈M,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) (2*m-1)) *
        ((1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) z*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) w)
        < 197/100) :
    3 ≤ (S \ {5,41}).card := by
  classical
  by_contra! small
  obtain ⟨L,disjointLS,leaf,lower⟩ := physical_leaves_tightSeven_125 hn support no3
  let E : Finset ℕ := S \ {5,41}
  have good (p : ℕ) (hp : p ∈ E) : p.Prime ∧ 7≤p ∧ p≠41 ∧ p∉L := by
    obtain ⟨mem,off⟩ := mem_sdiff.mp hp
    obtain ⟨pp,p2,sq⟩ := (support p).mp mem
    simp only [mem_insert,mem_singleton,not_or] at off
    have p3 : p≠3 := by
      rintro rfl
      exact no3 ((by decide : 3∣3^2).trans sq)
    have floor {r : ℕ} (pr : r.Prime) (r2 : r≠2) (r3 : r≠3) (r5 : r≠5) : 7≤r := by
      by_contra! lt
      interval_cases r <;> norm_num at *
    exact ⟨pp,floor pp p2 p3 off.1,off.2,fun h => disjoint_left.mp disjointLS h mem⟩
  obtain ⟨z,w,zp,wp,hz,zw,z41,w41,zL,wL,cover⟩ :=
    pad_two_primes E L (by dsimp [E]; omega) good
  have sub : S ⊆ ({5,41,z,w}:Finset ℕ) := by
    intro p hp
    by_cases core : p∈({5,41}:Finset ℕ)
    · simp only [mem_insert,mem_singleton] at core ⊢
      tauto
    · exact mem_insert_of_mem (mem_insert_of_mem (cover (mem_sdiff.mpr ⟨hp,core⟩)))
  have dis : Disjoint L ({5,41,z,w}:Finset ℕ) := by
    apply disjoint_left.mpr
    intro p hp inside
    have residue := (leaf p hp).2.1
    simp only [mem_insert,mem_singleton] at inside
    rcases inside with rfl|rfl|rfl|rfl
    · norm_num at residue
    · norm_num at residue
    · exact zL hp
    · exact wL hp
  exact physical_four_leaf_of_budget hz zw z41 w41 sub dis leaf lower
    (budget zp wp hz zw z41 w41)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
theorem three_extra_primes {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (no3 : ¬3∣n) :
    3 ≤ (S \ {5,41}).card :=
  three_extra_primes_of_budget hn support no3
    (fun zp wp hz zw z41 w41 => pair_terminal_budget (a:=125) le_rfl zp wp hz zw z41 w41)

theorem five_repeated_primes {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (no3 : ¬3∣n)
    (five : 5∈S) (fortyone : 41∈S) : 5 ≤ S.card := by
  have sub : ({5,41}:Finset ℕ) ⊆ S := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    exact hp.elim (fun h => h ▸ five) (fun h => h ▸ fortyone)
  have card := Finset.card_sdiff_add_card_eq_card sub
  have two : ({5,41}:Finset ℕ).card = 2 := by decide
  have bound := three_extra_primes hn support no3
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R2.H1 := by
  refine ⟨0,?_⟩
  intro n hn S hS _ _ h3 _ _ _ _ _ _ _ h5 h41 _ _ small _
  have lower := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne.five_repeated_primes hn hS h3 h5 h41
  omega
