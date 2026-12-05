import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
For a fixed support, the binary exponent may have a bound depending on that
support. A second question asks whether the exponent and a repeated prime
can both grow without bound while a specified minimal subset already
exceeds the thick-product threshold. An odd denominator separates every
partial product from the threshold. This gives a finite box for the
minimal subsets and allows the two local bounds to be combined.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3

open Finset

/-- Bound the binary exponent for each fixed full repeated support. -/
def H1 : Prop := ∀ S : Finset ℕ, ∃ A : ℕ, ∀ n : ℕ,
    ((Erdos1052.IsUnitaryPerfect n) ∧
      (¬ Squarefree (n / 2 ^ padicValNat 2 n)) ∧
      (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
      (4 ∣ padicValNat 2 n) ∧
      (3 ∣ n) ∧
      (5 ∣ n) ∧
      (7 ∣ n) ∧
      (19 ∣ n) ∧
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) → ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 → (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧ ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ∧
      (16 ∣ padicValNat 2 n) ∧
      (padicValNat 2 n % 64 ≠ 32) ∧
      (31 ∣ n) ∧
      (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
      (223 ∣ n) ∧
      (607 ∣ n) ∧
      (48 ≤ padicValNat 2 n) ∧
      (5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) ∧
      (2 ≤ S.card) ∧
      (padicValNat 2 n % 128 = 64) ∧
      (¬ 274177 ^ 2 ∣ n) ∧
      (137089 ^ 2 ∣ n) ∧
      (n.factorization 137089 % 4 ≠ 2) ∧
      (n.factorization 137089 % 8 ≠ 4) ∧
      (n.factorization 137089 % 32 ≠ 16) ∧
      (n.factorization 137089 % 256 ≠ 128)) → padicValNat 2 n ≤ A

/-- Over each fixed minimal thick subset, simultaneous growth of the
binary exponent and the largest repeated prime is impossible. -/
def H2 : Prop := ∀ U : Finset ℕ, (∀ p ∈ U, p ≤ (25005*(44+1))^(2^44)) →
    ((5001/5000 < ∏ p ∈ U, (1+5/(p:ℚ))) ∧
    ∀ W : Finset ℕ, W ⊂ U → ∏ p ∈ W, (1+5/(p:ℚ)) ≤ 5001/5000) →
    ∃ B : ℕ, ∀ n : ℕ, ∀ S : Finset ℕ, U ⊆ S →
    ((Erdos1052.IsUnitaryPerfect n) ∧
      (¬ Squarefree (n / 2 ^ padicValNat 2 n)) ∧
      (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
      (4 ∣ padicValNat 2 n) ∧
      (3 ∣ n) ∧
      (5 ∣ n) ∧
      (7 ∣ n) ∧
      (19 ∣ n) ∧
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) → ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 → (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧ ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ∧
      (16 ∣ padicValNat 2 n) ∧
      (padicValNat 2 n % 64 ≠ 32) ∧
      (31 ∣ n) ∧
      (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
      (223 ∣ n) ∧
      (607 ∣ n) ∧
      (48 ≤ padicValNat 2 n) ∧
      (5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) ∧
      (2 ≤ S.card) ∧
      (padicValNat 2 n % 128 = 64) ∧
      (¬ 274177 ^ 2 ∣ n) ∧
      (137089 ^ 2 ∣ n) ∧
      (n.factorization 137089 % 4 ≠ 2) ∧
      (n.factorization 137089 % 8 ≠ 4) ∧
      (n.factorization 137089 % 32 ≠ 16) ∧
      (n.factorization 137089 % 256 ≠ 128)) → (padicValNat 2 n ≤ B ∨ ∀ p ∈ S, p ≤ B)

section

-- The cardinality ceiling is from sepivip's merged reduction, PR 51580.
private theorem count_ceiling {S : Finset ℕ}
    (admissible : ∀ z ∈ S, S.card+3 ≤ z)
    (upper : ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (thick : 5001/5000 < ∏ z∈S, (1+5/(z:ℚ))) : S.card ≤ 44 := by
  classical
  by_contra! high
  have big : (48:ℚ) ≤ (S.card:ℚ)+3 := by exact_mod_cast (show 48 ≤ S.card+3 by omega)
  let v := fun z : ℕ => ((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))-1
  have base (z) (hz : z∈S) : (S.card:ℚ)+3 ≤ z := by exact_mod_cast admissible z hz
  have pos (z) (hz : z∈S) : 0 < (z:ℚ)-2-(S.card:ℚ) := by linarith [base z hz]
  have eq (z) (hz : z∈S) : v z = ((S.card:ℚ)+3)/((z:ℚ)-2-(S.card:ℚ)) := by
    dsimp [v]
    field_simp [(pos z hz).ne']
    ring
  have nonneg (z) (hz : z∈S) : 0 ≤ v z := by rw [eq z hz]; exact div_nonneg (by positivity) (pos z hz).le
  have each (z) (hz : z∈S) : 1+5/(z:ℚ) ≤ 1+(5/48)*v z := by
    rw [eq z hz, ← mul_div_assoc]
    apply add_le_add le_rfl
    calc
      5/(z:ℚ) ≤ 5/((z:ℚ)-2-(S.card:ℚ)) :=
        div_le_div_of_nonneg_left (by norm_num) (pos z hz) (by
          have h : (0:ℚ) ≤ S.card := by positivity
          linarith only [h])
      _ ≤ 5/48*((S.card:ℚ)+3)/((z:ℚ)-2-(S.card:ℚ)) :=
        div_le_div_of_nonneg_right (by linarith) (pos z hz).le
  have hp := Finset.prod_le_prod (s:=S) (fun z (_ : z∈S) => (show (0:ℚ) ≤ 1+5/(z:ℚ) by positivity)) each
  have step := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7.prod_one_add_mul_le S v (5/48) (by norm_num) (by norm_num) nonneg
  have heq : (∏ z∈S, (1+v z)) = ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) :=
    Finset.prod_congr rfl (fun z _ => by dsimp [v]; ring)
  rw [heq] at step
  linarith [hp.trans step]



private theorem power_remainder (x : ℚ) (hx : 0 ≤ x) (d : ℕ) :
    (1+x)^d * (1 - (d : ℚ)*x) ≤ 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    apply le_trans (b := (1+x)^d*(1-(d:ℚ)*x)) _ ih
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hn : (0:ℚ) ≤ (d:ℚ)+1 := by positivity
    nlinarith only [mul_nonneg hn (sq_nonneg x)]

private theorem denominator_odd {U : Finset ℕ} (h : ∀ p ∈ U, Odd p) : Odd (∏ p ∈ U, p) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert p U hU ih =>
    rw [prod_insert hU]
    exact (h p (mem_insert_self _ _)).mul (ih (fun q hq => h q (mem_insert_of_mem hq)))

/-- A support below threshold has an odd denominator, so the gap to the
threshold leaves a bounded next member in any extension above threshold. -/
theorem bounded_extension {U S : Finset ℕ} (sub : U ⊆ S)
    (odd : ∀ p ∈ S, Odd p)
    (part : ∏ p ∈ U, (1+5/(p:ℚ)) ≤ 5001/5000)
    (thick : 5001/5000 < ∏ p ∈ S, (1+5/(p:ℚ))) :
    ∃ p ∈ S \ U, p < 25005*(∏ t ∈ U,t)*(S \ U).card := by
  classical
  let D : ℕ := ∏ p ∈ U,p
  let N : ℕ := ∏ p ∈ U,(p+5)
  let V := S \ U
  let d := V.card
  let T : ℚ := ∏ p ∈ V, (1+5/(p:ℚ))
  have pos (p) (hp : p ∈ S) : 0 < p := by have := odd p hp; obtain ⟨a,ha⟩ := this; omega
  have Do : Odd D := denominator_odd (fun p hp => odd p (sub hp))
  obtain ⟨o,ho⟩ := Do
  have Dp : 0 < D := by omega
  have Dq : (0:ℚ) < D := by exact_mod_cast Dp
  have eqU : (∏ p ∈ U, (1+5/(p:ℚ))) = (N:ℚ)/D := by
    dsimp [N,D]
    push_cast
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro z hz
    have hh : (0:ℚ) < z := by exact_mod_cast pos z (sub hz)
    field_simp
  have gap : 5000*N+1 ≤ 5001*D := by
    rw [eqU,div_le_div_iff₀ Dq (by norm_num)] at part
    have nn : N*5000 ≤ 5001*D := by exact_mod_cast part
    omega
  have eqS : T*((N:ℚ)/D) = ∏ p ∈ S, (1+5/(p:ℚ)) := by
    rw [←eqU]
    exact Finset.prod_sdiff sub
  have Tp : 0 ≤ T := Finset.prod_nonneg fun z _ => by positivity
  have dpos : 0 < d := by
    by_contra! he
    have ve : V = ∅ := Finset.card_eq_zero.mp (by omega : d = 0)
    have ts : T = 1 := by simp [T,ve]
    rw [←eqS,ts,one_mul,←eqU] at thick
    exact thick.not_ge part
  have dq : (0:ℚ) < d := by exact_mod_cast dpos
  by_contra! hall
  let x : ℚ := 5/(25005*(D:ℚ)*d)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have ub : T ≤ (1+x)^d := by
    calc
      _ ≤ ∏ _p ∈ V, (1+x) := by
        apply Finset.prod_le_prod (fun p _ => by positivity)
        intro p hp
        have lb : 25005*(D:ℚ)*d ≤ p := by exact_mod_cast hall p hp
        dsimp [x]
        gcongr
      _ = _ := by rw [Finset.prod_const]
  have scaled : (d:ℚ)*x = 1/(5001*(D:ℚ)) := by dsimp [x]; field_simp; ring
  have rem := power_remainder x hx d
  rw [scaled] at rem
  have DN : (1:ℚ) ≤ 5001*D := by
    have h : (1:ℚ) ≤ D := by exact_mod_cast Dp
    linarith
  have rpos : 0 ≤ 1-1/(5001*(D:ℚ)) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact DN
  have tail := (mul_le_mul_of_nonneg_right ub rpos).trans rem
  have tq : 0 < 5001*(D:ℚ) := by positivity
  field_simp [tq.ne'] at tail
  rw [←eqS,←mul_div_assoc,lt_div_iff₀ Dq] at thick
  have gapq : 5000*(N:ℚ)+1 ≤ 5001*(D:ℚ) := by exact_mod_cast gap
  nlinarith only [mul_le_mul_of_nonneg_right gapq Tp,tail,thick]

/-- An explicit bound independent of the candidate support. -/
theorem finite_core {S : Finset ℕ} {K : ℕ} (cap : S.card ≤ K)
    (odd : ∀ p ∈ S, Odd p) (thick : 5001/5000 < ∏ p ∈ S, (1+5/(p:ℚ))) :
    ∃ V ⊆ S, (5001/5000 < ∏ p ∈ V, (1+5/(p:ℚ))) ∧
      (∏ p ∈ V,p) ≤ (25005*(K+1))^(2^K) := by
  classical
  let A := 25005*(K+1)
  have Ap : 0 < A := by dsimp [A]; positivity
  have build (d : ℕ) : ∀ U ⊆ S, (S \ U).card ≤ d →
      ∃ V ⊆ S, (5001/5000 < ∏ p ∈ V, (1+5/(p:ℚ))) ∧
      (∏ p ∈ V,p) ≤ (A*(∏ p ∈ U,p))^(2^d) := by
    induction d with
    | zero =>
      intro U sub rem
      have h := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp rem))
      obtain rfl := Finset.Subset.antisymm sub h
      refine ⟨U,Finset.Subset.rfl,thick,?_⟩
      simpa using Nat.le_mul_of_pos_left (∏ t ∈ U,t) Ap
    | succ d ih =>
      intro U sub rem
      by_cases hu : 5001/5000 < ∏ p ∈ U, (1+5/(p:ℚ))
      · refine ⟨U,sub,hu,?_⟩
        exact (Nat.le_mul_of_pos_left _ Ap).trans
          (Nat.le_self_pow (by positivity : 2^d.succ ≠ 0) _)
      · obtain ⟨p,hp,small⟩ := bounded_extension sub odd (le_of_not_gt hu) thick
        obtain ⟨ps,pu⟩ := Finset.mem_sdiff.mp hp
        have rem' : (S \ insert p U).card ≤ d := by
          rw [Finset.sdiff_insert,Finset.card_erase_of_mem hp]
          omega
        obtain ⟨V,vs,vth,vbound⟩ := ih (insert p U) (Finset.insert_subset_iff.mpr ⟨ps,sub⟩) rem'
        refine ⟨V,vs,vth,vbound.trans ?_⟩
        rw [Finset.prod_insert pu]
        have hcap := (Finset.card_le_card (Finset.sdiff_subset : S \ U ⊆ S)).trans cap
        have pbound : p ≤ A*(∏ t ∈ U,t) := by
          calc
            _ ≤ 25005*(∏ t ∈ U,t)*(S \ U).card := small.le
            _ ≤ 25005*(∏ t ∈ U,t)*(K+1) := Nat.mul_le_mul_left _ (by omega)
            _ = _ := by dsimp [A]; ring
        calc
          (A*(p*∏ t ∈ U,t))^(2^d) ≤ ((A*∏ t ∈ U,t)^2)^(2^d) := by
            apply Nat.pow_le_pow_left
            calc
              A*(p*∏ t ∈ U,t) ≤ A*((A*∏ t ∈ U,t)*∏ t ∈ U,t) := by gcongr
              _ = _ := by ring
          _ = _ := by rw [←pow_mul,pow_succ]; congr 1; omega
  simpa [A] using build K ∅ (Finset.empty_subset _) (by simpa using cap)

/-- An inclusion-minimal certificate in a finite box depending only on K. -/
theorem minimal_finite_core {S : Finset ℕ} {K : ℕ} (cap : S.card ≤ K)
    (odd : ∀ p ∈ S, Odd p) (thick : 5001/5000 < ∏ p ∈ S, (1+5/(p:ℚ))) :
    ∃ U ⊆ S, (∀ p ∈ U, p ≤ (25005*(K+1))^(2^K)) ∧
      (5001/5000 < ∏ p ∈ U, (1+5/(p:ℚ))) ∧
      ∀ W : Finset ℕ, W ⊂ U → ∏ p ∈ W, (1+5/(p:ℚ)) ≤ 5001/5000 := by
  classical
  obtain ⟨V,vs,vth,vb⟩ := finite_core cap odd thick
  let F := V.powerset.filter (fun W : Finset ℕ => 5001/5000 < ∏ p ∈ W, (1+5/(p:ℚ)))
  have vf : V ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,vth⟩
  obtain ⟨U,uf,least⟩ := Finset.exists_min_image F Finset.card ⟨V,vf⟩
  obtain ⟨uV,uTh⟩ := Finset.mem_filter.mp uf
  have uv := Finset.mem_powerset.mp uV
  refine ⟨U,uv.trans vs,?_,uTh,?_⟩
  · intro p hp
    have pos : 0 < ∏ t ∈ V,t := by
      apply Finset.prod_pos
      intro z hz
      obtain ⟨a,ha⟩ := odd z (vs hz)
      omega
    exact (Nat.le_of_dvd pos (Finset.dvd_prod_of_mem (fun t => t) (uv hp))).trans vb
  · intro W hW
    by_contra! hth
    have wf : W ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hW.1.trans uv),hth⟩
    exact (Finset.card_lt_card hW).not_ge (least W wf)




/-- Uniformize bounds on individual supports using a finite collection of
cores which prevent the quantity and the largest support member from
growing simultaneously. -/
theorem finite_support_uniformization (P : ℕ → Finset ℕ → Prop) (a : ℕ → ℕ)
    (F : Finset (Finset ℕ))
    (fixedSupport : ∀ S : Finset ℕ, ∃ b : ℕ, ∀ n, P n S → a n ≤ b)
    (fixedCore : ∀ U ∈ F, ∃ b : ℕ, ∀ n S, P n S → U ⊆ S →
      a n ≤ b ∨ ∀ p ∈ S, p ≤ b)
    (covers : ∀ n S, P n S → ∃ U ∈ F, U ⊆ S) :
    ∃ A : ℕ, ∀ n S, P n S → a n ≤ A := by
  classical
  let b : Finset ℕ → ℕ := fun U => if h : U ∈ F then (fixedCore U h).choose else 0
  let B := F.sup b
  let G := (Finset.range (B+1)).powerset
  let c : Finset ℕ → ℕ := fun S => (fixedSupport S).choose
  refine ⟨max B (G.sup c), ?_⟩
  intro n S hn
  obtain ⟨U, hU, hUS⟩ := covers n S hn
  have hu : b U ≤ B := Finset.le_sup hU
  have hlocal := (fixedCore U hU).choose_spec n S hn hUS
  have hb : (fixedCore U hU).choose = b U := by simp [b,hU]
  rw [hb] at hlocal
  rcases hlocal with ha | hs
  · exact (ha.trans hu).trans (le_max_left _ _)
  · have hSG : S ∈ G := Finset.mem_powerset.mpr (fun p hp =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le ((hs p hp).trans hu)))
    exact ((fixedSupport S).choose_spec n hn).trans
      ((Finset.le_sup (f := c) hSG).trans (le_max_right _ _))

end
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  classical
  intro hs hc
  let E : ℕ → Finset ℕ → Prop := fun n S =>
      (Erdos1052.IsUnitaryPerfect n) ∧
      (¬ Squarefree (n / 2 ^ padicValNat 2 n)) ∧
      (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
      (4 ∣ padicValNat 2 n) ∧
      (3 ∣ n) ∧
      (5 ∣ n) ∧
      (7 ∣ n) ∧
      (19 ∣ n) ∧
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) → ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 → (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧ ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ∧
      (16 ∣ padicValNat 2 n) ∧
      (padicValNat 2 n % 64 ≠ 32) ∧
      (31 ∣ n) ∧
      (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
      (223 ∣ n) ∧
      (607 ∣ n) ∧
      (48 ≤ padicValNat 2 n) ∧
      (5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) ∧
      (2 ≤ S.card) ∧
      (padicValNat 2 n % 128 = 64) ∧
      (¬ 274177 ^ 2 ∣ n) ∧
      (137089 ^ 2 ∣ n) ∧
      (n.factorization 137089 % 4 ≠ 2) ∧
      (n.factorization 137089 % 8 ≠ 4) ∧
      (n.factorization 137089 % 32 ≠ 16) ∧
      (n.factorization 137089 % 256 ≠ 128)
  -- Keep the cutoff symbolic when forming the finite family of supports.
  obtain ⟨M,hM⟩ : ∃ M : ℕ, M = (25005*(44+1))^(2^44) := ⟨_,rfl⟩
  let F := ((Finset.range (M+1)).powerset).filter (fun U : Finset ℕ =>
    (5001/5000 < ∏ p ∈ U, (1+5/(p:ℚ))) ∧
    ∀ W : Finset ℕ, W ⊂ U → ∏ p ∈ W, (1+5/(p:ℚ)) ≤ 5001/5000)
  have localCore : ∀ U ∈ F, ∃ b : ℕ, ∀ n S, E n S → U ⊆ S →
      padicValNat 2 n ≤ b ∨ ∀ p ∈ S, p ≤ b := by
    intro U uf
    obtain ⟨box, properties⟩ := Finset.mem_filter.mp uf
    have bound : ∀ p ∈ U, p ≤ M := fun p hp =>
      Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_powerset.mp box hp))
    obtain ⟨b,hb⟩ := hc U (hM ▸ bound) properties
    exact ⟨b,fun n S h u => hb n S u h⟩
  have covers : ∀ n S, E n S → ∃ U ∈ F, U ⊆ S := by
    intro n S h
    obtain ⟨hn, hsq, mem, large, thin, h4, h3, h5, h7, h19, allN, h16, h64, h31, small, h223, h607, h48, thick, count, h128, h274, h137, hres4, hres8, hres32, hres256⟩ := h
    have cap := count_ceiling (fun p hp => (large p hp).2) thin thick
    have oddp : ∀ p ∈ S, Odd p := fun p hp =>
      ((mem p).mp hp).1.odd_of_ne_two ((mem p).mp hp).2.1
    obtain ⟨U,uS,box,uth,umin⟩ := minimal_finite_core cap oddp thick
    have ub : ∀ p ∈ U, p ≤ M := hM.symm ▸ box
    have inBox : U ⊆ Finset.range (M+1) := fun p hp =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (ub p hp))
    exact ⟨U,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr inBox,uth,umin⟩,uS⟩
  obtain ⟨A,hA⟩ := finite_support_uniformization E (padicValNat 2) F hs localCore covers
  refine ⟨A,?_⟩
  intro n hn hsq S mem large thin h4 h3 h5 h7 h19 allN h16 h64 h31 small h223 h607 h48 thick count h128 h274 h137 hres4 hres8 hres32 hres256
  exact hA n S ⟨hn, hsq, mem, large, thin, h4, h3, h5, h7, h19, allN, h16, h64, h31, small, h223, h607, h48, thick, count, h128, h274, h137, hres4, hres8, hres32, hres256⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3
