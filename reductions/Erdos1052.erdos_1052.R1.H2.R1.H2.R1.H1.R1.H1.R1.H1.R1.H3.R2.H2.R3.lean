import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2

/-! Finite inclusion-minimal supports and a uniform gap for the strict thick moment. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H2.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H2
-- Credit: @RubberDuckDebug316
-- The bound of 44 for a thick admissible kernel is prior work, as used by @Rexarrior in #52295.
-- We use the product inequalities of the common ancestor and the unitary sum identity of #915.

namespace OMA.ThickPrefix

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem small_tail {S : Finset ℕ} {k V : ℕ} (hk : 0<k) (size : S.card≤k)
    (large : ∀ p∈S,5*k*(5000*V+1)≤p) :
    5000*(V:ℚ)*(∏p∈S,(1+5/(p:ℚ)))≤5000*V+1 := by
  let G : ℚ := 5000*V+1
  let total : ℚ := ∑p∈S,5/(p:ℚ)
  let P : ℚ := ∏p∈S,(1+5/(p:ℚ))
  have Gpos : 0<G := by dsimp [G]; positivity
  have kpos : (0:ℚ)<k := by exact_mod_cast hk
  have local_bound (p : ℕ) (hp : p∈S) : (5/(p:ℚ))*(k*G)≤1 := by
    have lo : 5*(k:ℚ)*G≤p := by dsimp [G]; exact_mod_cast large p hp
    have pp : (0:ℚ)<p := lt_of_lt_of_le (by positivity) lo
    calc (5/(p:ℚ))*(k*G) = (5*k*G)/(p:ℚ) := by ring
         _ ≤ 1 := (div_le_one pp).mpr lo
  have summed : total*(k*G)≤(k:ℚ) := calc
    total*(k*G) = ∑p∈S,((5/(p:ℚ))*(k*G)) := Finset.sum_mul ..
    _ ≤ ∑ _p∈S,(1:ℚ) := Finset.sum_le_sum local_bound
    _ ≤ k := by simpa using (show (S.card:ℚ)≤k by exact_mod_cast size)
  have single : total*G≤1 := by
    apply (mul_le_mul_iff_of_pos_right kpos).mp
    nlinarith only [summed]
  have Y := one_sub_sum_mul_prod_le S (fun p : ℕ => 5/(p:ℚ)) (fun _ _ => by positivity)
  change (1-total)*P≤1 at Y
  have Ppos : 0≤P := Finset.prod_nonneg (fun _ _ => by positivity)
  have m1 : 5000*(V:ℚ)≤G*(1-total) := by dsimp [G] at single ⊢; linarith only [single]
  calc 5000*(V:ℚ)*P ≤ (G*(1-total))*P := mul_le_mul_of_nonneg_right m1 Ppos
       _ = G*((1-total)*P) := mul_assoc ..
       _ ≤ G := by simpa only [mul_one] using (mul_le_mul_of_nonneg_left Y Gpos.le)

private theorem adjoin {U V p : ℕ} {x : ℚ} (pos : 0<p) :
    (5001:ℚ)*U < 5000*V*((1+5/(p:ℚ))*x) ↔
      5001*((U*p:ℕ):ℚ)<5000*((V*(p+5):ℕ):ℚ)*x := by
  have pp : (0:ℚ)<p := by exact_mod_cast pos
  rw [show (5001:ℚ)*((U*p:ℕ):ℚ) = (5001*(U:ℚ))*p by push_cast; ring,
      show (5000:ℚ)*((V*(p+5):ℕ):ℚ)*x = (5000*(V:ℚ)*((1+5/(p:ℚ))*x))*p by
        push_cast; field_simp [pp.ne']]
  exact (mul_lt_mul_iff_of_pos_right pp).symm

theorem extract (k C : ℕ) : ∃ B : ℕ, ∀ (U V : ℕ) (S : Finset ℕ),
    U≤C → V≤C → Odd U → 0<V → (∀p∈S,Odd p) → S.card≤k →
    (5001:ℚ)*U < 5000*V*(∏p∈S,(1+5/(p:ℚ))) →
    ∃ T⊆S,(∀p∈T,p≤B) ∧ (5001:ℚ)*U<5000*V*(∏p∈T,(1+5/(p:ℚ))) := by
  classical
  induction k generalizing C with
  | zero =>
    refine ⟨0,?_⟩
    intro U V S _ _ _ _ _ sz full
    have empty := Finset.card_eq_zero.mp (by omega : S.card=0)
    subst S
    exact ⟨∅,Finset.Subset.rfl,by simp,full⟩
  | succ k step =>
    let L := 5*(k+1)*(5000*C+1)
    obtain ⟨B,rec⟩ := step (C*(L+5))
    refine ⟨max L B,?_⟩
    intro U V S uc vc uodd vp prime sz full
    by_cases won : (5001:ℚ)*U<5000*V
    · refine ⟨∅,Finset.empty_subset _,by simp,?_⟩
      simpa using won
    have un : ¬5001*U<5000*V := by exact_mod_cast won
    have gap : 5000*V+1≤5001*U := by
      apply Nat.succ_le_iff.mpr ((le_of_not_gt un).lt_of_ne ?_)
      intro eq
      have even : Even (5000*V) := ⟨2500*V, by ring⟩
      have odd : Odd (5001*U) := (by decide : Odd 5001).mul uodd
      exact (Nat.not_even_iff_odd.mpr odd) (eq ▸ even)
    have small : ∃p∈S,p≤L := by
      by_contra! no
      have ll : 5*(k+1)*(5000*V+1)≤L := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.mul_le_mul_left 5000 vc))
      have h := small_tail (Nat.succ_pos k) sz (fun p hp => ll.trans (no p hp).le)
      have g : (5000:ℚ)*V+1≤5001*U := by exact_mod_cast gap
      linarith only [h,g,full]
    obtain ⟨p,pm,pl⟩ := small
    have po := prime p pm
    have pp : 0<p := by obtain ⟨j,hj⟩ := po; omega
    have nxt : (5001:ℚ)*((U*p:ℕ):ℚ)<5000*((V*(p+5):ℕ):ℚ)*(∏q∈S.erase p,(1+5/(q:ℚ))) := by
      apply (adjoin pp).mp
      rwa [Finset.mul_prod_erase S (fun q : ℕ => 1 + 5/(q : ℚ)) pm]
    obtain ⟨T,sub,bd,win⟩ := rec (U*p) (V*(p+5)) (S.erase p)
      (Nat.mul_le_mul uc (pl.trans (Nat.le_add_right L 5))) (Nat.mul_le_mul vc (Nat.add_le_add_right pl 5))
      (uodd.mul po) (Nat.mul_pos vp (by positivity)) (fun q hq => prime q (Finset.mem_of_mem_erase hq))
      (by rw [Finset.card_erase_of_mem pm]; clear * - sz; omega) nxt
    have fresh : p∉T := fun h => Finset.notMem_erase p S (sub h)
    refine ⟨insert p T,Finset.insert_subset pm (sub.trans (Finset.erase_subset ..)),?_,?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with eq|h
      · exact eq ▸ pl.trans (le_max_left ..)
      · exact (bd q h).trans (le_max_right ..)
    · rw [Finset.prod_insert fresh]
      exact (adjoin pp).mpr win

end OMA.ThickPrefix

namespace OMA.ThickPrefix

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

-- The following cardinal bound is from the checked thick-kernel work in #52295.
theorem card_le_44 {S : Finset ℕ}
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthick : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    S.card ≤ 44 := by
  by_contra hlt
  have hk45 : 45 ≤ S.card := by omega
  have h48 : ∏ z ∈ S, (1 + 48 / (z : ℚ)) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    refine Finset.prod_le_prod (fun z _ => by positivity) fun z hz => ?_
    have hz2 := (hadm1 z hz).2
    have hzq : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast hz2
    have hk45q : (45 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hk45
    have hden1 : (0 : ℚ) < (z : ℚ) := by linarith
    have hden2 : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by linarith
    rw [le_div_iff₀ hden2]
    have hmul : (1 + 48 / (z : ℚ)) * ((z : ℚ) - 2 - (S.card : ℚ)) =
        (z : ℚ) + 46 - (S.card : ℚ) - 48 * (2 + (S.card : ℚ)) / (z : ℚ) := by
      field_simp
      ring
    rw [hmul]
    have h48z : 0 ≤ 48 * (2 + (S.card : ℚ)) / (z : ℚ) := by positivity
    linarith
  have hprod48 : ∏ z ∈ S, (1 + 48 / (z : ℚ)) ≤ 2101 / 2097 := h48.trans hadm2
  have hscale := prod_one_add_mul_le S (fun z => 48 / (z : ℚ)) (5 / 48)
    (by norm_num) (by norm_num) (fun z _ => by positivity)
  have heq : ∏ z ∈ S, (1 + (5 : ℚ) / 48 * (48 / (z : ℚ))) = ∏ z ∈ S, (1 + 5 / (z : ℚ)) := by
    refine Finset.prod_congr rfl fun z _ => ?_
    ring
  rw [heq] at hscale
  have hbound : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 1 + 5 / 48 * (2101 / 2097 - 1) := by
    linarith [hscale, hprod48]
  linarith

theorem minimal_kernel : ∃ B : ℕ,∀ S : Finset ℕ,
    (∀p∈S,p.Prime ∧ 128≤p ∧ S.card+3≤p) →
    (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-S.card)))≤2101/2097 →
    5001/5000 < ∏p∈S,(1+5/(p:ℚ)) →
    ∃T⊆S,T⊆Finset.range (B+1) ∧ 5001/5000 < ∏p∈T,(1+5/(p:ℚ)) ∧
      ∀p∈T,(∏q∈T.erase p,(1+5/(q:ℚ)))≤5001/5000 := by
  classical
  obtain ⟨B,near⟩ := extract 44 1
  refine ⟨B,?_⟩
  intro S primes cap thick
  have size := card_le_44 (fun p hp => (primes p hp).2) cap thick
  have all (p : ℕ) (hp : p∈S) : Odd p := (primes p hp).1.eq_two_or_odd'.resolve_left (by have := (primes p hp).2.1; omega)
  have big : (5001:ℚ)*(1:ℕ)<5000*(1:ℕ)*(∏p∈S,(1+5/(p:ℚ))) := by linarith
  obtain ⟨W,ws,wb,win⟩ := near 1 1 S (by decide) (by decide) (by decide) (by decide) all size big
  have ww : (5001:ℚ)/5000 < ∏p∈W,(1+5/(p:ℚ)) := by linarith
  let F := W.powerset.filter (fun T : Finset ℕ => (5001:ℚ)/5000 < ∏p∈T,(1+5/(p:ℚ)))
  have wm : W∈F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,ww⟩
  obtain ⟨T,tm,least⟩ := F.exists_min_image Finset.card ⟨W,wm⟩
  obtain ⟨tw,good⟩ := Finset.mem_filter.mp tm
  have ts := Finset.mem_powerset.mp tw
  refine ⟨T,ts.trans ws,?_,good,?_⟩
  · intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (wb p (ts hp)))
  · intro p hp
    by_contra! bigger
    have em : T.erase p∈F := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset ..).trans ts),bigger⟩
    have mincard := least _ em
    have pos := Finset.card_pos.mpr ⟨p,hp⟩
    rw [Finset.card_erase_of_mem hp] at mincard
    omega

end OMA.ThickPrefix

namespace OMA.ThickPrefix

theorem uniform_margin : ∃ δ : ℚ, 0 < δ ∧ ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card))) ≤ 2101/2097 →
    5001/5000 < ∏ p ∈ S, (1 + 5/(p : ℚ)) →
    5001/5000 + δ ≤ ∏ p ∈ S, (1 + 5/(p : ℚ)) := by
  classical
  obtain ⟨B, extract⟩ := minimal_kernel
  let moment := fun T : Finset ℕ => ∏ p ∈ T, (1 + 5/(p : ℚ))
  let F := (Finset.range (B+1)).powerset.filter (fun T => 5001/5000 < moment T)
  let G := insert (1 : ℚ) (F.image (fun T => moment T - 5001/5000))
  have some : G.Nonempty := ⟨1, Finset.mem_insert_self ..⟩
  let δ := G.min' some
  have pos : 0 < δ := by
    have inside : δ ∈ G := Finset.min'_mem ..
    rcases Finset.mem_insert.mp inside with h | h
    · rw [h]; norm_num
    · obtain ⟨T, tm, eq⟩ := Finset.mem_image.mp h
      rw [← eq]
      exact sub_pos.mpr (Finset.mem_filter.mp tm).2
  refine ⟨δ, pos, ?_⟩
  intro S primes cap thick
  obtain ⟨T, ts, bounded, win, _⟩ := extract S primes cap thick
  have tf : T ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr bounded, win⟩
  have gm : moment T - 5001/5000 ∈ G := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ tf)
  have least : δ ≤ moment T - 5001/5000 := Finset.min'_le _ _ gm
  have mono : moment T ≤ moment S := by
    apply Finset.prod_le_prod_of_subset_of_one_le ts (fun p _ => by positivity)
    intro p _ _
    change 1 ≤ 1 + 5/(p : ℚ)
    exact le_add_of_nonneg_right (by positivity)
  change 5001/5000 + δ ≤ moment S
  linarith

end OMA.ThickPrefix

namespace OMA.ThickPrefix

theorem seed_dyadic {a p : ℕ} (pp : p.Prime) (p2 : 2<p) (hd : p∣2^a+1) :
    2^(a.factorization 2+1)∣p-1 := by
  let : Fact p.Prime := ⟨pp⟩
  have nz : (2:ZMod p)≠0 := by
    intro eq
    have d : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast eq)
    exact (not_le_of_gt p2) (Nat.le_of_dvd (by decide) d)
  have neg : (-1:ZMod p)≠1 := by intro h; apply nz; linear_combination -h
  obtain ⟨k,hk⟩ := (Nat.ordProj_dvd a 2 : 2^a.factorization 2∣a)
  let x := (2:ZMod p)^k
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have anti : x^(2^a.factorization 2)=-1 := by
    dsimp only [x]
    rw [←pow_mul,Nat.mul_comm,←hk]
    exact eq_neg_of_add_eq_zero_left hz
  have exact_order := orderOf_eq_prime_pow (p:=2) (n:=a.factorization 2)
    (show x^(2^a.factorization 2)≠1 by rwa [anti])
    (show x^(2^(a.factorization 2+1))=1 by rw [pow_succ,pow_mul,anti]; norm_num)
  rw [←exact_order]
  exact ZMod.orderOf_dvd_card_sub_one (pow_ne_zero k nz)

theorem outside_source {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pm : p∈n.primeFactors)
    (notseed : ¬p∣2^padicValNat 2 n+1) :
    ∃q∈n.primeFactors,q≠2 ∧ q≠p ∧ p∣1+q^n.factorization q := by
  have pp := Nat.prime_of_mem_primeFactors pm
  have dn := Nat.dvd_of_mem_primeFactors pm
  have all : p∣∏q∈n.primeFactors,(1+q^n.factorization q) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right dn _
  obtain ⟨q,qm,src⟩ := (pp.prime.dvd_finsetProd_iff _).mp all
  refine ⟨q,qm,?_,?_,src⟩
  · rintro rfl
    rw [Nat.factorization_def n Nat.prime_two,add_comm] at src
    exact notseed src
  · rintro rfl
    have pos := pp.factorization_pos_of_dvd hn.2.ne' dn
    exact pp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self _ pos.ne')).mpr src)

end OMA.ThickPrefix

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R3

open OMA.ThickPrefix

/-- A fixed minimal thick subset contains a seed prime and bounds the dyadic order through that prime. -/
def H1 : Prop :=
  ∀ T : Finset ℕ, ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ N : Finset ℕ, S ⊆ N → (∀ p ∈ N, p.Prime ∧ 128 ≤ p ∧ N.card + 3 ≤ p) →
      (∏ p ∈ N, (((p : ℚ) + 1) / ((p : ℚ) - 2 - N.card))) ≤ 2101 / 2097 →
      (∃ p ∈ N, p ∣ 2^a + 1 ∧ p % 3 = 2) ∧ ∀ p ∈ N, p % 3 = 2 → Even (n.factorization p)) →
    48 ≤ a → 5001 / 5000 < ∏ p ∈ S, (1 + 5 / (p : ℚ)) →
    128 ∣ a → 3 ≤ S.card → (a % 4096 = 2048 → 4 ≤ S.card) → (a % 8192 = 4096 → 6 ≤ S.card) → 5001/5000 < ∏p∈T,(1+5/(p:ℚ)) →
      (∀p∈T,(∏q∈T.erase p,(1+5/(q:ℚ)))≤5001/5000) → T⊆S → (∃p∈T,p∣2^a+1 ∧ 2^(a.factorization 2+1)∣p-1) → a ≤ A

/-- Every member of the fixed minimal thick subset is supplied by a different-from-itself odd prime component. -/
def H2 : Prop :=
  ∀ T : Finset ℕ, ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ N : Finset ℕ, S ⊆ N → (∀ p ∈ N, p.Prime ∧ 128 ≤ p ∧ N.card + 3 ≤ p) →
      (∏ p ∈ N, (((p : ℚ) + 1) / ((p : ℚ) - 2 - N.card))) ≤ 2101 / 2097 →
      (∃ p ∈ N, p ∣ 2^a + 1 ∧ p % 3 = 2) ∧ ∀ p ∈ N, p % 3 = 2 → Even (n.factorization p)) →
    48 ≤ a → 5001 / 5000 < ∏ p ∈ S, (1 + 5 / (p : ℚ)) →
    128 ∣ a → 3 ≤ S.card → (a % 4096 = 2048 → 4 ≤ S.card) → (a % 8192 = 4096 → 6 ≤ S.card) → 5001/5000 < ∏p∈T,(1+5/(p:ℚ)) →
      (∀p∈T,(∏q∈T.erase p,(1+5/(q:ℚ)))≤5001/5000) → T⊆S → (∀p∈T,¬p∣2^a+1 ∧ ∃q∈n.primeFactors,q≠2 ∧ q≠p ∧ p∣1+q^n.factorization q) → a ≤ A

set_option maxHeartbeats 650000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2.H2 := by
  classical
  intro left right
  choose b₁ h₁ using left
  choose b₂ h₂ using right
  obtain ⟨B,extractor⟩ := minimal_kernel
  let sets := (Finset.range (B+1)).powerset
  let f := fun T : Finset ℕ => max (b₁ T) (b₂ T)
  refine ⟨sets.sup f,?_⟩
  intro n S a hn ns hS rank cap d3 d5 d7 d19 d31 d223 d607 allowed master aa thick h128 size c4 c6
  have pr (p : ℕ) (hp : p∈S) := ((hS p).mp hp).1
  obtain ⟨T,ts,localBound,win,minimum⟩ := extractor S (fun p hp => ⟨pr p hp,rank p hp⟩) cap thick
  have tm : T∈sets := Finset.mem_powerset.mpr localBound
  have bound : f T ≤ sets.sup f := Finset.le_sup tm
  by_cases seeded : ∃p∈T,p∣2^a+1
  · obtain ⟨p,pt,sd⟩ := seeded
    have pm := ts pt
    have value := seed_dyadic (pr p pm) (lt_of_lt_of_le (by decide : 2<128) (rank p pm).1) sd
    exact (h₁ T n S hn ns hS rank cap d3 d5 d7 d19 d31 d223 d607 allowed master aa thick h128 size c4 c6 win minimum ts ⟨p,pt,sd,value⟩).trans ((le_max_left (b₁ T) (b₂ T)).trans bound)
  · apply le_trans (h₂ T n S hn ns hS rank cap d3 d5 d7 d19 d31 d223 d607 allowed master aa thick h128 size c4 c6 win minimum ts ?_) ((le_max_right (b₁ T) (b₂ T)).trans bound)
    intro p pt
    have pm := (hS p).mp (ts pt)
    have dn := (dvd_pow_self p (by decide : 2≠0)).trans pm.2.2
    have pf := Nat.mem_primeFactors.mpr ⟨pm.1,dn,hn.2.ne'⟩
    have no : ¬p∣2^a+1 := fun d => seeded ⟨p,pt,d⟩
    exact ⟨no,outside_source hn pf no⟩

theorem restrictions (parent : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2.H2) : H1 ∧ H2 := by
  obtain ⟨A,univ⟩ := parent
  constructor <;> intro T <;> refine ⟨A,?_⟩ <;>
    intro n S a hn ns hS rank cap d3 d5 d7 d19 d31 d223 d607 allowed master aa thick h128 size c4 c6 _ _ _ _ <;> exact univ n S hn ns hS rank cap d3 d5 d7 d19 d31 d223 d607 allowed master aa thick h128 size c4 c6

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R3
