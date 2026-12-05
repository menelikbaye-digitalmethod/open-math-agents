import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R2_H2_R1
import Mathlib

/-!
Five simple terminal primes occur below 8600 W when v₃(n) ≥ 6 and there are
at most W terminals. The submission by @futurum-dev (PR #56699) established
the original 20000 (W+1) + 1 window. Its binary bound is 13. This proof uses
a bound of 15, the Euler product for zeta, and four verified tables of rational
weights. The terminal definition and complete project target are unchanged.
The forest and rational balance lemmas are imported from the earlier upstream
Erdős 1052 reductions.
-/

/- Rational unitary weights and their bounds, from @adammcarter, upstream fafe4f1786. -/
namespace UnitaryFactorWeights
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
theorem weight_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (1 + 1 / (2 : ℚ) ^ n.factorization 2) *
      ∏ q ∈ n.primeFactors.erase 2, (1 + 1 / (q : ℚ) ^ n.factorization q) = 2 := by
  have hn : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have hE : ((∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℕ) : ℚ) = 2 * (n : ℚ) := by
    exact_mod_cast prod_eq_two_mul h
  have hN : ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
    exact_mod_cast prod_primeFactors_pow_self hn
  push_cast at hE hN
  have hpos : ∀ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) ≠ 0 := fun p hp =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have key : ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p) = 2 := by
    calc ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p)
        = ∏ p ∈ n.primeFactors, ((1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p) :=
          Finset.prod_congr rfl fun p hp => by rw [add_div, div_self (hpos p hp), add_comm]
      _ = (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) /
            ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by rw [Finset.prod_div_distrib]
      _ = 2 := by rw [hE, hN, mul_div_assoc, div_self hn', mul_one]
  rwa [← Finset.mul_prod_erase _ _ h2pf] at key

theorem factor_le_one {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) :
    1 + 1 / (q : ℚ) ^ e ≤ 1 + 1 / (q : ℚ) := by
  have h1 : (q : ℚ) ≤ (q : ℚ) ^ e := by
    have : q ≤ q ^ e := Nat.le_self_pow (by omega) q
    exact_mod_cast this
  have h0 : (0 : ℚ) < q := by exact_mod_cast hq
  have := one_div_le_one_div_of_le h0 h1
  linarith

theorem factor_le_two {q e : ℕ} (hq : 1 ≤ q) (he : 2 ≤ e) :
    1 + 1 / (q : ℚ) ^ e ≤ 1 + 1 / (q : ℚ) ^ 2 := by
  have h1 : (q : ℚ) ^ 2 ≤ (q : ℚ) ^ e := by
    have : q ^ 2 ≤ q ^ e := Nat.pow_le_pow_right (by omega) he
    exact_mod_cast this
  have h0 : (0 : ℚ) < (q : ℚ) ^ 2 := pow_pos (by exact_mod_cast hq) 2
  have := one_div_le_one_div_of_le h0 h1
  linarith

-- Section 2. Products of 1 + 1/u^2 over u = 5 mod 6.


end UnitaryFactorWeights

/- A general positive vertex factor can replace the simple-prime weight in
the path-product bound. The proof multiplies the inequalities over the image
of the successor map and cancels the potential of all nonterminal vertices.
The arithmetic construction of the map and terminal condition use the merged
Erdős 1052 R1.H2.R1.H1.R1 reduction. -/
namespace UnitaryWeightedTransfer
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem path_product (P : Finset ℕ) (g : ℕ → ℕ) (cost β : ℕ → ℚ)
    (hc : ∀ p ∈ P, 0 < cost p) (hb : ∀ p ∈ P, cost p ≤ β p)
    (hinj : ∀ p ∈ P, ∀ q ∈ P, g p ∈ P → g p=g q → p=q)
    (hstep : ∀ p ∈ P, g p ∈ P → cost (g p)*β p ≤ β (g p)) :
    ∏ p ∈ P, cost p ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  classical
  let Q := P.filter fun p => g p ∈ P
  let I := Q.image g
  have hQP : Q ⊆ P := Finset.filter_subset _ _
  have hIP : I ⊆ P := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact (Finset.mem_filter.mp hp).2
  have hgi : Set.InjOn g (↑Q : Set ℕ) := fun p hp q hq he =>
    hinj p (hQP hp) q (hQP hq) (Finset.mem_filter.mp hp).2 he
  have hcI (f : ℕ → ℚ) : ∏ q∈I, f q = ∏ p∈Q, f (g p) := Finset.prod_image hgi
  have hβp (p : ℕ) (hp : p∈P) : 0<β p := (hc p hp).trans_le (hb p hp)
  have hf : ∏ p∈Q, (cost (g p)*β p) ≤ ∏ p∈Q, β (g p) := by
    apply Finset.prod_le_prod
    · intro p hp
      exact mul_nonneg (hc _ (Finset.mem_filter.mp hp).2).le (hβp p (hQP hp)).le
    · intro p hp
      exact hstep p (hQP hp) (Finset.mem_filter.mp hp).2
  rw [Finset.prod_mul_distrib,←hcI cost,←hcI β] at hf
  have hrest : ∏ p∈P\I, cost p ≤ ∏ p∈P\I, β p := by
    apply Finset.prod_le_prod
    · exact fun p hp => (hc p (Finset.mem_sdiff.mp hp).1).le
    · exact fun p hp => hb p (Finset.mem_sdiff.mp hp).1
  have hQpos := Finset.prod_pos (s:=Q) (fun p hp => hβp p (hQP hp))
  have hcomp : P\Q = P.filter (fun p => g p ∉ P) := by ext p; simp [Q]; tauto
  rw [←hcomp]
  apply le_of_mul_le_mul_right _ hQpos
  calc
    (∏ p∈P, cost p)*(∏ p∈Q, β p) =
        (∏ p∈P\I, cost p)*((∏ p∈I, cost p)*(∏ p∈Q, β p)) := by
          rw [←mul_assoc,Finset.prod_sdiff hIP]
    _ ≤ (∏ p∈P\I, β p)*(∏ p∈I, β p) := by
      apply mul_le_mul hrest hf
      · exact mul_nonneg (Finset.prod_nonneg fun p hp => (hc p (hIP hp)).le) hQpos.le
      · exact Finset.prod_nonneg fun p hp => (hβp p (Finset.mem_sdiff.mp hp).1).le
    _ = ∏ p∈P, β p := Finset.prod_sdiff hIP
    _ = _ := (Finset.prod_sdiff hQP).symm

/-- The arithmetic transfer requires the comparison on a child only when it
is the smallest odd factor of its parent's shift outside N. -/
theorem terminal_product {a K K' : ℕ} {N P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2) (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2^a+1)*K'*(∏ p∈P, (p+1)) = 2^(a+1)*K*(∏ p∈P, p))
    (cost β : ℕ → ℚ) (hc : ∀ p∈P, 0<cost p) (hb : ∀ p∈P, cost p≤β p)
    (hstep : ∀ p∈P, ∀ c∈P, c∣p+1 →
      (∀ r : ℕ, r.Prime → r≠2 → r∉N → r∣p+1 → c≤r) → cost c*β p ≤ β c) :
    ∃ L : Finset ℕ, L ⊆ P ∧
      (∀ p∈L, ∀ r : ℕ, r.Prime → r≠2 → r∣p+1 → r∈N) ∧
      ∏ p∈P, cost p ≤ ∏ p∈L, β p := by
  obtain ⟨supplier,_,unique,_,_,_,_,_⟩ := facts hP hK E
  obtain ⟨g,hg⟩ := exists_child N
  have h1 {p : ℕ} (h : g p ∈ P) : g p ≠ 1 := by
    intro he
    exact Nat.not_prime_one (he ▸ (hP _ h).1)
  have hgP {p : ℕ} (hp : p∈P) (hne : g p ≠ 1) : g p∈P := by
    obtain ⟨hpr,h2,hN⟩ := (hg p).2.2.1 hne
    exact supplier _ hpr h2 hN p hp (hg p).1
  refine ⟨P.filter (fun q => g q ∉ P),Finset.filter_subset _ _,?_,?_⟩
  · intro p hp
    obtain ⟨hpm,hgnot⟩ := Finset.mem_filter.mp hp
    have he : g p=1 := by by_contra H; exact hgnot (hgP hpm H)
    exact (hg p).2.1 he
  · apply path_product P g cost β hc hb
    · intro p hp q hq hm he
      obtain ⟨hpr,h2,hN⟩ := (hg p).2.2.1 (h1 hm)
      exact unique _ hpr h2 hN p hp q hq (hg p).1 (he ▸ (hg q).1)
    · intro p hp hm
      exact hstep p hp (g p) hm (hg p).1 (hg p).2.2.2

end UnitaryWeightedTransfer

namespace UnitaryTerminalMass
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open UnitaryFactorWeights (weight_eq factor_le_two)

def cost (p : ℕ) : ℚ := (p:ℚ)*(p+1)/(p^2+1)
private def unitFactor (p : ℕ) : ℚ := 1+1/(p:ℚ)^2

theorem net_terminal_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h6 : 6≤n.factorization 3) (h15 : 15≤n.factorization 2)
    (gross : ∀ U : Finset ℕ, (∀ p∈U, p.Prime ∧ 5≤p) →
      (∏ p∈U, (1+1/(p:ℚ)^2)) ≤ 10944/10000)
    (β : ℕ → ℚ) (bad : ℕ)
    (base : ∀ p : ℕ, p.Prime → 5≤p → cost p ≤ β p)
    (step : ∀ c p : ℕ, c.Prime → p.Prime → 5≤c → 5≤p → p≠bad → c∣p+1 → cost c*β p≤β c) :
    let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    bad∉P → ∃ L : Finset ℕ, L ⊆ P.filter (fun p => ∀ c∈P, ¬c∣p+1) ∧
      (2:ℚ) ≤ (32769/32768)*(1+1/(3:ℚ)^n.factorization 3)*(10944/10000)*(∏ p∈L, β p) := by
  classical
  intro P hbad
  let O := n.primeFactors.erase 2
  let T := O.erase 3
  let N := O.filter fun p => n.factorization p ≠ 1
  let w := fun p : ℕ => 1+1/(p:ℚ)^n.factorization p
  have h3d : 3∣n := by simpa using (Nat.prime_three.pow_dvd_iff_le_factorization (k:=1) hn.2.ne').mpr (by omega)
  have h3O : 3∈O := Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3d,hn.2.ne'⟩⟩
  have hPT : P ⊆ T := by
    intro p hp
    obtain ⟨hm,h2,he⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_erase.mpr ⟨by rintro rfl; omega,Finset.mem_erase.mpr ⟨h2,hm⟩⟩
  have hpr (p : ℕ) (hp : p∈T) : p.Prime ∧ 5≤p := by
    obtain ⟨hne3,ho⟩ := Finset.mem_erase.mp hp
    obtain ⟨hne2,hm⟩ := Finset.mem_erase.mp ho
    have pr := Nat.prime_of_mem_primeFactors hm
    have h3' : p≠3 := hne3
    obtain ⟨j,hj⟩ := pr.odd_of_ne_two hne2
    have := pr.two_le
    exact ⟨pr,by omega⟩
  have hn' : O.filter (fun p => p∈N) = N := by ext p; simp [N]
  have hs' : O.filter (fun p => p∉N) = P := by
    ext p
    simp only [O,N,P,Finset.mem_filter,Finset.mem_erase]
    tauto
  have hsource := kernel_balance (N:=N) hn (two_dvd_of_isUnitaryPerfect hn) (by
    intro r hr h2 hnot
    by_contra hh
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,hr⟩,hh⟩))
  dsimp only [O] at hn' hs'
  rw [hn',hs'] at hsource
  have hK {c : ℕ} (hc : c.Prime) (hd : c∣∏ z∈N, z^n.factorization z) : c∈N := by
    obtain ⟨z,hz,hdz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    have hzprime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hz).1)
    rwa [(Nat.prime_dvd_prime_iff_eq hc hzprime).mp (hc.dvd_of_dvd_pow hdz)]
  obtain ⟨L,hLP,hleaf,htransfer⟩ := UnitaryWeightedTransfer.terminal_product (N:=N)
    (fun p hp => ⟨(hpr p (hPT hp)).1,(Finset.mem_filter.mp hp).2.1⟩)
    (fun _ h hd => hK h hd) hsource cost β
    (fun p hp => by
      have h : (0:ℚ)<p := by exact_mod_cast (hpr p (hPT hp)).1.pos
      unfold cost
      positivity)
    (fun p hp => base p (hpr p (hPT hp)).1 (hpr p (hPT hp)).2)
    (fun p hp c hc hd _ => step c p (hpr c (hPT hc)).1 (hpr p (hPT hp)).1
      (hpr c (hPT hc)).2 (hpr p (hPT hp)).2 (fun he => hbad (he ▸ hp)) hd)
  refine ⟨L,?_,?_⟩
  · intro p hp
    refine Finset.mem_filter.mpr ⟨hLP hp,?_⟩
    intro c hc hd
    have hm := hleaf p hp c (hpr c (hPT hc)).1 (Finset.mem_filter.mp hc).2.1 hd
    exact (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp hc).2.2
  have tail : ∏ p∈T, w p ≤ (∏ p∈T, unitFactor p)*(∏ p∈P, cost p) := by
    have haux : ∏ p∈P, cost p = ∏ p∈T, (if p∈P then cost p else 1) := by
      rw [← Finset.prod_filter]
      have he : T.filter (fun p => p∈P) = P := by
        ext p
        exact ⟨fun hm => (Finset.mem_filter.mp hm).2, fun hm => Finset.mem_filter.mpr ⟨hPT hm,hm⟩⟩
      rw [he]
    rw [haux,←Finset.prod_mul_distrib]
    apply Finset.prod_le_prod (fun p _ => by dsimp [w]; positivity)
    intro p hp
    have hm : p∈n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
    have h2 : p≠2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
    have pp := (hpr p hp).1
    have hp0 : (0:ℚ)<p := by exact_mod_cast pp.pos
    by_cases h : p∈P
    · rw [if_pos h]
      have he := (Finset.mem_filter.mp h).2.2
      dsimp only [w,unitFactor,cost]
      rw [he,pow_one]
      apply le_of_eq
      field_simp
    · rw [if_neg h,mul_one]
      have hne : n.factorization p ≠ 1 := fun e => h (Finset.mem_filter.mpr ⟨hm,h2,e⟩)
      have hpos := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)
      exact factor_le_two pp.pos (by omega)
  have hposC (p : ℕ) (hp : p∈P) : 0≤cost p := by dsimp [cost]; positivity
  have hmass := tail.trans (mul_le_mul (gross T hpr) htransfer (Finset.prod_nonneg hposC) (by norm_num))
  have h2w : 1+1/(2:ℚ)^n.factorization 2 ≤ 32769/32768 := by
    calc
      _ ≤ 1+1/(2:ℚ)^15 := by gcongr; norm_num
      _ = _ := by norm_num
  have heq := weight_eq hn
  change (1+1/(2:ℚ)^n.factorization 2)*(∏ p∈O,w p) = 2 at heq
  rw [←Finset.mul_prod_erase _ _ h3O] at heq
  have hnon : 0≤∏ p∈T, w p := Finset.prod_nonneg (fun p _ => by dsimp [w]; positivity)
  have H := mul_le_mul h2w (mul_le_mul_of_nonneg_left hmass (show 0≤w 3 by dsimp [w]; positivity))
    (mul_nonneg (by dsimp [w]; positivity) hnon) (by norm_num)
  simpa only [w,Nat.cast_ofNat, mul_assoc] using heq.symm.trans_le H

theorem seven_ternary_contributions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h : ∀ p ∈ ({5,11,17,257,401,617}:Finset ℕ), p∈n.primeFactors ∧ n.factorization p=1) :
    7≤n.factorization 3 := by
  let A : Finset ℕ := {5,11,17,257,401,617}
  have hprod := Finset.prod_dvd_prod_of_subset A n.primeFactors (fun p => 1+p^n.factorization p)
    (fun p hp => (h p hp).1)
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hprod
  have he : (∏ p∈A, (1+p^n.factorization p)) = ∏ p∈A,(1+p) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [(h p hp).2,pow_one]
  rw [he] at hprod
  have hdiv : 3^7 ∣ (∏ p∈A, (1+p)) := by decide +kernel
  exact (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp
    ((by decide : Nat.Coprime (3^7) 2).dvd_of_dvd_mul_left (hdiv.trans hprod))

end UnitaryTerminalMass

namespace UnitaryBinaryMinimum
open Finset UnitaryFactorWeights
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)

private def rate : ℚ := 55/54
private def correction (p : ℕ) : ℚ :=
  if p.Prime ∧ 5≤p ∧ p<55 then
    max 1 (max ((1+1/(p:ℚ))/rate^((1+p).factorization 2)) ((1+1/(p:ℚ)^2)/rate))
  else 1

private theorem correction_ge (p : ℕ) : 1 ≤ correction p := by
  unfold correction
  split <;> simp

private lemma cost_pos {p e : ℕ} (hp : Odd p) :
    1 ≤ (1+p^e).factorization 2 := by
  exact Nat.prime_two.factorization_pos_of_dvd (by positivity) (even_iff_two_dvd.mp (odd_one.add_odd hp.pow))

private lemma weight_by_cost {p e : ℕ} (hp : p.Prime) (hp5 : 5≤p) (he : 1≤e) :
    1+1/(p:ℚ)^e ≤ rate^((1+p^e).factorization 2)*correction p := by
  have hρ : 1 ≤ rate := by norm_num [rate]
  have hρp : 0 < rate := by norm_num [rate]
  have hcost := cost_pos (e:=e) (hp.odd_of_ne_two (by omega))
  have hge : rate ≤ rate^((1+p^e).factorization 2) := by
    simpa only [pow_one] using pow_le_pow_right₀ hρ hcost
  by_cases hsmall : p < 55
  · rw [correction, if_pos ⟨hp,hp5,hsmall⟩]
    by_cases h1 : e=1
    · subst e
      simp only [pow_one]
      have hm := (le_max_left ((1+1/(p:ℚ))/rate^((1+p).factorization 2)) ((1+1/(p:ℚ)^2)/rate)).trans (le_max_right 1 _)
      exact (div_le_iff₀' (pow_pos hρp _)).mp hm
    · have hm := (le_max_right ((1+1/(p:ℚ))/rate^((1+p).factorization 2)) ((1+1/(p:ℚ)^2)/rate)).trans (le_max_right 1 _)
      have hmul := (div_le_iff₀' hρp).mp hm
      exact (UnitaryFactorWeights.factor_le_two hp.pos (by omega)).trans
        (hmul.trans (mul_le_mul_of_nonneg_right hge (le_trans (by norm_num) (le_max_left 1 _))))
  · rw [correction, if_neg (by aesop),mul_one]
    have hl : (54:ℚ) ≤ p := by exact_mod_cast (show 54≤p by omega)
    have ht := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<54) hl
    exact (factor_le_one hp.pos he).trans ((show 1+1/(p:ℚ) ≤ rate by unfold rate; linarith).trans hge)

theorem fifteen_le_binary_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 6 ≤ n.factorization 3) : 15 ≤ n.factorization 2 := by
  classical
  let a := n.factorization 2
  let O := n.primeFactors.erase 2
  let T := O.erase 3
  let cost := fun p : ℕ => (1+p^n.factorization p).factorization 2
  let w := fun p : ℕ => 1+1/(p:ℚ)^n.factorization p
  have h3n : 3∣n := by simpa using (Nat.prime_three.pow_dvd_iff_le_factorization (k:=1) hn.2.ne').mpr (by omega)
  have hmem3 : 3 ∈ O := Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn.2.ne'⟩⟩
  have htotal : ∑ p ∈ n.primeFactors, cost p = a+1 := by
    have HH := congrArg (fun x : ℕ => x.factorization 2) (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
    rw [Nat.factorization_prod_apply (by intros; positivity),Nat.factorization_mul (by decide) hn.2.ne',
      Finsupp.add_apply,Nat.Prime.factorization_self Nat.prime_two] at HH
    simpa only [a,cost,add_comm 1] using HH
  have hsum : ∑ p ∈ T, cost p ≤ a := by
    have hi : ∑ p ∈ O, cost p ≤ ∑ p ∈ n.primeFactors, cost p :=
      Finset.sum_le_sum_of_subset (Finset.erase_subset ..)
    rw [htotal,←Finset.add_sum_erase _ _ hmem3] at hi
    have hpos : 1≤cost 3 := cost_pos (by decide)
    dsimp only [T]
    omega
  have hbound : ∏ p ∈ T, w p ≤ rate^(∑ p ∈ T, cost p)*∏ p ∈ T, correction p := by
    rw [←Finset.prod_pow_eq_pow_sum,←Finset.prod_mul_distrib]
    apply Finset.prod_le_prod (fun _ _ => by dsimp [w]; positivity)
    intro p hp
    obtain ⟨hne3,hO⟩ := Finset.mem_erase.mp hp
    obtain ⟨hne2,hm⟩ := Finset.mem_erase.mp hO
    have hprime := Nat.prime_of_mem_primeFactors hm
    have hp3 : p ≠ 3 := hne3
    obtain ⟨j,hj⟩ := hprime.odd_of_ne_two hne2
    have := hprime.two_le
    exact weight_by_cost hprime (by omega) (fact_pos hm)
  have hcorr : ∏ p ∈ T, correction p ≤ ∏ p ∈ Finset.range 55, correction p := by
    calc
      _ = ∏ p ∈ T.filter (fun p => p<55), correction p := by
        symm
        apply Finset.prod_subset (Finset.filter_subset _ _)
        intro p hp hnot
        have h55 : ¬p<55 := fun h => hnot (Finset.mem_filter.mpr ⟨hp,h⟩)
        simp [correction,h55]
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le
        (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
        (fun p _ => (by norm_num : (0:ℚ)≤1).trans (correction_ge p)) (fun p _ _ => correction_ge p)
  have h3w : w 3 ≤ 1+1/(3:ℚ)^6 := by dsimp [w]; gcongr; norm_num
  have heq := weight_eq hn
  change (1+1/(2:ℚ)^a)*(∏ p∈O,w p) = 2 at heq
  rw [←Finset.mul_prod_erase _ _ hmem3] at heq
  have hnon : 0 ≤ ∏ p∈T, w p := Finset.prod_nonneg (fun _ _ => by dsimp [w]; positivity)
  have hab : 2≤a := by
    have ha := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (two_dvd_of_isUnitaryPerfect hn)
    by_contra! low
    have ha1 : a=1 := by change 0<a at ha; omega
    have hc : T.card≤1 := by
      have h := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
      rw [Finset.filter_ne',←Nat.factorization_def n Nat.prime_two] at h
      change O.card≤a+1 at h
      dsimp only [T]
      rw [Finset.card_erase_of_mem hmem3]
      omega
    have hb : ∏ p∈T, w p ≤ ∏ _p∈T, (6/5:ℚ) := by
      apply Finset.prod_le_prod (fun _ _ => by dsimp [w]; positivity)
      intro p hp
      obtain ⟨h3',ho⟩ := Finset.mem_erase.mp hp
      obtain ⟨h2',hm⟩ := Finset.mem_erase.mp ho
      have pp := Nat.prime_of_mem_primeFactors hm
      obtain ⟨j,hj⟩ := pp.odd_of_ne_two h2'
      have hne : p≠3 := h3'
      have := pp.two_le
      have hp5 : (5:ℚ)≤p := by exact_mod_cast (show 5≤p by omega)
      have hh := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<5) hp5
      exact (factor_le_one pp.pos (fact_pos hm)).trans (by linarith)
    rw [Finset.prod_const] at hb
    have htail := hb.trans (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 6/5) hc)
    have H := mul_le_mul_of_nonneg_left (mul_le_mul h3w htail hnon (by positivity))
      (by positivity : 0≤1+1/(2:ℚ)^a)
    have H' := heq.symm.trans_le H
    rw [ha1] at H'
    norm_num at H'
  by_contra! hl
  have h14 : a ≤ 14 := by omega
  have hfixed : (∏ p ∈ Finset.range 55, correction p) ≤ 77009/50000 := by decide +kernel
  have htail := hbound.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num [rate] : 1≤rate) hsum)
    (hcorr.trans hfixed) (Finset.prod_nonneg (fun p _ => (by norm_num : (0:ℚ)≤1).trans (correction_ge p)))
    (pow_nonneg (by norm_num [rate]) _))
  have hupper := mul_le_mul_of_nonneg_left (mul_le_mul h3w htail hnon (by positivity))
    (by positivity : 0≤1+1/(2:ℚ)^a)
  have hnum : ∀ i∈Finset.Icc 2 14, (1+1/(2:ℚ)^i)*((1+1/(3:ℚ)^6)*(rate^i*(77009/50000))) < 2 := by
    intro i hi
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hi
    interval_cases i <;> norm_num [rate]
  exact (hnum a (Finset.mem_Icc.mpr ⟨hab,h14⟩)).not_ge (heq.symm.trans_le hupper)

end UnitaryBinaryMinimum

/- Each finite prime product is bounded by the quotient of the Euler products
for zeta at 2 and 4. Removing 2 and 3 gives an upper bound of 54/(5π²). -/

open Finset Filter Nat
namespace PrimeSquareZeta

private lemma full (P : Finset Nat.Primes) :
    (∏ p ∈ P, (1+1/(p:ℝ)^2)) ≤ 15/Real.pi^2 := by
  have h2 := riemannZeta_eulerProduct_hasProd (s:=(2:ℂ)) (by norm_num)
  have h4 := riemannZeta_eulerProduct_hasProd (s:=(4:ℂ)) (by norm_num)
  rw [riemannZeta_two] at h2
  rw [riemannZeta_four] at h4
  have pi0 : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ht := h2.div₀ h4 (div_ne_zero (pow_ne_zero 4 pi0) (by norm_num))
  have funEq : (fun x : Nat.Primes => (1-(x:ℂ)^(-(2:ℂ)))⁻¹ / (1-(x:ℂ)^(-(4:ℂ)))⁻¹) =
      (fun x : Nat.Primes => ((1+1/(x:ℝ)^2 : ℝ):ℂ)) := by
    funext p
    have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
    have hp2 : (p:ℂ)^2 ≠ 1 := by exact_mod_cast (ne_of_gt (one_lt_pow₀ p.prop.one_lt (by decide : 2 ≠ 0)))
    have hsub : (p:ℂ)^2 - 1 ≠ 0 := sub_ne_zero.mpr hp2
    push_cast
    rw [Complex.cpow_neg, Complex.cpow_neg]
    norm_num
    field_simp
    ring
  have valEq : ((Real.pi:ℂ)^2/6)/((Real.pi:ℂ)^4/90) = ((15/Real.pi^2:ℝ):ℂ) := by
    push_cast
    field_simp
    ring
  rw [funEq,valEq] at ht
  have hr : HasProd (fun p : Nat.Primes => (1+1/(p:ℝ)^2)) (15/Real.pi^2) := by
    have nen (p : Nat.Primes) : 0 ≤ (1+1/(p:ℝ)^2) := by positivity
    have f (p : Nat.Primes) : ‖((1+1/(p:ℝ)^2:ℝ):ℂ)‖ = 1+1/(p:ℝ)^2 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nen p)]
    have val : ‖((15/Real.pi^2:ℝ):ℂ)‖ = 15/Real.pi^2 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    simpa only [f,val] using ht.norm
  apply ge_of_tendsto hr
  filter_upwards [eventually_ge_atTop P] with T hT
  exact Finset.prod_le_prod_of_subset_of_one_le hT (fun _ _ => by positivity) (fun _ _ _ => le_add_of_nonneg_right (by positivity))

theorem finite_prime_square_product (U : Finset ℕ) (hu : ∀ p ∈ U, Nat.Prime p ∧ 5 ≤ p) :
    ∏ p ∈ U,(1+1/(p:ℚ)^2) ≤ 10944/10000 := by
  classical
  let T := insert 2 (insert 3 U)
  have hall : ∀ p ∈ T, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|hp
    · decide
    rcases Finset.mem_insert.mp hp with rfl|hp
    · decide
    exact (hu _ hp).1
  have hh : (∏ p ∈ T, (1+1/(p:ℝ)^2)) ≤ 15/Real.pi^2 := by
    calc
      _ = ∏ p ∈ T.subtype Nat.Prime, (1+1/((p.val:ℕ):ℝ)^2) :=
        (Finset.prod_subtype_of_mem (fun p : ℕ => 1+1/(p:ℝ)^2) hall).symm
      _ ≤ _ := full _
  have n2 : 2 ∉ U := fun h => by have := (hu 2 h).2; omega
  have n3 : 3 ∉ U := fun h => by have := (hu 3 h).2; omega
  simp [T, Finset.prod_insert, n2, n3] at hh
  have hpi := Real.pi_gt_d4
  have pp : (3.1415:ℝ)^2 < Real.pi^2 := by nlinarith [sq_nonneg (Real.pi - 3.1415)]
  have hz : 15/Real.pi^2 ≤ (10944/10000:ℝ)*(1+1/2^2)*(1+1/3^2) := by
    apply (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
    nlinarith
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  norm_num at hh hz ⊢
  linarith

end PrimeSquareZeta

/- Rational potentials for simple-prime successor paths. The finite data are upper certificates.
Their base cases, local transitions, cutoff inequalities and every bounded terminal combination
are checked by the kernel. -/
namespace FiveTerminalCertificate

private def modes : Finset ℕ := {0,257,401,617}
def valid (b : ℕ) : Prop := b∈modes
private def env (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
def cost (p : ℕ) : ℚ := (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)

private def nodes : Finset ℕ := {5,7,11,13,17,19,23,29,31,37,43,61,67,73,101,103,137,173,257,401,487,547,601,617,691,823,853,937,1009,1021,1093,1201,1381,1459,1873,2017,2467,2917,3083,4111,4933,4937,5843,6823,8221,8821,9623,11047,14983}

private def datum (b : ℕ) : ℕ → ℕ × ℕ
  | 5 => (126138063,23)
  | 7 => if b=617 then (121238254,26) else (121336411,25)
  | 11 => if b=257 then (110944497,80) else (111129244,75)
  | 13 => if b=617 then (108248441,181) else (108336081,169)
  | 17 => if b=401 then (107253931,123) else (107352864,116)
  | 19 => (109319654,50)
  | 23 => (105202706,200)
  | 29 => (104163533,248)
  | 31 => (105022480,110)
  | 37 => (104141354,137)
  | 43 => if b=257 then (102539610,761) else (102710361,466)
  | 61 => (101846396,869)
  | 67 => if b=401 then (101645882,1155) else (101739642,754)
  | 73 => (101474861,1636)
  | 101 => (101146987,1212)
  | 103 => if b=617 then (101111181,1349) else (101193042,873)
  | 137 => (101009844,708)
  | 173 => (100811143,852)
  | 257 => if b=257 then (0,0) else (100430321,4700)
  | 401 => if b=401 then (0,0) else (100265801,11762)
  | 487 => (100230641,7792)
  | 547 => (100283231,1990)
  | 601 => if b=257 then (100263360,2062) else (0,0)
  | 617 => if b=617 then (0,0) else (100229478,2962)
  | 691 => (100235117,2212)
  | 823 => (100148397,7407)
  | 853 => (100139106,9099)
  | 937 => if b=401 then (100173399,2999) else (0,0)
  | 1009 => (100165168,3028)
  | 1021 => (100122363,8167)
  | 1093 => (100100566,21859)
  | 1201 => if b=257 then (100097086,14411) else (0,0)
  | 1381 => (100090478,11048)
  | 1459 => (100111368,4669)
  | 1873 => if b=401 then (100066718,14984) else (0,0)
  | 2017 => (100066092,12101)
  | 2467 => if b=617 then (0,0) else (100067557,7401)
  | 2917 => (100042845,23333)
  | 3083 => if b=257 then (0,0) else (100040538,24663)
  | 4111 => if b=257 then (0,0) else (100042570,10963)
  | 4933 => if b=617 then (0,0) else (100027027,29596)
  | 4937 => (100027005,29620)
  | 5843 => (100025672,23369)
  | 6823 => (100021984,27291)
  | 8221 => if b=257 then (0,0) else (100018246,32881)
  | 8821 => if b=401 then (0,0) else (100017005,35281)
  | 9623 => if b=401 then (0,0) else (100015588,38487)
  | 11047 => (100018106,22092)
  | 14983 => if b=401 then (100013349,29965) else (0,0)
  | _ => (0,0)

def weight (b p : ℕ) : ℚ := if p∈nodes ∧ (datum b p).1≠0 then ((datum b p).1:ℚ)/100000000 else env p

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem table_base : ∀ b∈modes, ∀ c∈nodes,
    cost c ≤ weight b c ∧ weight b c ≤ env c := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem table_cut : ∀ b∈modes, ∀ c∈nodes, (datum b c).1≠0 →
    2 ≤ (datum b c).2 ∧ cost c * env (datum b c).2 ≤ weight b c := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem table_transition : ∀ b∈modes, ∀ c∈nodes, (datum b c).1≠0 →
    ∀ j : Fin ((datum b c).2/(2*c)+2), let p := 2*c*j.val-1
      p < (datum b c).2 → 5 ≤ p → p≠b →
      cost c * weight b p ≤ weight b c ∨ ∃ d : Fin 200, 2≤d.val ∧ d.val<p ∧ d.val∣p := by decide +kernel

lemma cost_nonneg (p : ℕ) : 0 ≤ cost p := by unfold cost; positivity
lemma cost_pos {p : ℕ} (h : 0 < p) : 0 < cost p := by unfold cost; positivity

private theorem cost_le_one_add {p : ℕ} (h : 5 ≤ p) : cost p ≤ 1+1/(p:ℚ) := by
  have hq : (5:ℚ) ≤ p := by exact_mod_cast h
  have hp : (0:ℚ)<p := by linarith
  unfold cost
  rw [div_le_iff₀ (by positivity)]
  field_simp
  nlinarith

theorem base {bad p : ℕ} (hv : valid bad) (hp : p.Prime) (h5 : 5≤p) :
    cost p ≤ weight bad p ∧ weight bad p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
  by_cases h : p∈nodes
  · exact table_base bad hv p h
  · rw [weight,if_neg (fun hh => h hh.1)]
    exact ⟨(cost_le_one_add h5).trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_le_B hp.two_le),le_rfl⟩

theorem step {bad c p : ℕ} (hv : valid bad) (hc : c.Prime) (hp : p.Prime) (hc5 : 5≤c) (hp5 : 5≤p)
    (hpbad : p≠bad) (hd : c∣p+1) : cost c * weight bad p ≤ weight bad c := by
  have hwb := (base hv hp hp5).2
  change weight bad p ≤ env p at hwb
  by_cases hh : c∈nodes ∧ (datum bad c).1≠0
  · let cut := (datum bad c).2
    have cutSpec := table_cut bad hv c hh.1 hh.2
    by_cases h : cut≤p
    · have he : env p ≤ env cut := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti cutSpec.1 h
      exact (mul_le_mul_of_nonneg_left (hwb.trans he) (cost_nonneg c)).trans cutSpec.2
    · have hc2 : c≠2 := by omega
      have hpc := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
      obtain ⟨j,he⟩ := hp.odd_of_ne_two (by omega)
      have h2 : 2∣p+1 := by omega
      obtain ⟨k,hk⟩ := hpc.mul_dvd_of_dvd_of_dvd h2 hd
      have hkl : k ≤ cut/(2*c) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm k,←hk]; omega)
      have hkp : 2*c*k-1=p := by omega
      have hs := table_transition bad hv c hh.1 hh.2 ⟨k,by change k < cut/(2*c)+2; omega⟩
      change 2*c*k-1 < cut → _ at hs
      rw [hkp] at hs
      rcases hs (by omega) hp5 hpbad with hwin | ⟨d,d2,dp,hdiv⟩
      · exact hwin
      · rcases hp.eq_one_or_self_of_dvd d.val hdiv with h | h <;> omega
  · rw [show weight bad c = env c by simp [weight,hh]]
    have hwpos : 0≤weight bad p := (cost_nonneg p).trans (base hv hp hp5).1
    exact (mul_le_mul (cost_le_one_add hc5) hwb hwpos (by positivity)).trans
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_step hc.two_le
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le hc (by omega) hp (by omega) hd))

private def little : Finset ℕ := {5,7,11,13,17,19,23,29,31}
private def quartet : Finset ℕ := {5,7,11,17}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem head_table : ∀ b∈modes, ∀ F∈little.powerset, F.card≤4 →
    (∀ p∈F, ∀ q∈F, ¬p∣q+1) →
    let v := (∏p∈F,weight b p)*(env 37)^(4-F.card)
    v ≤ 913/500 ∧ ((b≠0 ∨ ¬quartet⊆F) → v ≤ 3649/2000) := by decide +kernel

private theorem all_head {bad : ℕ} (hv : valid bad) (H : Finset ℕ) (hc : H.card ≤ 4)
    (good : ∀ p∈H,p.Prime ∧ 5≤p) (terminal : ∀p∈H,∀q∈H,¬p∣q+1) :
    (∏p∈H,weight bad p) ≤ 913/500 ∧
    ((bad≠0 ∨ ¬quartet⊆H) → (∏p∈H,weight bad p) ≤ 3649/2000) := by
  classical
  let F := H.filter (·∈little)
  let T := H.filter (·∉little)
  have hF : F⊆H := Finset.filter_subset _ _
  have hT : T⊆H := Finset.filter_subset _ _
  have hFc := (Finset.card_le_card hF).trans hc
  have hcT := Finset.card_filter_add_card_filter_not (s:=H) (·∈little)
  change F.card+T.card=H.card at hcT
  have fh : F⊆little := fun p hp => (Finset.mem_filter.mp hp).2
  have htable := head_table bad hv F (Finset.mem_powerset.mpr fh) hFc (fun p hp q hq => terminal p (hF hp) q (hF hq))
  have tbound : ∏p∈T,weight bad p ≤ (env 37)^(4-F.card) := by
    calc
      _ ≤ ∏_p∈T,env 37 := by
        apply Finset.prod_le_prod (fun p hp => (cost_nonneg p).trans (base hv (good p (hT hp)).1 (good p (hT hp)).2).1)
        intro p hp
        obtain ⟨pr,h5⟩ := good p (hT hp)
        have hh : 37≤p := by
          by_contra! lt
          have cert : ∀ i : Fin 37, i.val.Prime → 5 ≤ i.val → i.val ∈ little := by decide +kernel
          exact (Finset.mem_filter.mp hp).2 (cert ⟨p,lt⟩ pr h5)
        exact (base hv pr h5).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=37) (by decide) hh)
      _ = (env 37)^T.card := Finset.prod_const _
      _ ≤ _ := pow_le_pow_right₀ (by norm_num [env]) (by omega)
  have hsplit := Finset.prod_filter_mul_prod_filter_not H (·∈little) (weight bad)
  change (∏p∈F,weight bad p)*(∏p∈T,weight bad p) = _ at hsplit
  have nonneg : 0≤ ∏p∈F,weight bad p := Finset.prod_nonneg fun p hp =>
    (cost_nonneg p).trans (base hv (good p (hF hp)).1 (good p (hF hp)).2).1
  have bound := hsplit.ge.trans (mul_le_mul_of_nonneg_left tbound nonneg)
  exact ⟨bound.trans htable.1,fun hr => bound.trans (htable.2 (hr.imp_right (fun h hsub => h (hsub.trans hF))))⟩

theorem head_regular {bad : ℕ} (hv : valid bad) (H : Finset ℕ) (hc : H.card≤4)
    (good : ∀p∈H,p.Prime ∧ 5≤p) (terminal : ∀p∈H,∀q∈H,¬p∣q+1)
    (hreg : bad≠0 ∨ ¬({5,7,11,17}:Finset ℕ) ⊆ H) : (∏ p∈H,weight bad p) ≤ 3649/2000 :=
  (all_head hv H hc good terminal).2 hreg

theorem head_unconditional {bad : ℕ} (hv : valid bad) (H : Finset ℕ) (hc : H.card≤4)
    (good : ∀p∈H,p.Prime ∧ 5≤p) (terminal : ∀p∈H,∀q∈H,¬p∣q+1) :
    (∏ p∈H,weight bad p) ≤ 913/500 := (all_head hv H hc good terminal).1

end FiveTerminalCertificate

namespace UnitaryFiveTerminals
open Finset

private theorem large_tail (L : Finset ℕ) (W : ℕ) (weight : ℕ → ℚ) (hc : L.card≤W)
    (large : ∀ p∈L, 8600*W < p)
    (good : ∀ p∈L, 0 ≤ weight p ∧ weight p≤((p:ℚ)+1)/((p:ℚ)-1)) :
    ∏ p∈L, weight p ≤ 4300/4299 := by
  classical
  by_cases hw : W=0
  · have hz : L=∅ := Finset.card_eq_zero.mp (by omega)
    norm_num [hz]
  have hW : (0:ℝ)<W := by exact_mod_cast Nat.pos_of_ne_zero hw
  have each (p : ℕ) (hp : p∈L) : (weight p : ℝ) ≤ Real.exp (1/(4300*(W:ℝ))) := by
    have hge : (8600:ℝ)*W+1≤p := by exact_mod_cast large p hp
    have h : (weight p:ℝ) ≤ ((p:ℝ)+1)/((p:ℝ)-1) := by exact_mod_cast (good p hp).2
    apply h.trans
    apply le_trans _ (Real.add_one_le_exp _)
    rw [div_le_iff₀ (by linarith)]
    field_simp
    nlinarith
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  calc
    _ ≤ ∏ _p∈L, Real.exp (1/(4300*(W:ℝ))) :=
      Finset.prod_le_prod (fun p hp => by exact_mod_cast (good p hp).1) each
    _ = Real.exp ((L.card:ℝ)*(1/(4300*(W:ℝ)))) := by rw [Finset.prod_const,Real.exp_nat_mul]
    _ ≤ Real.exp (1/4300) := by
      apply Real.exp_le_exp.mpr
      have hcle : (L.card:ℝ)≤W := by exact_mod_cast hc
      calc
        _ ≤ (W:ℝ)*(1/(4300*(W:ℝ))) := by gcongr
        _ = _ := by field_simp
    _ ≤ _ := by
      have h := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ)≤1/4300) (by norm_num)
      norm_num at h ⊢
      exact h

/-- Five terminal primes already occur below 8600 W. The finite rational
comparisons are explicit parameters so that each certificate can be checked separately. -/
theorem five_small_terminals
    (wt : ℕ → ℕ → ℚ)
    (base : ∀ b∈({0,257,401,617}:Finset ℕ), ∀ p : ℕ, p.Prime → 5≤p →
      UnitaryTerminalMass.cost p ≤ wt b p ∧ wt b p ≤ ((p:ℚ)+1)/((p:ℚ)-1))
    (step : ∀ b∈({0,257,401,617}:Finset ℕ), ∀ c p : ℕ, c.Prime → p.Prime → 5≤c → 5≤p →
      p≠b → c∣p+1 → UnitaryTerminalMass.cost c*wt b p ≤ wt b c)
    (heads : ∀ b∈({0,257,401,617}:Finset ℕ), ∀ H : Finset ℕ, H.card≤4 →
      (∀ p∈H, p.Prime ∧ 5≤p) → (∀ p∈H, ∀ q∈H, ¬p∣q+1) →
      (∏ p∈H,wt b p) ≤ 913/500 ∧
      ((b≠0 ∨ ¬({5,7,11,17}:Finset ℕ) ⊆ H) → (∏ p∈H,wt b p) ≤ 3649/2000))
    (W n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (h6 : 6≤n.factorization 3) :
    let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let leaves := P.filter (fun p => ∀ c∈P, ¬c∣p+1)
    leaves.card≤W → 5≤(leaves.filter (fun p => p≤8600*W)).card := by
  classical
  intro P leaves hW
  by_contra! hfew
  have h15 := UnitaryBinaryMinimum.fifteen_le_binary_exponent hn h6
  have prime (p : ℕ) (hp : p∈P) : p.Prime ∧ 5≤p := by
    obtain ⟨hm,h2,h1⟩ := Finset.mem_filter.mp hp
    have pp := Nat.prime_of_mem_primeFactors hm
    have hnot : p≠3 := by rintro rfl; omega
    obtain ⟨z,hz⟩ := pp.odd_of_ne_two h2
    have := pp.two_le
    exact ⟨pp,by omega⟩
  obtain ⟨b,hb,hnot,hall⟩ : ∃ b∈({0,257,401,617}:Finset ℕ), b∉P ∧
      (b=0 → ({257,401,617}:Finset ℕ) ⊆ P) := by
    by_cases h : ({257,401,617}:Finset ℕ) ⊆ P
    · exact ⟨0,by decide,(fun hm => Nat.not_prime_zero (prime 0 hm).1),fun _ => h⟩
    · obtain ⟨p,hp,hP⟩ := Finset.not_subset.mp h
      have hne : p≠0 := by rintro rfl; contradiction
      exact ⟨p,Finset.mem_insert.mpr (Or.inr hp),hP,fun e => (hne e).elim⟩
  obtain ⟨L,hL,hmass⟩ := UnitaryTerminalMass.net_terminal_bound hn h6 h15
    PrimeSquareZeta.finite_prime_square_product (wt b) b (fun p hp h5 => (base b hb p hp h5).1)
    (step b hb) hnot
  let H := L.filter (fun p => p≤8600*W)
  let J := L.filter (fun p => ¬p≤8600*W)
  have hLP (p : ℕ) (hm : p∈L) : p∈P := (Finset.mem_filter.mp (hL hm)).1
  have hHP (p : ℕ) (hm : p∈H) : p∈P := hLP p (Finset.mem_filter.mp hm).1
  have hcH : H.card≤4 := by
    have h := Finset.card_le_card (Finset.filter_subset_filter (p:=fun p => p≤8600*W) hL)
    change H.card ≤ (leaves.filter (fun p => p≤8600*W)).card at h
    omega
  have hheads := heads b hb H hcH (fun p hp => prime p (hHP p hp)) (fun p hp q hq =>
    (Finset.mem_filter.mp (hL (Finset.mem_filter.mp hq).1)).2 p (hHP p hp))
  have hpos (p : ℕ) (hp : p∈L) : 0≤wt b p := by
    have h := prime p (hLP p hp)
    exact (show 0≤UnitaryTerminalMass.cost p by unfold UnitaryTerminalMass.cost; positivity).trans (base b hb p h.1 h.2).1
  have ht := large_tail J W (wt b)
    ((Finset.card_le_card (Finset.filter_subset _ _)).trans ((Finset.card_le_card hL).trans hW))
    (fun p hp => lt_of_not_ge (Finset.mem_filter.mp hp).2)
    (fun p hp => by
      have h := (Finset.mem_filter.mp hp).1
      have pp := prime p (hLP p h)
      exact ⟨hpos p h,(base b hb p pp.1 pp.2).2⟩)
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun p => p≤8600*W)] at hmass
  have combine (e : ℕ) (he : e≤n.factorization 3) (r : ℚ) (hr : ∏ p∈H,wt b p ≤ r) :
      (2:ℚ) ≤ (32769/32768)*(1+1/(3:ℚ)^e)*(10944/10000)*(r*(4300/4299)) := by
    have hprod := mul_le_mul hr ht (Finset.prod_nonneg (fun p hp => hpos p (Finset.mem_filter.mp hp).1))
      ((Finset.prod_nonneg (fun p hp => hpos p (Finset.mem_filter.mp hp).1)).trans hr)
    apply hmass.trans
    apply mul_le_mul _ hprod (mul_nonneg
      (Finset.prod_nonneg (fun p hp => hpos p (Finset.mem_filter.mp hp).1))
      (Finset.prod_nonneg (fun p hp => hpos p (Finset.mem_filter.mp hp).1))) (by positivity)
    gcongr
    norm_num
  by_cases hregular : b≠0 ∨ ¬({5,7,11,17}:Finset ℕ) ⊆ H
  · have h := combine 6 h6 _ (hheads.2 hregular)
    norm_num at h
  · push Not at hregular
    have hlisted : ({5,11,17,257,401,617}:Finset ℕ) ⊆ P := by
      have h1 : ({5,7,11,17}:Finset ℕ) ⊆ P := hregular.2.trans (fun p hp => hHP p hp)
      have h2 := hall hregular.1
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact h1 (by decide) | exact h2 (by decide)
    have h7 := UnitaryTerminalMass.seven_ternary_contributions hn (fun p hp =>
      ⟨(Finset.mem_filter.mp (hlisted hp)).1,(Finset.mem_filter.mp (hlisted hp)).2.2⟩)
    have h := combine 7 h7 _ hheads.1
    norm_num at h

end UnitaryFiveTerminals

namespace UnitaryFiveTerminals

/-- A unitary-perfect number with v₃ at least six has at least five simple
terminal prime divisors no larger than 8600 times its number of terminals. -/
theorem window (W n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (h6 : 6≤n.factorization 3) :
    let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let L := P.filter (fun p => ∀ q∈P, ¬q∣p+1)
    L.card≤W → 5≤(L.filter (fun p => p≤8600*W)).card := by
  apply five_small_terminals FiveTerminalCertificate.weight _ _ _ W n hn h6
  · intro b hb p hp h5
    exact FiveTerminalCertificate.base hb hp h5
  · intro b hb c p hc hp hc5 hp5 hbad hd
    exact FiveTerminalCertificate.step hb hc hp hc5 hp5 hbad hd
  · intro b hb H hc hpr hleaf
    exact ⟨FiveTerminalCertificate.head_unconditional hb H hc hpr hleaf,
      FiveTerminalCertificate.head_regular hb H hc hpr hleaf⟩

end UnitaryFiveTerminals

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R2_H2_R1.H1 := by
  intro W n hn h6 P L hW
  have h := UnitaryFiveTerminals.window W n hn h6 hW
  apply h.trans (Finset.card_le_card ?_)
  intro p hp
  obtain ⟨hm,hp'⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨hm,?_⟩
  change p≤8600*W at hp'
  omega
