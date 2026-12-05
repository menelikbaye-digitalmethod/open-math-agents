import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
import Mathlib.Tactic
import Mathlib.NumberTheory.LucasLehmer

/-!
# No mixed binary exponent in the high-level exponent-eleven branch

We combine the exact component alternative of VestigeClub (the imported parent)
with the mod-sixty obstruction of AlfredMelson, PR 52600. The weighted Mersenne
forest block below is reproduced under Apache 2.0 from lines 915–1386 of
proofs/Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H2.R1.H1.lean
at commit 5b7642919eda7b2d24ee7ac33ac5a7c1da938a43. The project checker does
not expose other proof files as modules. The new argument uses the entire odd
multiplier at the smaller, purely dyadic base. It converts the parent's exact
rational alternative back into closure of its finite forest and proves that
this forest never occurs. In fact, at every dyadic level at least twenty,
the odd multiplier of the binary exponent must be one.
-/

open scoped BigOperators
namespace E11MixedMod60.Witness

/-- Total reciprocal weight is bounded by the budgets of terminal vertices. -/
theorem flow_sum (T : Finset ℕ) (g : ℕ → ℕ) (w : ℕ → ℚ)
    (hw : ∀ q ∈ T, 1 / (q : ℚ) ≤ w q)
    (hstep : ∀ q ∈ T, g q ∈ T → w q ≤ w (g q) - 1 / (g q : ℚ))
    (hinj : ∀ q ∈ T, ∀ r ∈ T, g q ∈ T → g q = g r → q = r) :
    ∑ q ∈ T, 1 / (q : ℚ) ≤ ∑ q ∈ T.filter (fun q => g q ∉ T), w q := by
  classical
  let U := T.filter (fun q => g q ∈ T)
  have hsub : U.image g ⊆ T := by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp hq).2
  have hU : ∑ q ∈ U, w q ≤ ∑ q ∈ T, (w q - 1/(q:ℚ)) := by
    calc ∑ q ∈ U, w q ≤ ∑ q ∈ U, (w (g q) - 1/(g q : ℚ)) :=
            Finset.sum_le_sum fun q hq => hstep q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
         _ = ∑ q ∈ U.image g, (w q - 1/(q:ℚ)) := by
            symm
            apply Finset.sum_image
            intro q hq r hr he
            exact hinj q (Finset.mem_filter.mp hq).1 r (Finset.mem_filter.mp hr).1
              (Finset.mem_filter.mp hq).2 he
         _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ => sub_nonneg.mpr (hw q hq))
  rw [Finset.sum_sub_distrib] at hU
  have hsplit := Finset.sum_filter_add_sum_filter_not T (fun q => g q ∈ T) w
  change (∑ q ∈ U, w q) + _ = _ at hsplit
  linarith

/-- A finite product is at most the geometric majorant for its reciprocal sum. -/
theorem product_majorant (T : Finset ℕ) (h : (∑ q ∈ T, 1/(q:ℚ)) < 1) :
    (∏ q ∈ T, (1+1/(q:ℚ))) * (1-∑ q ∈ T, 1/(q:ℚ)) ≤ 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert v T hv ih =>
    rw [Finset.sum_insert hv] at h
    rw [Finset.prod_insert hv,Finset.sum_insert hv]
    have h0 : (0:ℚ) ≤ 1/v := by positivity
    have hs : (0:ℚ) ≤ ∑ q ∈ T, 1/(q:ℚ) := Finset.sum_nonneg (fun _ _ => by positivity)
    have hp : (0:ℚ) ≤ ∏ q ∈ T, (1+1/(q:ℚ)) := Finset.prod_nonneg (fun _ _ => by positivity)
    have h' := ih (by linarith)
    calc
       _ = (∏ q ∈ T, (1+1/(q:ℚ))) *
          ((1+1/(v:ℚ))*(1-(1/v + ∑ q ∈ T, 1/(q:ℚ)))) := by ring
       _ ≤ (∏ q ∈ T, (1+1/(q:ℚ)))*(1-∑ q ∈ T, 1/(q:ℚ)) := by
          apply mul_le_mul_of_nonneg_left _ hp
          nlinarith [mul_nonneg h0 hs, sq_nonneg (1/(v:ℚ))]
       _ ≤ 1 := h'

theorem gap_of_mass {T : Finset ℕ} {p : ℕ} {x : ℚ} (hp : 3 ≤ p) (hx : 0 < x)
    (hxsmall : x ≤ 1/256) (hA : (∏ q ∈ T, (1+1/(q:ℚ))) = (1+x)/(1+x^p))
    (hmass : (∑ q ∈ T, 1/(q:ℚ)) ≤ (95/96)*x/(1-x)) : False := by
  have hpos : 0 < 1-x := by linarith
  have hs0 := (le_div_iff₀ hpos).mp hmass
  have hs1 : (∑ q ∈ T, 1/(q:ℚ)) < 1 := by
    by_contra! hh
    nlinarith [mul_le_mul_of_nonneg_right hh hpos.le]
  have H := product_majorant T hs1
  rw [hA,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at H
  have hpow : x^p ≤ x^3 := pow_le_pow_of_le_one hx.le (by linarith) hp
  have hh2 : x^2 ≤ (1/256)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxsmall) (show 0 ≤ 1/256+x by linarith)]
  have hp3 : x^3 ≤ (1/256)^2*x := by
    nlinarith [mul_le_mul_of_nonneg_right hh2 hx.le]
  have hx2 := mul_le_mul_of_nonneg_right hxsmall hx.le
  have hsa := mul_le_mul_of_nonneg_right hs0 (show 0 ≤ 1+x by linarith)
  have hprod := mul_le_mul_of_nonneg_right H hpos.le
  nlinarith [mul_nonneg (pow_nonneg hx.le p) hx.le]

end E11MixedMod60.Witness

open scoped BigOperators
namespace E11MixedMod60.Witness

def coeff (B D : Finset ℕ) (q : ℕ) : ℚ :=
  if q∈B then 3/2 else if q∈D then 7/4 else 2

theorem coeff_bounds (B D : Finset ℕ) (q : ℕ) : 1 ≤ coeff B D q ∧ coeff B D q ≤ 2 := by
  by_cases hb : q∈B <;> by_cases hd : q∈D <;> norm_num [coeff,hb,hd]

theorem coeff_B {B D : Finset ℕ} {q : ℕ} (hq : q ∈ B) : coeff B D q = 3/2 := by
  simp [coeff,hq]

theorem coeff_D {B D : Finset ℕ} {q : ℕ} (hq : q ∈ D) : coeff B D q ≤ 7/4 := by
  simp only [coeff,if_pos hq]
  split <;> norm_num

theorem edge_ratio {q c : ℕ} (hq : q.Prime) (hq2 : q≠2) (hc : c.Prime) (hc2 : c≠2)
    (hd : c ∣ q+1) : ∃ m : ℕ, 2 ≤ m ∧ (m=2 ∨ 4 ≤ m) ∧ q+1=m*c := by
  obtain ⟨m,hm⟩ := hd
  have h1 : (q+1)%2=0 := by have := Nat.odd_iff.mp (hq.odd_of_ne_two hq2); omega
  rw [hm,Nat.mul_mod,Nat.odd_iff.mp (hc.odd_of_ne_two hc2)] at h1
  simp only [Nat.one_mul,Nat.mod_mod] at h1
  have hp : m≠0 := by rintro rfl; simp at hm
  exact ⟨m,by omega,by omega,by simpa [Nat.mul_comm] using hm⟩

theorem weight_step (B D : Finset ℕ) {q c : ℕ} (hq : q.Prime) (hq2 : q≠2)
    (hc : c.Prime) (hc2 : c≠2) (hd : c ∣ q+1)
    (hB : c∈B → q+1≠2*c) (hD : c∈D → q+1=2*c → q∈B) :
    coeff B D q / ((q:ℚ)-1) ≤ coeff B D c / ((c:ℚ)-1) - 1/(c:ℚ) := by
  obtain ⟨m,hm,hm',he⟩ := edge_ratio hq hq2 hc hc2 hd
  have hn : 1+coeff B D q/(m:ℚ) ≤ coeff B D c := by
    have hm1 : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
    rw [← le_sub_iff_add_le', div_le_iff₀ hm1]
    have hbound := (coeff_bounds B D q).2
    by_cases hb : c∈B
    · rw [coeff_B hb]
      have h4 : 4 ≤ m := by
        rcases hm' with h | h
        · exact False.elim (hB hb (h ▸ he))
        · exact h
      have h4' : (4:ℚ) ≤ m := by exact_mod_cast h4
      linarith
    · by_cases hcd : c∈D
      · simp only [coeff,if_neg hb,if_pos hcd]
        rcases hm' with hm2|hm4
        · have hqb := hD hcd (hm2 ▸ he)
          norm_num [hqb,hm2]
        · have hm4' : (4:ℚ) ≤ m := by exact_mod_cast hm4
          change coeff B D q ≤ (7/4-1)*(m:ℚ)
          linarith
      · simp only [coeff,if_neg hb,if_neg hcd]
        change coeff B D q ≤ (2-1)*(m:ℚ)
        have hm' : (2:ℚ) ≤ m := by exact_mod_cast hm
        linarith
  have c2 : (2:ℚ) ≤ c := by exact_mod_cast hc.two_le
  have q2 : (2:ℚ) ≤ q := by exact_mod_cast hq.two_le
  have m2 : (2:ℚ) ≤ m := by exact_mod_cast hm
  have he' : (q:ℚ)+1 = (m:ℚ)*c := by exact_mod_cast he
  have hden : (m:ℚ)*((c:ℚ)-1) ≤ (q:ℚ)-1 := by nlinarith
  have hnon := (coeff_bounds B D q).1
  have h1 : 1/(c:ℚ) ≤ 1/((c:ℚ)-1) := by
    apply one_div_le_one_div_of_le (by linarith); linarith
  have h2 : coeff B D q/((q:ℚ)-1) ≤ (coeff B D q/(m:ℚ))/((c:ℚ)-1) := by
    rw [div_div]
    exact div_le_div_of_nonneg_left (by linarith) (mul_pos (by linarith) (by linarith)) hden
  have h3 := div_le_div_of_nonneg_right hn (show 0 ≤ (c:ℚ)-1 by linarith)
  rw [add_div] at h3
  linarith

theorem profile_leaves (T B D : Finset ℕ)
    (hT : ∀ q∈T, q.Prime ∧ q≠2)
    (hcl : ∀ q∈T, ∀ c, c.Prime → c≠2 → c∣q+1 → c∈T)
    (huni : ∀ c∈T, ∀ q∈T, ∀ r∈T, c∣q+1 → c∣r+1 → q=r)
    (hB : ∀ q∈T, ∀ c∈B, q+1≠2*c) (hD : ∀ q∈T, ∀ c∈D, q+1=2*c → q∈B) :
    ∃ L⊆T, (∀ q∈L, ∃ k : ℕ, q+1=2^k) ∧
      (∑ q∈T, 1/(q:ℚ)) ≤ ∑ q∈L, coeff B D q/((q:ℚ)-1) := by
  classical
  let child (q : ℕ) := ∃ c : ℕ, c.Prime ∧ c≠2 ∧ c∣q+1
  let g (q : ℕ) := if h : child q then h.choose else 1
  have gspec (q : ℕ) (h : child q) : (g q).Prime ∧ g q≠2 ∧ g q∣q+1 := by
    simpa [g,h] using h.choose_spec
  have gdvd (q : ℕ) : g q ∣ q+1 := by
    by_cases h : child q
    · exact (gspec q h).2.2
    · simp [g,h]
  let L := T.filter (fun q => g q ∉ T)
  refine ⟨L,Finset.filter_subset _ _,?_,?_⟩
  · intro q hq
    obtain ⟨hqT,hn⟩ := Finset.mem_filter.mp hq
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (q+1) with H|⟨c,hc,hd,ho⟩
    · exact H
    · have h2 : c≠2 := by rintro rfl; exact absurd ho (by decide)
      have H := gspec q ⟨c,hc,h2,hd⟩
      exact False.elim (hn (hcl q hqT _ H.1 H.2.1 H.2.2))
  · apply flow_sum T g
    · intro q hq
      have h2 : (2:ℚ) ≤ q := by exact_mod_cast (hT q hq).1.two_le
      have h := (coeff_bounds B D q).1
      calc 1/(q:ℚ) ≤ 1/((q:ℚ)-1) := one_div_le_one_div_of_le (by linarith) (by linarith)
           _ ≤ _ := div_le_div_of_nonneg_right h (by linarith)
    · intro q hq hc
      exact weight_step B D (hT _ hq).1 (hT _ hq).2 (hT _ hc).1 (hT _ hc).2
        (gdvd q) (hB q hq _) (hD q hq _)
    · intro q hq r hr hc he
      exact huni _ hc _ hq _ hr (gdvd q) (he ▸ (gdvd r))

end E11MixedMod60.Witness
open scoped BigOperators
namespace E11MixedMod60.Witness

theorem mem_mersenne {q k : ℕ} (h : q+1=2^k) : q=mersenne k := by
  unfold mersenne
  omega

theorem no_double_m1 {q t : ℕ} (hq : q.Prime) (ht : 8≤t) (hm : t%10=6) :
    q+1 ≠ 2*mersenne (t+1) := by
  intro he
  have hone : 1 ≤ (2:ℕ)^(t+1) := Nat.one_le_two_pow
  have he' : q+3=2^(t+2) := by
    change q+1=2*(2^(t+1)-1) at he
    rw [show t+2=(t+1)+1 by omega,pow_succ]
    omega
  have hp10 : (2:ℕ)^(10*(t/10)) ≡ 1 [MOD 11] := by
    simpa [pow_mul] using (show (2:ℕ)^10 ≡ 1 [MOD 11] by decide).pow (t/10)
  have hmod : (2:ℕ)^(t+2) ≡ 3 [MOD 11] := by
    rw [show t+2=10*(t/10)+8 by omega,pow_add]
    simpa using hp10.mul (show (2:ℕ)^8 ≡ 3 [MOD 11] by decide)
  change (2:ℕ)^(t+2)%11=3%11 at hmod
  have hd : 11 ∣ q := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hl : 2^10 ≤ (2:ℕ)^(t+2) := Nat.pow_le_pow_right (by decide) (by omega)
  rcases hq.eq_one_or_self_of_dvd _ hd with hh|hh <;> omega

theorem no_second_m3 {q t : ℕ} (hq : q.Prime) (ht : 8≤t) (hm : t%4=0) :
    q+1 ≠ 2*(2*mersenne (t+3)-1) := by
  intro he
  have hone : 1 ≤ (2:ℕ)^(t+3) := Nat.one_le_two_pow
  have he' : q+7=2^(t+5) := by
    change q+1=2*(2*(2^(t+3)-1)-1) at he
    rw [show t+5=(t+3)+2 by omega,pow_add]
    norm_num
    have hh : 2 ≤ (2:ℕ)^(t+3) := by
      simpa using (Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ t+3 by omega))
    omega
  have hp4 : (2:ℕ)^(4*(t/4)) ≡ 1 [MOD 5] := by
    simpa [pow_mul] using (show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow (t/4)
  have hmod : (2:ℕ)^(t+5) ≡ 2 [MOD 5] := by
    rw [show t+5=4*(t/4)+5 by omega,pow_add]
    simpa using hp4.mul (show (2:ℕ)^5 ≡ 2 [MOD 5] by decide)
  change (2:ℕ)^(t+5)%5=2%5 at hmod
  have hd : 5 ∣ q := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hl : 2^13 ≤ (2:ℕ)^(t+5) := Nat.pow_le_pow_right (by decide) (by omega)
  rcases hq.eq_one_or_self_of_dvd _ hd with hh|hh <;> omega

theorem leaf_exponents {p t : ℕ} {T L : Finset ℕ} (ht : 8 ≤ t)
    (hT : ∀ q∈T, q.Prime ∧ q≠2) (hLT : L⊆T) (hL : ∀ q∈L, ∃ k : ℕ, q+1=2^k)
    (hA : (∏ q∈T,(1+1/(q:ℚ))) = (1+(1/(2:ℚ)^t))/(1+(1/(2:ℚ)^t)^p)) :
    ∀ q∈L, ∃ k : ℕ, q+1=2^k ∧ t<k ∧ k.Prime ∧ k%2=1 := by
  intro q hq
  obtain ⟨k,hk⟩ := hL q hq
  have hqT := hLT hq
  have hqpos : (0:ℚ) < q := by exact_mod_cast (hT _ hqT).1.pos
  have hxp : (0:ℚ) < (1/(2:ℚ)^t)^p := by positivity
  have hprod := Finset.prod_le_prod_of_subset_of_one_le (f:=fun r : ℕ => 1+1/(r:ℚ))
    (Finset.singleton_subset_iff.mpr hqT) (fun i _ => by positivity) (fun i _ _ => by
      have : (0:ℚ) ≤ 1/i := by positivity
      linarith)
  have hlt : 1+1/(q:ℚ) < 1+1/(2:ℚ)^t := by
    apply lt_of_le_of_lt (by simpa using hprod : 1+1/(q:ℚ) ≤ ∏ r∈T,(1+1/(r:ℚ)))
    rw [hA,div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hxp (show 0<1/(2:ℚ)^t by positivity)]
  have hkt : t<k := by
    by_contra! h
    have hqle : q≤(2:ℕ)^t := by have := Nat.pow_le_pow_right (by decide : 0<2) h; omega
    have hqle' : (q:ℚ) ≤ (2:ℚ)^t := by exact_mod_cast hqle
    have := one_div_le_one_div_of_le hqpos hqle'
    linarith
  have hkp : k.Prime := Nat.Prime.of_mersenne ((mem_mersenne hk) ▸ (hT q hqT).1)
  exact ⟨k,hk,hkt,hkp,Nat.odd_iff.mp (hkp.odd_of_ne_two (by omega))⟩

end E11MixedMod60.Witness

namespace E11MixedMod60.Witness

open scoped BigOperators

/-- A single Mersenne reciprocal is bounded by its normalized exponent weight. -/
theorem single_reciprocal {q t h : ℕ} (ht : 1 ≤ t) (hh : 1 ≤ h)
    (hq : q+1 = 2^(t+h)) :
    1/((q:ℚ)-1) ≤ 1/((2:ℚ)^h*((2:ℚ)^t-1)) := by
  have ht' : 0 < (2:ℚ)^t-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  have htwo : (2:ℚ) ≤ (2:ℚ)^h := by
    simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by norm_num) hh
  have hcast : (q:ℚ)+1 = (2:ℚ)^(t+h) := by exact_mod_cast hq
  rw [pow_add] at hcast
  apply one_div_le_one_div_of_le (mul_pos (by positivity) ht')
  nlinarith only [hcast, htwo]

private theorem geom_quarter (n : ℕ) :
    (∑ j ∈ Finset.range n, (1/4:ℚ)^j) = (4/3:ℚ)*(1-(1/4:ℚ)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- The combined weight of distinct Mersenne exponents with spacing two. -/
theorem spaced_reciprocal (t h : ℕ) (L : Finset ℕ) (ht : 1 ≤ t) (hh : 1 ≤ h)
    (hL : ∀ q ∈ L, ∃ j : ℕ, q+1 = 2^(t+h+2*j)) :
    (∑ q ∈ L, 1/((q:ℚ)-1)) ≤ (4/3)/((2:ℚ)^h*((2:ℚ)^t-1)) := by
  classical
  let D := (2:ℚ)^h*((2:ℚ)^t-1)
  have ht' : 0 < (2:ℚ)^t-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  have hD : 0 < D := mul_pos (by positivity) ht'
  let idx (q : ℕ) := if hq : q ∈ L then (hL q hq).choose else 0
  have hidx (q : ℕ) (hq : q ∈ L) : q+1 = 2^(t+h+2*idx q) := by
    simpa only [idx, dif_pos hq] using (hL q hq).choose_spec
  have hinj : Set.InjOn idx (L : Set ℕ) := by
    intro q hq q' hq' he
    have hq₁ := hidx q hq
    have hq₂ := hidx q' hq'
    rw [he] at hq₁
    omega
  let J := L.image idx
  let N := J.sup id + 1
  have hJ : J ⊆ Finset.range N := by
    intro j hj
    have hj' : j ≤ J.sup id := Finset.le_sup (f := id) hj
    exact Finset.mem_range.mpr (by omega)
  have hs : (∑ j ∈ J, (1/4:ℚ)^j) ≤ 4/3 := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, (1/4:ℚ)^j :=
        Finset.sum_le_sum_of_subset_of_nonneg hJ (fun _ _ _ => by positivity)
      _ = (4/3:ℚ)*(1-(1/4:ℚ)^N) := geom_quarter N
      _ ≤ 4/3 := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (sub_le_self (1:ℚ) (show (0:ℚ) ≤ (1/4:ℚ)^N by positivity)) (by norm_num : (0:ℚ) ≤ 4/3)
  have hs₁ : (∑ q ∈ L, (1/4:ℚ)^(idx q)) = ∑ j ∈ J, (1/4:ℚ)^j :=
    (Finset.sum_image hinj).symm
  calc
    (∑ q ∈ L, 1/((q:ℚ)-1)) ≤ ∑ q ∈ L, (1/4:ℚ)^(idx q)/D := by
      apply Finset.sum_le_sum
      intro q hq
      calc
        _ ≤ 1/((2:ℚ)^(h+2*idx q)*((2:ℚ)^t-1)) :=
          single_reciprocal ht (by omega) (by simpa only [Nat.add_assoc] using hidx q hq)
        _ = _ := by
          dsimp only [D]
          simp only [pow_add, pow_mul, div_pow, one_pow]
          norm_num
          field_simp [ht'.ne']
    _ = (∑ q ∈ L, (1/4:ℚ)^(idx q))/D := (Finset.sum_div _ _ _).symm
    _ ≤ (4/3)/D := div_le_div_of_nonneg_right (hs₁.trans_le hs) hD.le

end E11MixedMod60.Witness

open scoped BigOperators
namespace E11MixedMod60.Witness

private theorem peel (L : Finset ℕ) (w : ℕ→ℚ) (a : ℕ) (hw : 0≤w a) :
    ∑ q∈L, w q ≤ w a + ∑ q∈L.erase a, w q := by
  classical
  by_cases ha : a∈L
  · exact le_of_eq (Finset.add_sum_erase L w ha).symm
  · rw [Finset.erase_eq_of_notMem ha]
    linarith

theorem impossible {p t : ℕ} (T : Finset ℕ) (hp : 3≤p) (ht : 8≤t)
    (hT : ∀ q∈T, q.Prime ∧ q≠2)
    (hcl : ∀ q∈T, ∀ c, c.Prime → c≠2 → c∣q+1 → c∈T)
    (huni : ∀ c∈T, ∀ q∈T, ∀ r∈T, c∣q+1 → c∣r+1 → q=r)
    (hA : (∏ q∈T,(1+1/(q:ℚ))) = (1+(1/(2:ℚ)^t))/(1+(1/(2:ℚ)^t)^p))
    (hcase : Odd t ∨ (Even t ∧ mersenne (t+1) ∉ T) ∨
      (t%10=6 ∧ t%3=0) ∨ t%60=16) : False := by
  classical
  let a := mersenne (t+1)
  let b := mersenne (t+3)
  let B : Finset ℕ := (if t%10=6 then {a} else ∅) ∪ (if t%4=0 then {2*b-1} else ∅)
  let D : Finset ℕ := if t%4=0 then {b} else ∅
  have hB : ∀ q∈T, ∀ c∈B, q+1≠2*c := by
    intro q hq c hc
    rcases Finset.mem_union.mp hc with hm|hm
    · split at hm
      next hk => obtain rfl := Finset.mem_singleton.mp hm; exact no_double_m1 (hT _ hq).1 ht hk
      next => simp at hm
    · split at hm
      next hk => obtain rfl := Finset.mem_singleton.mp hm; exact no_second_m3 (hT _ hq).1 ht hk
      next => simp at hm
  have hD : ∀ q∈T, ∀ c∈D, q+1=2*c → q∈B := by
    intro q hq c hc he
    change c∈(if t%4=0 then {b} else (∅:Finset ℕ)) at hc
    split at hc
    next h =>
      obtain rfl := Finset.mem_singleton.mp hc
      have eq : q=2*b-1 := by omega
      simp [B,h,eq]
    next => simp at hc
  obtain ⟨L,hLT,hL,hSum⟩ := profile_leaves T B D hT hcl huni hB hD
  have good := leaf_exponents ht hT hLT hL hA
  let Y := (2:ℚ)^t-1
  have htq : (256:ℚ)≤2^t := by
    calc (256:ℚ)=2^8 := by norm_num
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) ht
  have hY : 0<Y := by dsimp [Y]; linarith
  let w (q : ℕ) := coeff B D q/((q:ℚ)-1)
  have tail (K : Finset ℕ) (d : ℕ) (hd : 1≤d) (hKT : K⊆T)
      (hK : ∀ q∈K, ∃ j : ℕ, q+1=2^(t+d+2*j)) :
      (∑ q∈K, w q) ≤ (8/3)/((2:ℚ)^d*Y) := by
    calc (∑ q∈K, w q) ≤ ∑ q∈K, 2*(1/((q:ℚ)-1)) := by
            apply Finset.sum_le_sum
            intro q hq
            have hq2 : (2:ℚ)≤q := by exact_mod_cast (hT _ (hKT hq)).1.two_le
            simpa [w,div_eq_mul_inv] using div_le_div_of_nonneg_right (coeff_bounds B D q).2
              (show (0:ℚ)≤q-1 by linarith)
         _ = 2*∑ q∈K, 1/((q:ℚ)-1) := (Finset.mul_sum ..).symm
         _ ≤ 2*((4/3)/((2:ℚ)^d*Y)) := by
            exact mul_le_mul_of_nonneg_left (spaced_reciprocal t d K (by omega) hd hK) (by norm_num)
         _ = _ := by ring
  have point {q d : ℕ} {v : ℚ} (hd : 1≤d) (hq : q+1=2^(t+d)) (hc : coeff B D q≤v) :
      0≤w q ∧ w q≤v/((2:ℚ)^d*Y) := by
    have hq2 : 2≤q := by
      have h4 := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤t+d by omega)
      omega
    have hq2' : (2:ℚ)≤q := by exact_mod_cast hq2
    have hg := single_reciprocal (t:=t) (h:=d) (by omega) hd hq
    have hnn := (coeff_bounds B D q).1
    refine ⟨div_nonneg (by linarith) (by linarith),?_⟩
    calc w q ≤ v/((q:ℚ)-1) := div_le_div_of_nonneg_right hc (by linarith)
         _ ≤ _ := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hg (by linarith : 0≤v)
  have ha : a+1=2^(t+1) := by
    dsimp [a,mersenne]; have := Nat.one_le_two_pow (n:=t+1); omega
  have hb : b+1=2^(t+3) := by
    dsimp [b,mersenne]; have := Nat.one_le_two_pow (n:=t+3); omega
  have happ (h10 : t%10=6) : a∈B := by simp [B,h10]
  have hbpp (h4 : t%4=0) : b∈D := by simp [D,h4]
  have hmain : ∑ q∈L, w q ≤ (95/96)/Y := by
    rcases hcase with ho|⟨he,hn⟩|⟨h10,h3⟩|hm
    · have he := Nat.odd_iff.mp ho
      have hh := tail L 2 (by omega) hLT (by
        intro q hq
        obtain ⟨k,hk,hkt,_,hko⟩ := good q hq
        refine ⟨(k-(t+2))/2,?_⟩
        rw [hk]; congr 1; omega)
      refine hh.trans ?_
      field_simp [hY.ne']; linarith
    · have he' := Nat.even_iff.mp he
      have hh := tail L 3 (by omega) hLT (by
        intro q hq
        obtain ⟨k,hk,hkt,_,hko⟩ := good q hq
        have hneq : k≠t+1 := by rintro rfl; exact hn ((mem_mersenne hk) ▸ hLT hq)
        refine ⟨(k-(t+3))/2,?_⟩
        rw [hk]; congr 1; omega)
      refine hh.trans ?_
      field_simp [hY.ne']; linarith
    · have hab := point (q:=a) (d:=1) (v:=3/2) (by omega) ha (le_of_eq (coeff_B (happ h10)))
      have hh := tail (L.erase a) 5 (by omega) (Finset.Subset.trans (Finset.erase_subset _ _) hLT) (by
        intro q hq
        obtain ⟨hqa,hqL⟩ := Finset.mem_erase.mp hq
        obtain ⟨k,hk,hkt,hkp,hko⟩ := good q hqL
        have hn1 : k≠t+1 := by rintro rfl; exact hqa (mem_mersenne hk)
        have hn3 : k≠t+3 := by
          intro h
          have hh : 3∣k := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
          rcases hkp.eq_one_or_self_of_dvd _ hh with h|h <;> omega
        refine ⟨(k-(t+5))/2,?_⟩
        rw [hk]; congr 1; omega)
      refine (peel L w a hab.1).trans ((add_le_add hab.2 hh).trans ?_)
      field_simp [hY.ne']; linarith
    · have h10 : t%10=6 := by omega
      have h4 : t%4=0 := by omega
      have hab := point (q:=a) (d:=1) (v:=3/2) (by omega) ha (le_of_eq (coeff_B (happ h10)))
      have hbb := point (q:=b) (d:=3) (v:=7/4) (by omega) hb (coeff_D (hbpp h4))
      have hh := tail ((L.erase a).erase b) 7 (by omega)
        ((Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hLT)) (by
        intro q hq
        obtain ⟨hqb,hq'⟩ := Finset.mem_erase.mp hq
        obtain ⟨hqa,hqL⟩ := Finset.mem_erase.mp hq'
        obtain ⟨k,hk,hkt,hkp,hko⟩ := good q hqL
        have hn1 : k≠t+1 := by rintro rfl; exact hqa (mem_mersenne hk)
        have hn3 : k≠t+3 := by rintro rfl; exact hqb (mem_mersenne hk)
        have hn5 : k≠t+5 := by
          intro h
          have hh : 3∣k := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
          rcases hkp.eq_one_or_self_of_dvd _ hh with h|h <;> omega
        refine ⟨(k-(t+7))/2,?_⟩
        rw [hk]; congr 1; omega)
      have hrest := (peel (L.erase a) w b hbb.1).trans (add_le_add hbb.2 hh)
      refine (peel L w a hab.1).trans ((add_le_add hab.2 hrest).trans ?_)
      field_simp [hY.ne']; linarith
  apply gap_of_mass hp (by positivity) (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith) hA
  refine (hSum.trans hmain).trans (le_of_eq ?_)
  dsimp [Y]
  have hpow : (0:ℚ) < 2^t := by positivity
  have h0 : (1/(2:ℚ)^t)≠1 := by
    intro h
    rw [div_eq_iff hpow.ne'] at h
    linarith
  field_simp

end E11MixedMod60.Witness

namespace E11MixedMod60
open Finset Erdos1052
open E11HighLevelProof
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

private theorem dyadic_classes (j : ℕ) : (2:ℕ)^(j+2)%60=4 ∨
    (2:ℕ)^(j+2)%60=8 ∨ (2:ℕ)^(j+2)%60=16 ∨ (2:ℕ)^(j+2)%60=32 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have next : (2:ℕ)^(j+1+2)%60=((2:ℕ)^(j+2)%60)*2%60 := by
      rw [show j+1+2=(j+2)+1 by omega, pow_succ, Nat.mul_mod]
    rcases ih with h|h|h|h <;> rw [next,h] <;> decide

private theorem prime_class {s : ℕ} (hs : 3 ≤ s) (pr : ((2:ℕ)^s+1).Prime) :
    (2:ℕ)^s%60=16 := by
  have H := dyadic_classes (s-2)
  rw [show s-2+2=s by omega] at H
  have big : 8 ≤ (2:ℕ)^s := Nat.pow_le_pow_right (n:=2) (by decide) hs
  have no (d : ℕ) (lo : 1<d) (hi : d<2^s+1) (hd : d ∣ (2:ℕ)^s+1) : False := by
    rcases pr.eq_one_or_self_of_dvd _ hd with h|h <;> omega
  rcases H with h|h|h|h
  · exact False.elim (no 5 (by decide) (by omega) (Nat.dvd_of_mod_eq_zero (by omega)))
  · exact False.elim (no 3 (by decide) (by omega) (Nat.dvd_of_mod_eq_zero (by omega)))
  · exact h
  · exact False.elim (no 3 (by decide) (by omega) (Nat.dvd_of_mod_eq_zero (by omega)))

private theorem field_clear {x y c sn dn : ℚ} (hx : 0<x) (hy : 0<y) (hd : 0<dn)
    (f : y+1=(x+1)*c) (v : sn/dn=(1+1/x)/(1+1/y)) :
    c*x*sn=y*dn := by
  have reform : (1+1/x)/(1+1/y)=((x+1)*y)/(x*(y+1)) := by
    field_simp
  have eq := (div_eq_div_iff hd.ne' (show x*(y+1)≠0 by positivity)).mp (v.trans reform)
  rw [f] at eq
  apply mul_left_cancel₀ (a:=x+1) (by positivity)
  linear_combination eq

private theorem closed_of_normalization {b u c : ℕ} {T : Finset ℕ}
    (fac : 2^(b*u)+1=(2^b+1)*c) (hT : ∀p∈T,p.Prime)
    (A : (∏p∈T, (1+1/(p:ℚ)))=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u)) :
    ∀p∈T, ∀r, r.Prime → r≠2 → r∣p+1 → r∈T := by
  classical
  have fc : ((2:ℚ)^b)^u+1=((2:ℚ)^b+1)*c := by
    exact_mod_cast (show ((2:ℕ)^b)^u+1=(2^b+1)*c by simpa only [pow_mul] using fac)
  rw [EvenE11Adapt.E11TwoForest.abundance hT] at A
  have dd : 0<(∏q∈T,q : ℕ) := Finset.prod_pos fun q hq => (hT q hq).pos
  have hrat := field_clear (show (0:ℚ)<2^b by positivity)
    (show (0:ℚ)<((2:ℚ)^b)^u by positivity) (show (0:ℚ)<(∏q∈T,q : ℕ) by exact_mod_cast dd) fc A
  have bal : c*(2^b)*(∏q∈T,(q+1))=((2^b)^u)*(∏q∈T,q) := by exact_mod_cast hrat
  intro p hp r prime nt d
  have hd : r ∣ ((2^b)^u)*(∏q∈T,q) := bal ▸ (d.trans (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp)).mul_left _
  rcases prime.dvd_mul.mp hd with h|h
  · exact False.elim (nt ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp
      (prime.dvd_of_dvd_pow (prime.dvd_of_dvd_pow h))))
  · obtain ⟨z,hz,dz⟩ := (Prime.dvd_finsetProd_iff prime.prime _).mp h
    exact ((Nat.prime_dvd_prime_iff_eq prime (hT z hz)).mp dz) ▸ hz

/-- At every dyadic level at least twenty, the binary exponent in the
exponent-eleven branch of the sole repeated odd prime 3 has no odd multiplier. -/
theorem high_geometric_absent {n s u : ℕ} (hn : IsUnitaryPerfect n)
    (hr : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3) (he : n.factorization 3=11)
    (s20 : 20 ≤ s) (su : Odd u) (hu : 1<u) (shape : padicValNat 2 n=2^s*u) : False := by
  have multi : 2^20 ∣ 2^s := pow_dvd_pow 2 s20
  have big : 55≤2^s := (by decide : 55≤2^20).trans (Nat.pow_le_pow_right (by decide : 0<2) s20)
  have pup : 3≤u := by have := Nat.odd_iff.mp su; omega
  have five := ElevenLeaves.five_dvd_unitary n hn hr he
  obtain ⟨Q,val,E,f,ban,_⟩ := E11HighOrders.stripped_data hn hr he five
  have pair (z : ℕ) (hz : z∈Q) := And.intro (val z hz).1 (val z hz).2.1
  have bk : ∀z,z.Prime → z∣6561 → z∈({3}:Finset ℕ) := prime_dvd_prime_pow (e:=8) Nat.prime_three
  obtain ⟨_,_,un,_,_,_,_,_⟩ := facts pair bk E
  apply E11HighGeom.split_trigger (fun _ _ _ h=>EvenE11Adapt.EvenGap.wide_forbidden h)
    val E f ban big multi su (by omega) shape
  intro c hc T sub _ _
  by_cases mr : 2^(2^s+1)-1∈T
  swap
  · exact Or.inl mr
  have mp : (mersenne (2^s+1)).Prime := by simpa only [mersenne] using (val _ (sub mr)).1
  have res := prime_class (by omega : 3 ≤ s) (Nat.Prime.of_mersenne mp)
  right; right; intro A
  apply Witness.impossible T pup (by omega : 8≤2^s) (fun z hz => pair z (sub hz))
    (closed_of_normalization hc (fun z hz => (val z (sub hz)).1) A)
  · intro r rr x xx y yy dx dy
    have pr := val r (sub rr)
    exact un r pr.1 pr.2.1 (by simpa using pr.2.2) x (sub xx) y (sub yy) dx dy
  · simpa only [div_pow, one_pow] using A
  · exact Or.inr (Or.inr (Or.inr res))

end E11MixedMod60

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
  refine ⟨0,?_⟩
  intro n s k p e hn hr he hk hs hp p2 _ ep shape _ _ _
  have high : 20 ≤ s := by
    rw [hs]
    exact (by decide : 20≤2^5).trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
  have odd : Odd (p^e) := (hp.odd_of_ne_two p2).pow
  have large : 1<p^e := one_lt_pow₀ hp.one_lt ep.ne'
  exact (E11MixedMod60.high_geometric_absent hn hr he high odd large shape).elim

