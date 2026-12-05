import OMAStatements.S_oeis_a229610
import Mathlib

/-! Beyond two finite prime-path certificates, the interval inputs are Theorem
1 and corrected Table 2 in Cully-Hugill and Lee, arXiv:2103.05986v3, and
Theorem 4 of Axler, Integers 18 (2018), A52. -/

namespace OMA.R_oeis_a229610_R1
open OMA.S_oeis_a229610 Filter Set
open scoped Topology

def H1 : Prop := ∀ i : Fin 4,
  (![0.928655,1.447047,2.038260,4.753271] : Fin 4 → ℝ) i ≤
    (T i.val 22 : ℝ)/3^23

def H2 : Prop := ∀ i : Fin 4, (T i.val 75 : ℝ)/3^76 <
  (![0.928656,1.447048,2.038261,4.753272] : Fin 4 → ℝ) i * (1-(3:ℝ)/100000000)

def H3 : Prop := ∀ x : ℝ, Real.exp 75 < x → ∃ p : ℕ,
  p.Prime ∧ x*(1-1/174043000000) < p ∧ (p:ℝ) ≤ x

def H4 : Prop := ∀ x : ℝ, 6034256 ≤ x → ∃ p : ℕ,
  p.Prime ∧ x < p ∧ (p:ℝ) ≤ x*(1+0.087/(Real.log x)^3)

theorem step_mem (p : ℕ) : (step p).Prime ∧ 3*p < step p := by
  have hne : ({q : ℕ | q.Prime ∧ 3*p < q} : Set ℕ).Nonempty := by
    obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (3*p+1)
    exact ⟨q,hprime,by omega⟩
  exact Nat.sInf_mem hne

theorem step_upper {p q : ℕ} (hq : q.Prime) (h : 3*p < q) : step p ≤ q :=
  csInf_le' (show q ∈ {n : ℕ | n.Prime ∧ 3*p < n} from ⟨hq,h⟩)

theorem succ_eq (r k : ℕ) : T r (k+1) = step (T r k) :=
  Function.iterate_succ_apply' step k (start r)

theorem ratio_mono (r : ℕ) : Monotone (fun k : ℕ => (T r k : ℝ)/3^(k+1)) := by
  apply monotone_nat_of_le_succ
  intro k
  have hb : 3*T r k ≤ T r (k+1) := by rw [succ_eq]; exact (step_mem _).2.le
  have hr : 3*(T r k : ℝ) ≤ T r (k+1) := by exact_mod_cast hb
  change (T r k : ℝ)/3^(k+1) ≤ (T r (k+1) : ℝ)/3^(k+1+1)
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ (3:ℝ) (k+1)]
  nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ (3:ℝ)^(k+1) by positivity)]

theorem growth (r : ℕ) : ∀ k : ℕ, 2*3^k ≤ T r (k+1) := by
  intro k
  induction k with
  | zero => simpa [succ_eq] using (step_mem (T r 0)).1.two_le
  | succ k ih =>
    have hs : 3*T r (k+1) ≤ T r (k+1+1) := by rw [succ_eq r (k+1)]; exact (step_mem _).2.le
    rw [pow_succ]
    omega

theorem gap_upper (hmedium : H3) (hlarge : H4) (r k : ℕ) (hk : 75 ≤ k) :
    (T r (k+1) : ℝ) ≤ (3*(T r k : ℝ))*
      (1+(if k < 2500 then (1:ℝ)/170000000000 else 1/(10*(k:ℝ)^3))) := by
  let X : ℝ := 3*(T r k : ℝ)
  have hg : 2*(3:ℝ)^k ≤ X := by
    cases k with
    | zero => omega
    | succ j =>
      have h : (2:ℝ)*3^j ≤ T r (j+1) := by exact_mod_cast growth r j
      dsimp only [X]
      rw [pow_succ]
      linarith
  have he : Real.exp (k:ℝ) < X := by
    calc Real.exp (k:ℝ) = (Real.exp 1)^k := by simpa using Real.exp_nat_mul 1 k
         _ ≤ (3:ℝ)^k := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le k
         _ < X := by linarith [show 0 < (3:ℝ)^k by positivity]
  have xp : 0 < X := (Real.exp_pos _).trans he
  have enter {q : ℕ} (hq : q.Prime) (hxq : X < q) : (T r (k+1) : ℝ) ≤ q := by
    dsimp only [X] at hxq
    have hnat : 3*T r k < q := by exact_mod_cast hxq
    rw [succ_eq]
    exact_mod_cast step_upper hq hnat
  by_cases hb : k < 2500
  · rw [if_pos hb]
    let Y := X*(1+(1:ℝ)/170000000000)
    have ht : Real.exp 75 < Y := by
      have he75 : Real.exp 75 ≤ Real.exp (k:ℝ) := Real.exp_le_exp.mpr (by exact_mod_cast hk)
      dsimp only [Y]
      linarith
    obtain ⟨q,hq,hl,hu⟩ := hmedium _ ht
    have hxq : X < q := by dsimp only [Y] at hl; linarith
    exact (enter hq hxq).trans hu
  · rw [if_neg hb]
    have hk15 : (3:ℝ)^15 ≤ (3:ℝ)^k := pow_le_pow_right₀ (by norm_num) (by omega)
    have ht : (6034256:ℝ) ≤ X := by linarith [show (6034256:ℝ) ≤ 3^15 by norm_num]
    obtain ⟨q,hq,hl,hu⟩ := hlarge _ ht
    have hlog : (k:ℝ) ≤ Real.log X := (Real.le_log_iff_exp_le xp).mpr he.le
    have hkpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have herr : 0.087/(Real.log X)^3 ≤ 1/(10*(k:ℝ)^3) := by
      calc 0.087/(Real.log X)^3 ≤ 0.087/(k:ℝ)^3 :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hkpos.le hlog 3)
           _ ≤ (1/10)/(k:ℝ)^3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
           _ = _ := by ring
    exact (enter hq hl).trans (hu.trans (mul_le_mul_of_nonneg_left (by linarith) xp.le))

theorem budget_exists :
    ∃ B : ℕ → ℝ, B 75 = 0 ∧
      (∀ k : ℕ, 75 ≤ k → B k ≤ (3:ℝ)/100000000) ∧
      ∀ k : ℕ, 75 ≤ k →
        B k + (if k < 2500 then (1:ℝ)/170000000000 else 1/(10*(k:ℝ)^3)) ≤ B (k+1) := by
  let B (k : ℕ) : ℝ := if k < 2500 then ((k:ℝ)-75)/170000000000
    else 2425/170000000000 + 1/(20*2499^2) - 1/(20*((k:ℝ)-1)^2)
  refine ⟨B, by norm_num [B], ?_, ?_⟩
  · intro k _
    by_cases h : k < 2500
    · have hr : (k:ℝ) < 2500 := by exact_mod_cast h
      simp only [B, if_pos h]
      linarith
    · have hn : 0 ≤ 1/(20*((k:ℝ)-1)^2) := by positivity
      calc B k ≤ 2425/170000000000 + 1/(20*2499^2) := by
             dsimp only [B]
             rw [if_neg h]
             linarith
           _ ≤ _ := by norm_num
  · intro k _
    by_cases hn : k + 1 < 2500
    · have hk : k < 2500 := by omega
      simp only [B, if_pos hk, if_pos hn, Nat.cast_add, Nat.cast_one]
      linarith
    · by_cases hk : k < 2500
      · have he : k = 2499 := by omega
        subst k
        norm_num [B]
      · have hr : 2 ≤ (k:ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
        have hkpos : (0:ℝ) < k := by linarith
        have hmpos : (0:ℝ) < (k:ℝ)-1 := by linarith
        have heq : (1/(20*((k:ℝ)-1)^2) - 1/(20*(k:ℝ)^2)) - 1/(10*(k:ℝ)^3) =
            (3*(k:ℝ)-2)/(20*(k:ℝ)^3*((k:ℝ)-1)^2) := by
          field_simp [hkpos.ne', hmpos.ne']
          <;> ring
        have hpos : 0 ≤ (3*(k:ℝ)-2)/(20*(k:ℝ)^3*((k:ℝ)-1)^2) :=
          div_nonneg (by linarith) (by positivity)
        simp only [B, if_neg hk, if_neg hn, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        linarith


theorem ratio_bound (hm : H3) (hl : H4) (r : ℕ) :
    ∀ k : ℕ, (T r k : ℝ)/3^(k+1) ≤ ((T r 75 : ℝ)/3^76)/(1-(3:ℝ)/100000000) := by
  let a (k : ℕ) : ℝ := (T r k : ℝ)/3^(k+1)
  let d (k : ℕ) : ℝ := if k<2500 then 1/170000000000 else 1/(10*(k:ℝ)^3)
  let M := a 75 / (1-(3:ℝ)/100000000)
  have ha : 0 ≤ a 75 := by dsimp only [a]; positivity
  have hmpos : 0 ≤ M := div_nonneg ha (by norm_num)
  have heq : M * (1-(3:ℝ)/100000000) = a 75 := by dsimp only [M]; ring
  obtain ⟨B,hb,hmax,hinc⟩ := budget_exists
  have budget (k : ℕ) (hk : 75 ≤ k) : a 75 + M*B k ≤ M := by
    nlinarith only [heq,mul_le_mul_of_nonneg_left (hmax k hk) hmpos]
  have bound (k : ℕ) (hk : 75 ≤ k) : a k ≤ a 75 + M*B k := by
    induction k, hk using Nat.le_induction with
    | base => simp [hb]
    | succ k hk ih =>
      have hg := gap_upper hm hl r k hk
      have hstep : a (k+1) ≤ a k*(1+d k) := by
        dsimp only [a]
        rw [pow_succ (3:ℝ) (k+1)]
        calc (T r (k+1) : ℝ)/(3^(k+1)*3) ≤ (3*(T r k : ℝ)*(1+d k))/(3^(k+1)*3) :=
               div_le_div_of_nonneg_right hg (by positivity)
             _ = _ := by field_simp <;> ring
      have hd : 0 ≤ d k := by dsimp only [d]; split <;> positivity
      have haM := ih.trans (budget k hk)
      have hprod := mul_le_mul_of_nonneg_right haM hd
      have hinc' : B k + d k ≤ B (k+1) := hinc k hk
      have hbudget := mul_le_mul_of_nonneg_left hinc' hmpos
      nlinarith only [ih,hstep,hprod,hbudget]
  intro k
  change a k ≤ M
  by_cases hk : 75 ≤ k
  · exact (bound k hk).trans (budget k hk)
  · have hearly : a k ≤ a 75 := ratio_mono r (by omega)
    exact hearly.trans (by nlinarith only [heq,hmpos])

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a229610.main := by
  intro hlo hup hm hl
  let a (r k : ℕ) : ℝ := (T r k : ℝ)/3^(k+1)
  let M (r : ℕ) := a r 75/(1-(3:ℝ)/100000000)
  have hb (r : ℕ) : BddAbove (range (a r)) := by
    refine ⟨M r, ?_⟩
    rintro y ⟨k,rfl⟩
    exact ratio_bound hm hl r k
  have hlim (r : ℕ) : RowLimit r (⨆ k, a r k) :=
    tendsto_atTop_ciSup (ratio_mono r) (hb r)
  have band (i : Fin 4) : ∃ c : ℝ, RowLimit i.val c ∧
      (![0.928655,1.447047,2.038260,4.753271] : Fin 4 → ℝ) i ≤ c ∧
      c < (![0.928656,1.447048,2.038261,4.753272] : Fin 4 → ℝ) i := by
    refine ⟨_,hlim i.val,(hlo i).trans (le_ciSup (hb i.val) 22),?_⟩
    have hM : M i.val < (![0.928656,1.447048,2.038261,4.753272] : Fin 4 → ℝ) i :=
      (div_lt_iff₀ (by norm_num)).mpr (hup i)
    exact (ciSup_le (ratio_bound hm hl i.val)).trans_lt hM
  exact ⟨fun r => ⟨_,hlim r⟩,band 0,band 1,band 2,band 3⟩

end OMA.R_oeis_a229610_R1
