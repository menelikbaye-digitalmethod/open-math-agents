import OMAStatements.S_oeis_a284791
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Count
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Nth
import Mathlib.Order.Interval.Finset.Nat


namespace A284791Bits
open OMA.S_oeis_a284791

theorem tm_le (i : ℕ) : tm i ≤ 1 := by
  unfold tm
  omega

@[simp] theorem tm_zero : tm 0 = 0 := by simp [tm]

theorem tm_even (i : ℕ) : tm (2*i) = tm i := by
  by_cases h : i = 0
  · simp [h]
  unfold tm
  rw [Nat.digits_base_mul (by decide : 1 < 2) (by omega : 0 < i)]
  simp

theorem tm_odd (i : ℕ) : tm (2*i+1) = 1-tm i := by
  unfold tm
  rw [show 2 * i + 1 = 1 + 2 * i by omega,
    Nat.digits_add 2 (by decide) 1 i (by decide) (Or.inl (by decide))]
  simp only [List.sum_cons]
  omega

def transition (i : ℕ) : Prop := tm i ≠ tm (i+1)

instance (i : ℕ) : Decidable (transition i) := inferInstanceAs (Decidable (_ ≠ _))

def d (i : ℕ) : ℕ := Nat.count transition i

theorem transition_even (i : ℕ) : transition (2*i) := by
  unfold transition
  rw [tm_even, tm_odd]
  have := tm_le i
  omega

theorem transition_odd_iff (i : ℕ) : transition (2*i+1) ↔ ¬transition i := by
  unfold transition
  rw [tm_odd, show 2*i+1+1 = 2*(i+1) by omega, tm_even]
  have h := tm_le i
  have h' := tm_le (i+1)
  omega

theorem d_succ (i : ℕ) : d (i+1) = d i + if transition i then 1 else 0 :=
  Nat.count_succ transition i

theorem d_odd (i : ℕ) : d (2*i+1) = d (2*i)+1 := by
  rw [d_succ, if_pos (transition_even i)]

theorem d_even (i : ℕ) : d (2*i) = 2*i-d i := by
  induction i with
  | zero => simp [d]
  | succ i ih =>
    rw [show 2*(i+1) = (2*i+1)+1 by omega, d_succ (2*i+1), d_odd, ih,
      d_succ i]
    simp only [transition_odd_iff]
    have h := Nat.count_le transition (n := i)
    change d i ≤ i at h
    by_cases H : transition i <;> simp [H] <;> omega

theorem d_parity (i : ℕ) : d i % 2 = tm i := by
  induction i with
  | zero => simp [d]
  | succ i ih =>
    rw [d_succ]
    have h := tm_le i
    have h' := tm_le (i+1)
    by_cases H : transition i
    · rw [if_pos H]
      unfold transition at H
      omega
    · rw [if_neg H]
      unfold transition at H
      omega

theorem down_count (i : ℕ) :
    2*Nat.count (fun h => tm h=1 ∧ tm (h+1)=0) i = d i - tm i := by
  induction i with
  | zero => simp [d]
  | succ i ih =>
    rw [Nat.count_succ, d_succ]
    have h := tm_le i
    have h' := tm_le (i+1)
    have hi := d_parity i
    by_cases H : tm i = 0 <;> by_cases J : tm (i+1) = 0
    · simpa [transition, H, J] using ih
    · have J' : tm (i+1) = 1 := by omega
      simp [transition, H, J'] at *
      omega
    · have H' : tm i = 1 := by omega
      simp [transition, H', J] at *
      omega
    · have H' : tm i = 1 := by omega
      have J' : tm (i+1) = 1 := by omega
      simpa [transition, H', J'] using ih

theorem not_run3 (i : ℕ) : transition i ∨ transition (i+1) := by
  by_cases h : i % 2 = 0
  · left
    rw [show i = 2*(i/2) by omega]
    exact transition_even _
  · right
    rw [show i+1 = 2*((i+1)/2) by omega]
    exact transition_even _

end A284791Bits



open Set Filter
open scoped Topology

namespace A284791Limit

variable {p : ℕ → Prop} [DecidablePred p]

omit [DecidablePred p] in
lemma infinite_of_no_gap (h : ∀ i, p i ∨ p (i+1)) : (Set.ofPred p).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  rcases h (n+1) with h₁ | h₂
  · exact ⟨n+1, h₁, by omega⟩
  · exact ⟨n+2, h₂, by omega⟩

private lemma linear_error
    (heven : ∀ i, Nat.count p (2*i) = 2*i - Nat.count p i)
    (hodd : ∀ i, Nat.count p (2*i+1) = Nat.count p (2*i)+1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, |3*(Nat.count p n : ℝ)-2*(n:ℝ)| ≤ ε*n+C := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  have hεN : 1 < ε*(N:ℝ) := by
    have h := (div_lt_iff₀ hε).mp hN
    simpa [mul_comm] using h
  let E (n : ℕ) : ℝ := 3*(Nat.count p n : ℝ)-2*(n:ℝ)
  have e₀ (i : ℕ) : E (2*i) = - E i := by
    have hc : Nat.count p i ≤ i := Nat.count_le p
    unfold E
    rw [heven, Nat.cast_sub (by omega : Nat.count p i ≤ 2*i)]
    push_cast
    ring
  have e₁ (i : ℕ) : E (2*i+1) = - E i + 1 := by
    unfold E
    rw [hodd, Nat.cast_add, Nat.cast_one]
    have e := e₀ i
    dsimp [E] at e
    push_cast at *
    linarith
  refine ⟨4*(N:ℝ), ?_⟩
  change ∀ n : ℕ, |E n| ≤ ε*(n:ℝ)+4*(N:ℝ)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2*N ≤ n
    · let q := n/2
      have hq : N ≤ q := by dsimp [q]; omega
      have hpos : 0 < N := by
        by_contra! h
        have he : N=0 := by omega
        norm_num [he] at hεN
      have hqn : q < n := by dsimp [q]; omega
      have hgap : (N:ℝ) + (q:ℝ) ≤ n := by
        exact_mod_cast (show N+q ≤ n by dsimp [q]; omega)
      have hmul := mul_le_mul_of_nonneg_left hgap hε.le
      have hr : |E n| ≤ |E q| + 1 := by
        have hh : n=2*q ∨ n=2*q+1 := by dsimp [q]; omega
        rcases hh with h | h
        · rw [h,e₀,abs_neg]
          linarith
        · rw [h,e₁]
          simpa using abs_add_le (-E q) (1:ℝ)
      linarith [ih q hqn]
    · have hcount : (Nat.count p n : ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.count_le p (n:=n)
      have hnonneg : 0 ≤ (Nat.count p n : ℝ) := by positivity
      have hsmall : (n:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast (show n ≤ 2*N by omega)
      have hep : 0 ≤ ε*(n:ℝ) := by positivity
      apply abs_le.mpr
      dsimp [E]
      constructor <;> linarith

lemma count_ratio
    (heven : ∀ i, Nat.count p (2*i) = 2*i - Nat.count p i)
    (hodd : ∀ i, Nat.count p (2*i+1) = Nat.count p (2*i)+1) :
    Tendsto (fun n : ℕ => (Nat.count p n : ℝ)/(n:ℝ)) atTop (𝓝 (2/3:ℝ)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨C,hC⟩ := linear_error heven hodd ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (max (C/ε) 0)
  refine ⟨K, fun n hn => ?_⟩
  have hn' : max (C/ε) 0 < (n:ℝ) := hK.trans_le (by exact_mod_cast hn)
  have hnpos : 0 < (n:ℝ) := (le_max_right _ _).trans_lt hn'
  have hCn : C < ε*(n:ℝ) := by
    have hc := (div_lt_iff₀ hε).mp ((le_max_left _ _).trans_lt hn')
    simpa [mul_comm] using hc
  have hEq : (Nat.count p n : ℝ)/(n:ℝ) - 2/3 =
      (3*(Nat.count p n : ℝ)-2*(n:ℝ))/(3*(n:ℝ)) := by
    field_simp
  rw [Real.dist_eq, hEq, abs_div, abs_of_pos (by positivity : (0:ℝ)<3*(n:ℝ))]
  apply (div_lt_iff₀ (by positivity)).mpr
  have hp : 0 < ε*(n:ℝ) := by positivity
  nlinarith [hC n]

lemma selector_ratio (sel : ℕ → ℕ) (hsel : ∀ n, Nat.count p (sel n) = n)
    (heven : ∀ i, Nat.count p (2*i) = 2*i - Nat.count p i)
    (hodd : ∀ i, Nat.count p (2*i+1) = Nat.count p (2*i)+1) :
    Tendsto (fun n : ℕ => (sel n : ℝ)/(n:ℝ)) atTop (𝓝 (3/2:ℝ)) := by
  have hup : Tendsto sel atTop atTop :=
    tendsto_atTop_mono (fun i => by simpa only [id_eq, hsel i] using Nat.count_le p (n:=sel i)) tendsto_id
  have hd := (count_ratio heven hodd).comp hup
  have he := hd.inv₀ (show (2/3:ℝ) ≠ 0 by norm_num)
  simp only [Function.comp_apply, hsel, inv_div] at he
  exact he

lemma shifted_ratio_bounded (f sel : ℕ → ℕ) (B : ℝ)
    (hformula : ∀ n, |(f (n+2):ℝ)-((sel n:ℝ)+(3/2:ℝ)*(n:ℝ))| ≤ B)
    (hs : Tendsto (fun n : ℕ => (sel n:ℝ)/(n:ℝ)) atTop (𝓝 (3/2:ℝ))) :
    Tendsto (fun n : ℕ => (f n:ℝ)/(n:ℝ)) atTop (𝓝 3) := by
  let err (n : ℕ) : ℝ := (f (n+2):ℝ)-((sel n:ℝ)+(3/2:ℝ)*(n:ℝ))
  have hinv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n : ℕ => B/(n:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul B
  have herr : Tendsto (fun n : ℕ => err n/(n:ℝ)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n : ℕ => -(B/(n:ℝ))) atTop (𝓝 0) := by
      simpa only [neg_zero] using hb.neg
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hneg hb
    · intro n
      dsimp only
      rw [← neg_div]
      exact div_le_div_of_nonneg_right ((abs_le.mp (hformula n)).1) (by positivity)
    · intro n
      exact div_le_div_of_nonneg_right ((abs_le.mp (hformula n)).2) (by positivity)
  have hne : ∀ᶠ n : ℕ in atTop, (n:ℝ) ≠ 0 :=
    (eventually_ge_atTop 1).mono fun n hn => by exact_mod_cast (show n ≠ 0 by omega)
  have hp : Tendsto (fun n : ℕ => (f (n+2):ℝ)/(n:ℝ)) atTop (𝓝 3) := by
    have h := (hs.add_const (3/2:ℝ)).add herr
    norm_num at h
    refine h.congr' (hne.mono fun n hn => ?_)
    dsimp [err]
    field_simp
    ring
  have hq : Tendsto (fun n : ℕ => ((n:ℝ)+2)/(n:ℝ)) atTop (𝓝 1) := by
    have h := (hinv.const_mul (2:ℝ)).const_add 1
    norm_num at h
    refine h.congr' (hne.mono fun n hn => ?_)
    field_simp
  have hfinal := hp.div hq one_ne_zero
  rw [div_one] at hfinal
  apply (tendsto_add_atTop_iff_nat 2).mp
  refine hfinal.congr' (hne.mono fun n hn => ?_)
  change ((f (n+2):ℝ)/(n:ℝ))/(((n:ℝ)+2)/(n:ℝ)) = (f (n+2):ℝ)/(((n+2:ℕ):ℝ))
  push_cast
  have hpos : (0:ℝ) < (n:ℝ)+2 := by positivity
  field_simp [hpos.ne']

lemma shifted_ratio (f sel off : ℕ → ℕ)
    (hformula : ∀ n, f (n+2) = sel n+(3*n)/2+off n)
    (hb : ∀ n, off n ≤ 5)
    (hs : Tendsto (fun n : ℕ => (sel n:ℝ)/(n:ℝ)) atTop (𝓝 (3/2:ℝ))) :
    Tendsto (fun n : ℕ => (f n:ℝ)/(n:ℝ)) atTop (𝓝 3) := by
  refine shifted_ratio_bounded f sel 6 (fun n => ?_) hs
  rw [hformula]
  push_cast
  have hlow : 2*(((3*n)/2:ℕ):ℝ) ≤ 3*(n:ℝ) := by
    exact_mod_cast (show 2*((3*n)/2) ≤ 3*n by omega)
  have hhigh : 3*(n:ℝ) ≤ 2*(((3*n)/2:ℕ):ℝ)+1 := by
    exact_mod_cast (show 3*n ≤ 2*((3*n)/2)+1 by omega)
  have hoff : (off n:ℝ) ≤ 5 := by exact_mod_cast hb n
  have hoff0 : 0 ≤ (off n:ℝ) := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end A284791Limit





namespace A284791Transfer

open OMA.S_oeis_a284791 A284791Bits

def down (h : ℕ) : Prop := tm h = 1 ∧ tm (h+1) = 0

instance : DecidablePred down := fun h => inferInstanceAs (Decidable (tm h = 1 ∧ tm (h+1) = 0))

def D := Nat.count down

theorem start_iff (q : ℕ) : inS q ↔ ∃ h, q = 2*h ∧ down h := by
  have ht (h : ℕ) : inS (2*h) ↔ down h := by
    unfold inS down
    rw [show 2*h+2 = 2*(h+1) by omega, show 2*h+3 = 2*(h+1)+1 by omega]
    rw [tm_even,tm_odd,tm_even,tm_odd]
    omega
  constructor
  · intro hs
    by_cases h : q%2=0
    · have he : q=2*(q/2) := by omega
      exact ⟨q/2,he,(ht _).mp (he ▸ hs)⟩
    · have he : q=2*(q/2)+1 := by omega
      have h1 : q+1=2*(q/2+1) := by omega
      have h2 : q+2=2*(q/2+1)+1 := by omega
      obtain ⟨_,hs1,hs2,_⟩ := hs
      rw [h1,tm_even] at hs1
      rw [h2,tm_odd] at hs2
      omega
  · rintro ⟨h,rfl,hh⟩
    exact (ht _).mpr hh

theorem start_even (h : ℕ) : inS (2*h) ↔ down h := by
  rw [start_iff]
  constructor
  · rintro ⟨u,hu,hd⟩
    have : h=u := by omega
    simpa [this] using hd
  · exact fun hd => ⟨h,rfl,hd⟩

theorem start_odd (h : ℕ) : ¬ inS (2*h+1) := by
  rw [start_iff]
  rintro ⟨u,hu,_⟩
  omega

def prev (h : ℕ) : Prop := ∃ u, h=u+1 ∧ down u

theorem prev_zero : ¬ prev 0 := by simp [prev]

theorem prev_succ (h : ℕ) : prev (h+1) ↔ down h := by
  unfold prev
  constructor
  · rintro ⟨u,hu,hd⟩
    have : h=u := by omega
    simpa [this] using hd
  · exact fun hd => ⟨h,rfl,hd⟩

theorem tail_even (h : ℕ) : tail (2*h) ↔ prev h := by
  unfold tail prev
  constructor
  · rintro ⟨q,hq,hle,hs⟩
    obtain ⟨u,rfl,hu⟩ := (start_iff _).mp hs
    exact ⟨u,by omega,hu⟩
  · rintro ⟨u,rfl,hu⟩
    exact ⟨2*u,by omega,by omega,(start_even _).mpr hu⟩

theorem tail_odd (h : ℕ) : tail (2*h+1) ↔ down h ∨ prev h := by
  unfold tail prev
  constructor
  · rintro ⟨q,hq,hle,hs⟩
    obtain ⟨u,rfl,hu⟩ := (start_iff _).mp hs
    by_cases hh : h=u
    · simpa [hh] using Or.inl hu
    · exact Or.inr ⟨u,by omega,hu⟩
  · rintro (hu | ⟨u,rfl,hu⟩)
    · exact ⟨2*h,by omega,by omega,(start_even _).mpr hu⟩
    · exact ⟨2*u,by omega,by omega,(start_even _).mpr hu⟩

theorem prev_not_down {h : ℕ} (hp : prev h) : ¬ down h := by
  rintro ⟨hd1,hd2⟩
  obtain ⟨u,rfl,_,hu⟩ := hp
  omega

def surv (q : ℕ) : Prop := keep q ∧ letter q = 1

theorem surv_even (h : ℕ) : surv (2*h) ↔ tm h=1 ∧ tm (h+1)=1 := by
  unfold surv keep letter
  rw [tail_even,tm_even]
  by_cases hh : inS (2*h)
  · have hd := (start_even _).mp hh
    simp [hh,hd.2]
  · rw [if_neg hh]
    constructor
    · rintro ⟨hp,ht⟩
      refine ⟨ht,?_⟩
      have h1 := tm_le (h+1)
      by_contra h0
      exact hh ((start_even _).mpr ⟨ht,by omega⟩)
    · rintro ⟨ht,ht'⟩
      refine ⟨?_,ht⟩
      rintro ⟨u,hu,_,hu'⟩
      rw [hu] at ht
      omega

theorem surv_odd (h : ℕ) :
    surv (2*h+1) ↔ tm h=0 ∧ (h=0 ∨ tm (h-1)=0) := by
  unfold surv keep letter
  rw [tail_odd,if_neg (start_odd _),tm_odd]
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨by omega,?_⟩
    by_cases hz : h=0
    · exact Or.inl hz
    · refine Or.inr ?_
      have h1 := tm_le (h-1)
      by_contra hne
      apply ha
      right
      have harg : h-1+1=h := by omega
      exact ⟨h-1,by omega,by omega, by rw [harg]; omega⟩
  · rintro ⟨ht,ha⟩
    refine ⟨?_,by omega⟩
    rintro (⟨hd,_⟩ | ⟨u,hu,hd,_⟩)
    · omega
    · rcases ha with hz | hz
      · omega
      · have h' : h-1=u := by omega
        rw [h'] at hz
        omega

def q (i : ℕ) : ℕ := if tm i=0 then 4*i+2 else 4*i+5

theorem q_strict : StrictMono q := by
  intro a b hab
  unfold q
  split <;> split <;> omega

theorem q_lower (i : ℕ) : 1 < q i := by unfold q; split <;> omega

theorem surv_iff (x : ℕ) : surv x ↔ x=1 ∨ ∃ i, transition i ∧ x=q i := by
  constructor
  · intro hx
    let h := x/2
    if he : x%2=0 then
      have hx' : x=2*h := by dsimp [h]; omega
      rw [hx',surv_even] at hx
      have hh : h%2=1 := by
        by_contra! hno
        have h0 : h=2*(h/2) := by omega
        have h1 : h+1=2*(h/2)+1 := by omega
        have ha := hx.1
        have hb := hx.2
        rw [h0,tm_even] at ha
        rw [h1,tm_odd] at hb
        omega
      let i := h/2
      have h0 : h=2*i+1 := by dsimp [i]; omega
      have h1 : h+1=2*(i+1) := by omega
      have hA := hx.1
      have hB := hx.2
      rw [h0,tm_odd] at hA
      rw [h1,tm_even] at hB
      have ht : tm i=0 := by omega
      exact Or.inr ⟨i, (show tm i≠tm (i+1) by omega), by simp [q,ht]; omega⟩
    else
      have hx' : x=2*h+1 := by dsimp [h]; omega
      rw [hx',surv_odd] at hx
      by_cases hz : h=0
      · exact Or.inl (by omega)
      · have hh : tm (h-1)=0 := hx.2.resolve_left hz
        have hev : h%2=0 := by
          by_contra hv
          have h0 : h=2*(h/2)+1 := by omega
          have h1 : h-1=2*(h/2) := by omega
          have hv0 := hx.1
          rw [h0,tm_odd] at hv0
          rw [h1,tm_even] at hh
          omega
        let i := h/2-1
        have h0 : h=2*(i+1) := by dsimp [i]; omega
        have h1 : h-1=2*i+1 := by omega
        have ht := hx.1
        rw [h0,tm_even] at ht
        rw [h1,tm_odd] at hh
        have hi : tm i=1 := by have := tm_le i; omega
        exact Or.inr ⟨i, (show tm i≠tm (i+1) by omega), by simp [q,hi]; omega⟩
  · rintro (rfl | ⟨i,hi,rfl⟩)
    · have h : surv (2*0+1) := (surv_odd _).mpr ⟨tm_zero,Or.inl rfl⟩
      exact h
    · unfold q
      split
      · rename_i h0
        have hi' : tm (i+1)=1 := by unfold transition at hi; have := tm_le (i+1); omega
        rw [show 4*i+2=2*(2*i+1) by omega,surv_even,tm_odd,show 2*i+1+1=2*(i+1) by omega,tm_even,h0,hi']
        decide
      · rename_i h0
        have hi0 : tm i=1 := by have := tm_le i; omega
        have hi' : tm (i+1)=0 := by unfold transition at hi; have := tm_le (i+1); omega
        rw [show 4*i+5=2*(2*(i+1))+1 by omega,surv_odd,tm_even,hi']
        refine ⟨rfl,Or.inr ?_⟩
        rw [show 2*(i+1)-1=2*i+1 by omega,tm_odd,hi0]


noncomputable section
open Classical
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def bit (P : Prop) : ℕ := if P then 1 else 0

theorem bit_prev (h : ℕ) : bit (prev (h+1)) = bit (down h) := by rw [prev_succ]

theorem bit_tail_pair (h : ℕ) :
    bit (tail (2*h)) + bit (tail (2*h+1)) = 2 * bit (prev h) + bit (down h) := by
  rw [tail_even,tail_odd]
  by_cases hp : prev h
  · have hn := prev_not_down hp
    simp [bit,hp,hn]
  · by_cases hd : down h <;> simp [bit,hp,hd]

theorem count_tail_even (h : ℕ) :
    Nat.count tail (2*h) + 2 * bit (prev h) = 3*D h := by
  induction h with
  | zero => simp [bit,prev_zero,D]
  | succ h ih =>
    have hpair := bit_tail_pair h
    rw [show 2*(h+1)=2*h+1+1 by omega,Nat.count_succ,Nat.count_succ,bit_prev]
    have hD : D (h+1) = D h + bit (down h) := by
      unfold D bit
      rw [Nat.count_succ]
      by_cases hh : down h <;> simp [hh]
    change Nat.count tail (2*h) + bit (tail (2*h)) + bit (tail (2*h+1))
      + 2 * bit (down h) = 3*D (h+1)
    omega

theorem count_tail_odd (h : ℕ) :
    Nat.count tail (2*h+1) + bit (prev h) = 3*D h := by
  have hh := count_tail_even h
  rw [Nat.count_succ,tail_even]
  change Nat.count tail (2*h) + bit (prev h) + bit (prev h) = _
  omega

theorem count_keep_add_tail (x : ℕ) : Nat.count keep x + Nat.count tail x = x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.count_succ,Nat.count_succ]
    by_cases h : tail x <;> simp [keep,h] <;> omega

theorem count_q (i : ℕ) (hi : transition i) :
    Nat.count keep (q i) + 1 = i + (3*d i)/2 + (if tm i=0 then 3 else 5) := by
  have hd_even := d_even i
  have hd_le : d i ≤ i := Nat.count_le _
  have hp := d_parity i
  have hdD : 2*D (2*i) = d (2*i) - tm (2*i) := down_count _
  rw [tm_even] at hdD
  have hsum := count_keep_add_tail (q i)
  unfold q at hsum ⊢
  by_cases ht : tm i = 0
  · simp only [if_pos ht] at hsum ⊢
    have hq : 4*i+2 = 2*(2*i+1) := by omega
    have htail := count_tail_even (2*i+1)
    rw [← hq] at htail
    have hprev : ¬ prev (2*i+1) := by
      rw [prev_succ]
      simp [down,tm_even,ht]
    have hD : D (2*i+1) = D (2*i) := by
      unfold D
      rw [Nat.count_succ]
      simp [down,tm_even,ht]
    rw [hD] at htail
    simp only [bit,if_neg hprev,Nat.mul_zero,Nat.add_zero] at htail
    omega
  · have ht1 : tm i=1 := by have := tm_le i; omega
    have hnext : tm (i+1)=0 := by unfold transition at hi; have := tm_le (i+1); omega
    simp only [if_neg ht] at hsum ⊢
    have hq : 4*i+5 = 2*(2*i+2)+1 := by omega
    have htail := count_tail_odd (2*i+2)
    rw [← hq] at htail
    have hN : ¬ down (2*i+1) := by simp [down,tm_odd,ht1]
    have hD0 : down (2*i) := by simp [down,tm_even,tm_odd,ht1]
    have hprev : ¬ prev (2*i+2) := by rw [show 2*i+2=(2*i+1)+1 by omega,prev_succ]; exact hN
    have hD : D (2*i+2) = D (2*i)+1 := by
      unfold D
      rw [show 2*i+2=(2*i+1)+1 by omega,Nat.count_succ,Nat.count_succ,if_neg hN,if_pos hD0]
    rw [hD] at htail
    simp only [bit,if_neg hprev,Nat.add_zero] at htail
    omega

theorem transition_inf : Set.Infinite {i : ℕ | transition i} := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  rcases not_run3 (n+1) with h | h
  · exact ⟨n+1,h,by omega⟩
  · exact ⟨n+2,h,by omega⟩

theorem keep_inf : Set.Infinite {i : ℕ | keep i} := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  obtain ⟨i,hi,hin⟩ := (Set.infinite_iff_exists_gt.mp transition_inf) n
  have hs : surv (q i) := (surv_iff _).mpr (Or.inr ⟨i,hi,rfl⟩)
  refine ⟨q i,hs.1,?_⟩
  unfold q
  split <;> omega

def orig : ℕ → ℕ
  | 0 => 1
  | n+1 => q (Nat.nth transition n)

theorem orig_strict : StrictMono orig := by
  intro m n h
  cases n with
  | zero => omega
  | succ n =>
    cases m with
    | zero => exact q_lower _
    | succ m => exact q_strict ((Nat.nth_strictMono transition_inf) (by omega))

theorem orig_range : Set.range orig = {x | surv x} := by
  ext x
  change (∃ n,orig n=x) ↔ surv x
  rw [surv_iff]
  constructor
  · rintro ⟨n,rfl⟩
    cases n with
    | zero => exact Or.inl rfl
    | succ n => exact Or.inr ⟨_,Nat.nth_mem_of_infinite transition_inf n,rfl⟩
  · rintro (rfl | ⟨i,hi,rfl⟩)
    · exact ⟨0,rfl⟩
    · refine ⟨Nat.count transition i+1,?_⟩
      change q (Nat.nth transition (Nat.count transition i)) = q i
      rw [Nat.nth_count hi]

def compact (n : ℕ) := Nat.count keep (orig n)

theorem compact_strict : StrictMono compact := by
  intro m n h
  have hh : surv (orig m) := by
    have hm : orig m ∈ Set.range orig := ⟨m,rfl⟩
    rwa [orig_range] at hm
  exact Nat.count_strict_mono hh.1 (orig_strict h)

theorem compact_range : Set.range compact = {k | bval k=1} := by
  ext k
  change (∃ n,compact n=k) ↔ bval k=1
  constructor
  · rintro ⟨n,rfl⟩
    have hs : surv (orig n) := by
      have hm : orig n ∈ Set.range orig := ⟨n,rfl⟩
      rwa [orig_range] at hm
    unfold compact bval
    rw [Nat.nth_count hs.1]
    exact hs.2
  · intro hb
    have hs : surv (Nat.nth keep k) := ⟨Nat.nth_mem_of_infinite keep_inf k,hb⟩
    obtain ⟨n,hn⟩ := (show Nat.nth keep k ∈ Set.range orig by rw [orig_range]; exact hs)
    refine ⟨n,?_⟩
    unfold compact
    rw [hn,Nat.count_nth_of_infinite keep_inf]

theorem enum_nth {p : ℕ → Prop} (f : ℕ → ℕ) (hf : StrictMono f)
    (hr : Set.range f = {x | p x}) (n : ℕ) :
    Nat.nth p n = f n := by
  have hI : (Set.ofPred p).Infinite := by
    rw [show Set.ofPred p = {x | p x} from rfl, ← hr]
    exact Set.infinite_range_of_injective hf.injective
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply (Nat.isLeast_nth_of_infinite hI n).unique
    refine ⟨⟨?_,fun j hj => ?_⟩,?_⟩
    · have hn : f n ∈ Set.range f := ⟨n,rfl⟩
      rwa [hr] at hn
    · rw [ih j hj]
      exact hf hj
    · intro x hx
      obtain ⟨j,hj⟩ := (show x ∈ Set.range f by rw [hr]; exact hx.1)
      have hnj : n ≤ j := by
        by_contra! hbad
        have hb := hx.2 j hbad
        rw [ih j hbad,hj] at hb
        exact (lt_irrefl _ hb)
      exact hj ▸ hf.monotone hnj

theorem a_shift (n : ℕ) :
    a (n+2) = Nat.nth transition n + (3*n)/2 +
        (if tm (Nat.nth transition n)=0 then 3 else 5) := by
  unfold a
  rw [show n+2-1=n+1 by omega,enum_nth compact compact_strict compact_range]
  change Nat.count keep (q (Nat.nth transition n))+1 = _
  have hh := count_q (Nat.nth transition n) (Nat.nth_mem_of_infinite transition_inf n)
  rwa [show d (Nat.nth transition n)=n from Nat.count_nth_of_infinite transition_inf n] at hh

theorem a_one : a 1 = 2 := by
  unfold a
  rw [show 1-1=0 by decide, enum_nth compact compact_strict compact_range]
  change Nat.count keep 1 + 1 = 2
  have h : keep 0 := by change ¬ tail (2*0); rw [tail_even]; exact prev_zero
  rw [Nat.count_one,if_pos h]

end


theorem nth_transition_gap (n : ℕ) :
    Nat.nth transition (n+1) - Nat.nth transition n = 1 ∨
    Nat.nth transition (n+1) - Nat.nth transition n = 2 := by
  let i := Nat.nth transition n
  let j := Nat.nth transition (n+1)
  have hlt : i < j := Nat.nth_strictMono transition_inf (Nat.lt_succ_self n)
  have hle : j ≤ i+2 := by
    by_contra! hbad
    have hp (x : ℕ) (hx : transition x) (hix : i<x) (hxj : x<j) : False := by
      have hh := Nat.le_nth_of_lt_nth_succ (p:=transition) (k:=n) hxj hx
      exact (not_lt_of_ge hh) hix
    rcases not_run3 (i+1) with h1 | h2
    · exact hp _ h1 (by omega) (by omega)
    · exact hp _ h2 (by omega) (by omega)
  change j-i=1 ∨ j-i=2
  omega

theorem diff_main (n : ℕ) (hn : 2 ≤ n) :
    ((a n : ℤ) - (a (n-1) : ℤ)) ∈ ({1,2,4,5} : Set ℤ) := by
  by_cases h : n=2
  · subst n
    rw [show 2=0+2 by decide, a_shift, show 0+2-1=1 by decide,a_one]
    have h0 : Nat.nth transition 0=0 := Nat.nth_zero_of_zero (by
      unfold transition
      rw [show 0+1=2*0+1 by decide,tm_odd,tm_zero]
      decide)
    simp [h0,tm_zero]
  · let k := n-3
    have h0 : n=k+1+2 := by omega
    have h1 : n-1=k+2 := by omega
    have hti : tm (Nat.nth transition k)=k%2 :=
      (d_parity _).symm.trans (congrArg (fun x => x%2) (Nat.count_nth_of_infinite transition_inf k))
    have htj : tm (Nat.nth transition (k+1))=(k+1)%2 :=
      (d_parity _).symm.trans (congrArg (fun x => x%2) (Nat.count_nth_of_infinite transition_inf (k+1)))
    rw [h1,h0,a_shift,a_shift,hti,htj]
    have hh := nth_transition_gap k
    have hlt := Nat.nth_strictMono transition_inf (Nat.lt_succ_self k)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hpar : k%2=0
    · have hpar' : (k+1)%2≠0 := by omega
      rw [if_pos hpar,if_neg hpar']
      push_cast
      omega
    · have hpar' : (k+1)%2=0 := by omega
      rw [if_neg hpar,if_pos hpar']
      push_cast
      omega


end A284791Transfer



open OMA.S_oeis_a284791 A284791Bits A284791Transfer
open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_oeis_a284791.main := by
  refine ⟨diff_main, ?_⟩
  let sel := Nat.nth transition
  let off := fun n => if tm (sel n)=0 then 3 else 5
  have hc (n : ℕ) : Nat.count transition (sel n) = n :=
    Nat.count_nth_of_infinite transition_inf n
  have hs := A284791Limit.selector_ratio sel hc d_even d_odd
  exact A284791Limit.shifted_ratio a sel off a_shift
    (fun n => by dsimp [off]; split <;> decide) hs



