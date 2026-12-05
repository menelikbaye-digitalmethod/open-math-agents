import OMAReductions.R_OeisA153330_conjecture2_R1

/-! A dyadic descent for adjacent Collatz first-hit times. -/
namespace OMA.CollatzPrefix
open OeisA153330
-- First-hit shift lemmas from @mbilenko03, conjecture2.R2.
lemma steps_spec {x k : ℕ} (h : collatzSteps x = some k) :
    x ≠ 0 ∧ collatzStep^[k] x = 1 ∧ ∀ j < k, collatzStep^[j] x ≠ 1 := by
  unfold collatzSteps at h
  split_ifs at h with h0 hex
  obtain rfl := Option.some.inj h
  exact ⟨h0, Nat.sInf_mem hex, fun j hj hj1 => Nat.notMem_of_lt_sInf hj hj1⟩

lemma steps_of {x k : ℕ} (h0 : x ≠ 0) (h1 : collatzStep^[k] x = 1)
    (h2 : ∀ j < k, collatzStep^[j] x ≠ 1) : collatzSteps x = some k := by
  have hex : ∃ j, collatzStep^[j] x = 1 := ⟨k, h1⟩
  rw [collatzSteps, if_neg h0, if_pos hex]
  congr 1
  apply le_antisymm (Nat.sInf_le (show k ∈ {j : ℕ | collatzStep^[j] x = 1} from h1))
  by_contra hlt
  exact h2 _ (not_le.1 hlt) (Nat.sInf_mem hex)

lemma steps_shift {x k : ℕ} (h : collatzSteps x = some k) (hx1 : x ≠ 1) :
    ∃ k', k = k' + 1 ∧ collatzSteps (collatzStep x) = some k' := by
  obtain ⟨h0, h1, h2⟩ := steps_spec h
  cases k with
  | zero => exact absurd h1 hx1
  | succ k' =>
    refine ⟨k', rfl, steps_of ?_ ?_ ?_⟩
    · unfold collatzStep
      split_ifs <;> omega
    · rw [← Function.iterate_succ_apply]; exact h1
    · intro j hj
      rw [← Function.iterate_succ_apply]
      exact h2 (j + 1) (by omega)


section
variable (trace : ℕ → ℕ → ℕ × ℕ)
variable (zero : ∀ r, trace 0 r = (0,r))
variable (succ : ∀ d r, trace (d+1) r =
  if r%2=0 then trace d (r/2) else
    let v := trace d ((3*r+1)/2)
    (v.1+1,v.2))
include zero succ

theorem strip (d k r m : ℕ) (hk : 0 < k)
    (hm : collatzSteps (2^d*k+r) = some m) :
    ∃ t, collatzSteps (3^(trace d r).1*k+(trace d r).2) = some t ∧
      m=t+d+(trace d r).1 := by
  induction d generalizing k r m with
  | zero => exact ⟨m,by simpa [zero] using hm,by simp [zero]⟩
  | succ d ih =>
    have pos : 0 < 2^d*k := Nat.mul_pos (by positivity) hk
    rw [pow_succ, Nat.mul_right_comm (2^d) 2 k] at hm
    obtain ⟨m',len,step⟩ := steps_shift hm (by omega)
    by_cases even : r%2=0
    · have next : collatzStep (2^d*k*2+r)=2^d*k+r/2 := by
        simp only [collatzStep]
        rw [if_pos (by omega)]
        omega
      rw [next] at step
      obtain ⟨t,tail,eq⟩ := ih k (r/2) m' hk step
      simp only [succ,if_pos even]
      exact ⟨t,tail,by omega⟩
    · have next : collatzStep (2^d*k*2+r)=3*(2^d*k*2+r)+1 := by
        simp only [collatzStep,if_neg (by omega : ¬ (2^d*k*2+r)%2=0)]
      rw [next] at step
      obtain ⟨m'',len',step'⟩ := steps_shift step (by omega)
      have even' : collatzStep (3*(2^d*k*2+r)+1)=2^d*(3*k)+(3*r+1)/2 := by
        have eq : 2^d*(3*k)=3*(2^d*k) := by ring
        rw [eq,collatzStep,if_pos (by omega)]
        omega
      rw [even'] at step'
      obtain ⟨t,tail,eq⟩ := ih (3*k) ((3*r+1)/2) m'' (by omega) step'
      simp only [succ,if_neg even,pow_succ]
      refine ⟨t,?_,by omega⟩
      simpa only [Nat.mul_assoc] using tail

theorem adjacent {d k r : ℕ} {v : ℤ} (hk : 0<k)
    (ha : a (2^d*k+r)=some v) :
    ∃ s t, collatzSteps (3^(trace d r).1*k+(trace d r).2)=some s ∧
      collatzSteps (3^(trace d (r+1)).1*k+(trace d (r+1)).2)=some t ∧
      v=((t:ℤ)+(trace d (r+1)).1)-(s+(trace d r).1) := by
  have pos := Nat.mul_pos (show 0<2^d by positivity) hk
  rw [a,if_neg (by omega)] at ha
  cases hm : collatzSteps (2^d*k+r) with
  | none => cases hn : collatzSteps (2^d*k+r+1) <;> simp [hm,hn] at ha
  | some m =>
    cases hn : collatzSteps (2^d*k+r+1) with
    | none => simp [hn] at ha
    | some n =>
      simp [hm,hn] at ha
      obtain ⟨s,hs,es⟩ := strip trace zero succ d k r m hk hm
      have hn2 : collatzSteps (2^d*k+(r+1))=some n := by
        simpa only [Nat.add_assoc] using hn
      obtain ⟨t,ht,et⟩ := strip trace zero succ d k (r+1) n hk hn2
      exact ⟨s,t,hs,ht,by omega⟩

theorem coalesced {d k r : ℕ} {v : ℤ} (hk : 0<k)
    (h : trace d r=trace d (r+1)) (ha : a (2^d*k+r)=some v) : v=0 := by
  obtain ⟨s,t,hs,ht,eq⟩ := adjacent trace zero succ hk ha
  rw [h] at hs eq
  have := hs.symm.trans ht
  simp_all

end
end OMA.CollatzPrefix

namespace OMA.R_OeisA153330_conjecture2_R1_H1_R1
open OeisA153330 OMA.CollatzPrefix


/-- When the two prefixes contain equally many odd steps, exclude a difference
of one only for distinct endpoints that do not descend to a smaller adjacent pair. -/
def H1 : Prop :=
  let trace := fun d : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ × ℕ)
    (fun r => (0,r)) (fun _ prev r => if r%2=0 then prev (r/2) else
      let v := prev ((3*r+1)/2)
      (v.1+1,v.2)) d
  let dest := fun d r => 3^(trace d r).1+(trace d r).2
  ∀ d r : ℕ, 0<d → r<2^d →
    (trace d r).1=(trace d (r+1)).1 → dest d r ≠ dest d (r+1) →
    ¬ (dest d (r+1)=dest d r+1 ∧ 1<dest d r ∧ dest d r<2^d+r) →
    ∀ s : ℕ, collatzSteps (dest d r)=some s →
      collatzSteps (dest d (r+1)) ≠ some (s+1)

/-- When the numbers of odd steps differ, the tail difference has to compensate
for that imbalance exactly. Equal endpoints can matter only if the imbalance is one. -/
def H2 : Prop :=
  let trace := fun d : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ × ℕ)
    (fun r => (0,r)) (fun _ prev r => if r%2=0 then prev (r/2) else
      let v := prev ((3*r+1)/2)
      (v.1+1,v.2)) d
  let dest := fun d r => 3^(trace d r).1+(trace d r).2
  ∀ d r : ℕ, 0<d → r<2^d →
    (trace d r).1≠(trace d (r+1)).1 →
    (dest d r = dest d (r+1) → (trace d (r+1)).1=(trace d r).1+1) →
    ∀ s t : ℕ, collatzSteps (dest d r)=some s → collatzSteps (dest d (r+1))=some t →
      t+(trace d (r+1)).1 ≠ s+(trace d r).1+1

theorem main : H1 → H2 → OMA.R_OeisA153330_conjecture2_R1.H1 := by
  intro equal unequal
  let trace := fun d : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ × ℕ)
    (fun r => (0,r)) (fun _ prev r => if r%2=0 then prev (r/2) else
      let v := prev ((3*r+1)/2)
      (v.1+1,v.2)) d
  let dest := fun d r => 3^(trace d r).1+(trace d r).2
  have zero (r : ℕ) : trace 0 r=(0,r) := rfl
  have succ (d r : ℕ) : trace (d+1) r =
    if r%2=0 then trace d (r/2) else
      let v := trace d ((3*r+1)/2)
      (v.1+1,v.2) := rfl
  have unique (n : ℕ) : 0<n → a n=some 1 → n=1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn ha
      by_contra bad
      let d := Nat.log 2 n
      let r := n - 2^d
      have limit : 2^d ≤ n := Nat.pow_log_le_self 2 (by omega)
      have high : n < 2^d*2 := by
        simpa only [d,pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1<2) n
      have dr : n=2^d+r := by dsimp [r]; omega
      have bound : r < 2^d := by omega
      have positive : 0<d := (Nat.le_log_iff_pow_le (by decide : 1<2) (by omega : n≠0)).mpr
        (by simp only [pow_one]; omega)
      have lift : a (2^d*1+r)=some 1 := by simpa only [Nat.mul_one,←dr] using ha
      obtain ⟨s,t,hs,ht,delta⟩ := adjacent trace zero succ (by decide : 0<1) lift
      simp only [Nat.mul_one] at hs ht
      change collatzSteps (dest d r)=some s at hs
      change collatzSteps (dest d (r+1))=some t at ht
      by_cases counts : (trace d r).1=(trace d (r+1)).1
      · have et : t=s+1 := by omega
        subst t
        have diff : dest d r≠dest d (r+1) := by
          intro h
          rw [h,ht] at hs
          simp at hs
        by_cases descend : dest d (r+1)=dest d r+1 ∧ 1<dest d r ∧ dest d r<2^d+r
        · have right : collatzSteps (dest d r+1)=some (s+1) := descend.1 ▸ ht
          have tail : a (dest d r)=some 1 := by
            rw [a,if_neg (by have := descend.2.1; omega),right,hs]
            simp
          have one := ih (dest d r) (lt_of_lt_of_eq descend.2.2 dr.symm) (by have := descend.2.1; omega) tail
          omega
        · exact equal d r positive bound counts diff descend s hs ht
      · have necessary : dest d r=dest d (r+1) → (trace d (r+1)).1=(trace d r).1+1 := by
          intro h
          rw [h,ht] at hs
          have := Option.some.inj hs
          omega
        have forced : t+(trace d (r+1)).1 = s+(trace d r).1+1 := by omega
        exact unequal d r positive bound counts necessary s t hs ht forced
  change indices 1 = {1}
  ext n
  constructor
  · rintro ⟨hn,ha⟩
    exact unique n hn ha
  · rintro (rfl : n=1)
    exact ⟨by decide,a_1⟩
end OMA.R_OeisA153330_conjecture2_R1_H1_R1
