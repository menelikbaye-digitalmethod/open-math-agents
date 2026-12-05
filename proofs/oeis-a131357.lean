import OMAStatements.S_oeis_a131357
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-! # An elementary uniform bound for gaps between residues coprime to a modulus -/
namespace Conjectures.CoprimeGaps
open Finset
noncomputable section

def mark (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

def block (s t l : ℕ) : ℝ := ∑ i∈range l,mark ((t+i+1).Coprime s)

def rad (T : Finset ℕ) : ℕ := ∏ p∈T,p

private theorem prime_prod_test {S T : Finset ℕ} (hs : ∀ p∈S,Nat.Prime p) (ht : T ⊆ S)
    (n : ℕ) (hn : n≠0) : rad T ∣ n ↔ ∀ p∈T,p ∣ n := by
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem id hp).trans h
  · intro h
    have inc : T⊆n.primeFactors := fun p hp => Nat.mem_primeFactors.mpr ⟨hs p (ht hp),h p hp,hn⟩
    exact (prod_dvd_prod_of_subset _ _ _ inc).trans n.prod_primeFactors_dvd

theorem indicator (s n : ℕ) (hs : s≠0) (hn : n≠0) :
    mark (n.Coprime s)=∑ T∈s.primeFactors.powerset,(-1:ℝ)^T.card * mark (rad T ∣ n) := by
  classical
  have e : mark (n.Coprime s)=∏ p∈s.primeFactors,(1 + - mark (p∣n)) := by
    by_cases h : n.Coprime s
    · have each (p : ℕ) (hp : p∈s.primeFactors) : ¬p∣n := fun hd =>
        Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,Nat.prime_of_mem_primeFactors hp,hd,Nat.dvd_of_mem_primeFactors hp⟩ h
      simp [mark,h,prod_congr rfl (fun p hp => by rw [if_neg (each p hp)];ring : ∀ p∈s.primeFactors,(1+ -(if p∣n then (1:ℝ) else 0))=1)]
    · obtain ⟨p,hp,hd,hsd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      rw [mark,if_neg h,eq_comm]
      apply prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp,hsd,hs⟩)
      simp [mark,hd]
  rw [e,prod_one_add]
  apply sum_congr rfl
  intro T hT
  have test := prime_prod_test (S:=s.primeFactors) (fun _ => Nat.prime_of_mem_primeFactors)
    (mem_powerset.mp hT) n hn
  rw [prod_neg]
  by_cases d : rad T ∣ n
  · rw [show (∏ p∈T,mark (p∣n))=1 from prod_eq_one (fun p hp => by simp [mark,(test.mp d) p hp])]
    simp [mark,d]
  · obtain ⟨p,hp,nd⟩ : ∃ p∈T,¬p∣n := by simpa using not_forall.mp (fun h => d (test.mpr h))
    rw [prod_eq_zero hp (by simp [mark,nd])]
    simp [mark,d]

theorem multiples_prefix (d n : ℕ) : (∑ i∈range n,mark (d∣i+1))=(n/d:ℕ) := by
  rw [← Nat.card_multiples n d]
  simp [mark,Finset.sum_boole]

theorem multiples_block (d t l : ℕ) :
    (∑ i∈range l,mark (d∣t+i+1))=((t+l)/d:ℕ)-((t/d:ℕ):ℝ) := by
  have e := multiples_prefix d (t+l)
  rw [sum_range_add,multiples_prefix] at e
  linarith

theorem floor_error (d n : ℕ) (hd : 0<d) :
    0≤(n:ℝ)/d-(n/d:ℕ) ∧ (n:ℝ)/d-(n/d:ℕ)<1 := by
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  constructor
  · apply sub_nonneg.mpr
    rw [le_div_iff₀ dp]
    exact_mod_cast Nat.div_mul_le_self n d
  · apply sub_lt_iff_lt_add.mpr
    rw [div_lt_iff₀ dp]
    rw [mul_comm,add_comm (1:ℝ)];exact_mod_cast (Nat.lt_mul_div_succ n hd)

def density (s : ℕ) : ℝ := ∏ p∈s.primeFactors,(1+ -(1/(p:ℝ)))

theorem density_expand (s : ℕ) :
    density s=∑ T∈s.primeFactors.powerset,(-1:ℝ)^T.card/(rad T:ℝ) := by
  rw [density,prod_one_add]
  apply sum_congr rfl
  intro T _
  simp [prod_neg,rad,prod_div_distrib,div_eq_mul_inv]

theorem block_error (s t l : ℕ) (hs : 0<s) :
    |block s t l-(l:ℝ)*density s| ≤ (2:ℝ)^s.primeFactors.card := by
  unfold block
  simp_rw [indicator s _ hs.ne' (Nat.succ_ne_zero _)]
  rw [sum_comm,density_expand,mul_sum,←sum_sub_distrib]
  calc
    _ ≤ ∑ T∈s.primeFactors.powerset, |(∑ i∈range l,(-1:ℝ)^T.card*mark (rad T ∣ t+i+1))-
          l*((-1:ℝ)^T.card/(rad T:ℝ))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _T∈s.primeFactors.powerset,(1:ℝ) := by
      apply sum_le_sum
      intro T hT
      have hd : 0<rad T := prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (mem_powerset.mp hT hp)).pos
      have h₁ := floor_error (rad T) (t+l) hd
      have h₂ := floor_error (rad T) t hd
      rw [←mul_sum,multiples_block,show (l:ℝ)*((-1:ℝ)^T.card/(rad T:ℝ))=(-1:ℝ)^T.card*(l/(rad T:ℝ)) by ring,
        ←mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      push_cast at h₁
      rw [add_div] at h₁
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    _ = _ := by simp

end
end Conjectures.CoprimeGaps

/-! # Consecutive reduced residues and the number of prime factors -/
namespace Conjectures.CoprimeGaps
open Finset
noncomputable section

def window (s : ℕ) := 2*4^s.primeFactors.card

theorem density_lower (s : ℕ) : 1 ≤ (2:ℝ)^s.primeFactors.card*density s := by
  rw [density,←prod_const (s:=s.primeFactors),←prod_mul_distrib]
  apply Finset.one_le_prod
  intro p hp
  have he : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have e : 1/(p:ℝ)≤1/2 := by gcongr <;> norm_num
  linarith

theorem window_hit (s t : ℕ) (hs : 0<s) :
    ∃ x, t<x ∧ x≤t+window s ∧ x.Coprime s := by
  have h := (abs_le.mp (block_error s t (window s) hs)).1
  have d := density_lower s
  have p : (1:ℝ)≤2^s.primeFactors.card := one_le_pow₀ (by norm_num)
  have w : (window s:ℝ)=2*(2:ℝ)^s.primeFactors.card*2^s.primeFactors.card := by
    unfold window;push_cast;rw [show (4:ℝ)=2*2 by norm_num,mul_pow];ring
  rw [w] at h
  have positive : 0<block s t (window s) := by
    nlinarith [mul_le_mul_of_nonneg_left d (by positivity : (0:ℝ)≤2^s.primeFactors.card)]
  by_contra! bad
  have z : block s t (window s)=0 := by
    apply sum_eq_zero
    intro i hi
    have hi' := mem_range.mp hi
    have e := bad (t+i+1) (by omega) (by omega)
    simp [mark,e]
  linarith

theorem omega_bound (s : ℕ) (hs : 0<s) : 16^s.primeFactors.card ≤ 16^16*s := by
  let P := s.primeFactors
  have hsmall : (P.filter (·<16)).card≤16 := by
    refine (card_le_card (show P.filter (·<16) ⊆ range 16 from fun p hp => mem_range.mpr (mem_filter.mp hp).2)).trans ?_
    simp
  have hf (p : ℕ) (hp : p∈P) : 16≤(if p<16 then 16 else 1)*p := by
    have h := (Nat.prime_of_mem_primeFactors hp).two_le
    split <;> omega
  calc
    _ = ∏ _p∈P,16 := by simp [P]
    _ ≤ ∏ p∈P,(if p<16 then 16 else 1)*p := prod_le_prod' hf
    _ = 16^(P.filter (·<16)).card * ∏ p∈P,p := by
      rw [prod_mul_distrib,prod_ite];simp
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hsmall)
      (Nat.le_of_dvd hs s.prod_primeFactors_dvd)

theorem window_sq (s : ℕ) (hs : 0<s) : (3*window s)^2≤(36*16^16)*s := by
  have e : (3*window s)^2=36*16^s.primeFactors.card := by
    unfold window;rw [mul_pow,mul_pow,←pow_mul,Nat.mul_comm _ 2,pow_mul];ring
  rw [e,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (omega_bound s hs)

end
end Conjectures.CoprimeGaps

/-! # Adding the first two reduced residues after the last term -/
namespace Conjectures.CoprimeGaps
noncomputable section

def next (p s : ℕ) := sInf {x : ℕ | p<x ∧ x.Coprime s}

def step (st : ℕ×ℕ) : ℕ×ℕ :=
  let x := next st.1 st.2
  let y := next x st.2
  (x+y,st.2+(x+y))

def state (seed : ℕ) : ℕ → ℕ×ℕ
  | 0 => (seed,1+seed)
  | i+1 => step (state seed i)

def term (seed n : ℕ) := if n=1 then 1 else if n=2 then seed else (state seed (n-2)).1

theorem next_spec (p s : ℕ) (hs : 0<s) :
    p<next p s ∧ (next p s).Coprime s ∧ next p s≤p+window s := by
  obtain ⟨x,hx,hb,hd⟩ := window_hit s p hs
  have h := Nat.sInf_mem (s:={x : ℕ | p<x ∧ x.Coprime s}) ⟨x,hx,hd⟩
  exact ⟨h.1,h.2,(Nat.sInf_le (s:={x : ℕ | p<x ∧ x.Coprime s}) ⟨hx,hd⟩).trans hb⟩

theorem next_eq {p s x : ℕ} (hs : 0<s) (hp : p<x) (hx : x.Coprime s)
    (hb : ∀ i, p < i → i < x → ¬i.Coprime s) : next p s=x := by
  apply le_antisymm (Nat.sInf_le (s:={x : ℕ | p<x ∧ x.Coprime s}) ⟨hp,hx⟩)
  by_contra! bad
  have h := next_spec p s hs
  exact hb _ h.1 bad h.2.1

theorem step_bounds (p s : ℕ) (hs : 0<s) :
    2*p≤(step (p,s)).1 ∧ (step (p,s)).1≤2*p+3*window s := by
  have h := next_spec p s hs
  have h' := next_spec (next p s) s hs
  change _≤next p s+next (next p s) s ∧ next p s+next (next p s) s≤_
  omega

theorem state_bounds (seed : ℕ) (hseed : 1 ≤ seed) (i : ℕ) :
    0<(state seed i).2 ∧ (state seed i).2 ≤ 2*(state seed i).1 := by
  induction i with
  | zero => simp [state];omega
  | succ i ih =>
    rcases h : state seed i with ⟨p,s⟩
    rw [h] at ih
    have b := (step_bounds p s ih.1).1
    rw [state,h]
    change 0<s+(step (p,s)).1 ∧ s+(step (p,s)).1≤2*(step (p,s)).1
    dsimp only at ih;omega

theorem increment (seed i : ℕ) (hseed : 1 ≤ seed) :
    let a := (state seed i).1
    let b := (state seed (i+1)).1
    2*a≤b ∧ (b-2*a)^2 ≤ (72*16^16)*a := by
  obtain ⟨ps,sp⟩ := state_bounds seed hseed i
  obtain ⟨lo,hi⟩ := step_bounds (state seed i).1 (state seed i).2 ps
  have w := window_sq (state seed i).2 ps
  rw [state]
  dsimp only
  rw [Prod.mk.eta] at lo hi
  refine ⟨lo,?_⟩
  calc
    _ ≤ (3*window (state seed i).2)^2 := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by nlinarith

end
end Conjectures.CoprimeGaps

/-! # A certified finite evaluator for the two greedy sequences -/
namespace Conjectures.CoprimeGaps

def seek (s p : ℕ) : ℕ → Option ℕ
  | 0 => none
  | k+1 => if (p+1).Coprime s then some (p+1) else seek s (p+1) k

theorem seek_spec {s p k x : ℕ} (e : seek s p k=some x) :
    p<x ∧ x.Coprime s ∧ ∀ i, p < i → i < x → ¬i.Coprime s := by
  induction k generalizing p with
  | zero => simp [seek] at e
  | succ k ih =>
    rw [seek] at e
    split at e
    · obtain rfl := Option.some.inj e
      exact ⟨by omega,by assumption,by intros;omega⟩
    · obtain ⟨hp,hc,hs⟩ := ih e
      refine ⟨by omega,hc,?_⟩
      intro i hi hi'
      by_cases h : i=p+1
      · subst i;assumption
      · exact hs i (by omega) hi'

def runStep (v : ℕ×ℕ) : Option (ℕ×ℕ) := do
  let x ← seek v.2 v.1 16
  let y ← seek v.2 x 16
  return (x+y,v.2+(x+y))

def run (seed : ℕ) : ℕ → Option (ℕ×ℕ)
  | 0 => some (seed,1+seed)
  | i+1 => (run seed i).bind runStep

theorem runStep_sound {p s : ℕ} (hs : 0<s) {v : ℕ×ℕ}
    (e : runStep (p,s)=some v) : step (p,s)=v := by
  unfold runStep at e
  cases hx : seek s p 16 with
  | none => simp [hx] at e
  | some x =>
    cases hy : seek s x 16 with
    | none => simp [hx,hy] at e
    | some y =>
      obtain ⟨lx,cx,bx⟩ := seek_spec hx
      obtain ⟨ly,cy,by'⟩ := seek_spec hy
      simpa [step,next_eq hs lx cx bx,next_eq hs ly cy by'] using
        (show (x+y,s+(x+y))=v by simpa [hx,hy] using e)

theorem run_sound {seed : ℕ} (hs : 1 ≤ seed) (i : ℕ) {v : ℕ×ℕ}
    (e : run seed i=some v) : state seed i=v := by
  induction i generalizing v with
  | zero => simpa [run,state] using e
  | succ i ih =>
    rw [run] at e
    cases h : run seed i with
    | none => simp [h] at e
    | some u =>
      have hu := ih h
      have pos := (state_bounds seed hs i).1
      rw [hu] at pos
      rcases u with ⟨p,s⟩
      rw [state,hu]
      exact runStep_sound pos (by simpa [h] using e)

end Conjectures.CoprimeGaps

/-! # A quantitative enclosure of the limiting coefficient -/
namespace Conjectures.CoprimeGaps
open Filter
open scoped Topology
noncomputable section

def value (seed i : ℕ) : ℝ := (state seed i).1

theorem value_step (seed i : ℕ) (hs : 1 ≤ seed) :
    2*value seed i≤value seed (i+1) ∧
    (value seed (i+1)-2*value seed i)^2 ≤ (72*16^16)*value seed i := by
  obtain ⟨lo,hi⟩ := increment seed i hs
  constructor
  · unfold value;exact_mod_cast lo
  · unfold value
    norm_cast

theorem tail_envelope (seed N : ℕ) (hs : 1 ≤ seed) (B : ℝ) (hB : 0≤B)
    (hroom : 4*(72*16^16)*(value seed N+B)≤B^2) (t : ℕ) :
    value seed (N+t)+B*(3/2:ℝ)^t ≤ (value seed N+B)*2^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    let A := value seed N
    let a := value seed (N+t)
    let b := value seed (N+t+1)
    have hi : (b-2*a)^2 ≤ (72*16^16)*a := (value_step seed (N+t) hs).2
    have w : (2:ℝ)^t≤((3/2:ℝ)^t)^2 := by
      rw [←pow_mul,Nat.mul_comm t 2,pow_mul];gcongr <;> norm_num
    have K : (0:ℝ)≤72*16^16 := by positivity
    have al : a≤(A+B)*2^t := (le_add_of_nonneg_right (mul_nonneg hB (by positivity))).trans ih
    have u : (b-2*a)^2≤((B/2)*(3/2:ℝ)^t)^2 := by
      calc
        _ ≤ (72*16^16)*((A+B)*2^t) := hi.trans (mul_le_mul_of_nonneg_left al K)
        _ ≤ B^2/4*(2:ℝ)^t := by
          rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (by dsimp [A];linarith) (by positivity)
        _ ≤ B^2/4*((3/2:ℝ)^t)^2 := mul_le_mul_of_nonneg_left w (by positivity)
        _ = _ := by ring
    have h := le_of_sq_le_sq u (mul_nonneg (by linarith) (by positivity))
    change b+B*(3/2:ℝ)^(t+1)≤(A+B)*2^(t+1)
    change a+B*(3/2:ℝ)^t≤(A+B)*2^t at ih
    rw [pow_succ,pow_succ]
    linarith

theorem enclosed_limit (seed N : ℕ) (hs : 1 ≤ seed) (B : ℝ) (hB : 0≤B)
    (hroom : 4*(72*16^16)*(value seed N+B)≤B^2) :
    ∃ c : ℝ, value seed N/2^(N+3)≤c ∧ c≤(value seed N+B)/2^(N+3) ∧
      Tendsto (fun n : ℕ => (term seed n:ℝ)/2^(n+1)) atTop (𝓝 c) := by
  let f (t : ℕ) := value seed (N+t)/2^(N+t+3)
  have mono : Monotone f := monotone_nat_of_le_succ (fun t => by
    have e := (value_step seed (N+t) hs).1
    dsimp [f]
    have d : (2:ℝ)^(N+(t+1)+3)=2^(N+t+3)*2 := by rw [show N+(t+1)+3=(N+t+3)+1 by omega,pow_succ _ (N+t+3)]
    rw [d,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = (2*value seed (N+t))*2^(N+t+3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e (by positivity))
  have upper (t : ℕ) : f t≤(value seed N+B)/2^(N+3) := by
    have e := tail_envelope seed N hs B hB hroom t
    have q : value seed (N+t)≤(value seed N+B)*2^t :=
      (le_add_of_nonneg_right (mul_nonneg hB (by positivity))).trans e
    dsimp [f]
    rw [show N+t+3=t+(N+3) by omega,pow_add,←div_div,div_le_div_iff_of_pos_right (by positivity)]
    exact (div_le_iff₀ (by positivity)).mpr q
  have bdd : BddAbove (Set.range f) := ⟨_,fun _ ⟨t,ht⟩ => ht ▸ upper t⟩
  let c := ⨆ t,f t
  refine ⟨c,?_,ciSup_le upper,?_⟩
  · simpa [f] using (le_ciSup bdd 0)
  · apply (tendsto_add_atTop_iff_nat (N+2)).mp
    apply (tendsto_atTop_ciSup mono bdd).congr'
    filter_upwards [eventually_ge_atTop 1] with t ht
    dsimp [f,value,term]
    simp [show t+(N+2)≠1 by omega,show t+(N+2)≠2 by omega,
      show t+(N+2)-2=N+t by omega,show t+(N+2)+1=N+t+3 by omega]

end
end Conjectures.CoprimeGaps

/-! # OEIS A131357. The limiting coefficient of the coprime-sum recurrence -/
namespace Conjectures.CoprimeGaps
open Filter
open scoped Topology
noncomputable section

set_option maxRecDepth 10000 in
private theorem a131357_prefix : value 2 300=16089967025238675989618474835917803663091400705924391749503191120443323751411570097652785148 := by
  have h : run 2 300=some (16089967025238675989618474835917803663091400705924391749503191120443323751411570097652785148,32179934050477351979236949671835607326182801411848783499006382240886647502823140195305568398) := by decide +kernel
  unfold value
  exact_mod_cast congrArg Prod.fst (run_sound (by decide) 300 h)

theorem a131357_asymptotic :
    ∃ c : ℝ, 0.9873393997556885598467 ≤ c ∧ c < 0.9873393997556885598467+1/10^22 ∧
      Tendsto (fun n : ℕ => (term 2 n:ℝ)/2^(n+1)) atTop (𝓝 c) := by
  obtain ⟨c,hlo,hhi,hc⟩ := enclosed_limit 2 300 (by decide) (2^195) (by positivity)
    (by rw [a131357_prefix];norm_num)
  rw [a131357_prefix] at hlo hhi
  refine ⟨c,le_trans (by rw [show 300+3=150+153 by decide,pow_add _ 150 153];norm_num) hlo,lt_of_le_of_lt hhi (by rw [show 300+3=150+153 by decide,pow_add _ 150 153];norm_num),hc⟩

end
end Conjectures.CoprimeGaps

open Conjectures.CoprimeGaps in
theorem OMA.solution : type_of% @OMA.S_oeis_a131357.main := by
  have states (k : ℕ) : OMA.S_oeis_a131357.state k=state 2 k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [OMA.S_oeis_a131357.state,state,ih];rfl
  have terms (n : ℕ) : OMA.S_oeis_a131357.a n=term 2 n := by simp only [OMA.S_oeis_a131357.a,term,states]
  obtain ⟨c,lo,hi,lim⟩ := a131357_asymptotic
  refine ⟨c,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  simpa only [terms] using lim
