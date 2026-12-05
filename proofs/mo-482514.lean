import OMAStatements.S_mo_482514

/-!
# Rare-event concentration for adaptive Bernoulli sums

Source: Fellow4, https://mathoverflow.net/questions/482514 (CC BY-SA 4.0).
Formalization: @thomasharvey94. The source compares with the martingale bound
in Beygelzimer et al., https://arxiv.org/abs/1002.4058.

A finite binary probability tree records the conditional Bernoulli law after
each history. Each node labels its modal bit and its probability q of a
deviation from that bit. fromProbability constructs precisely the usual node
with probability p of a one, including ties and deterministic branches.
prob is the event probability obtained by the law of total probability.
rareMass is the sum of the conditional smaller probabilities. variance is the
usual sum of conditional Bernoulli variances. The threshold index k below
corresponds to k+1 deviations from conditional modal predictions.
-/

section
namespace RareBernoulli
open Set OMA.S_mo_482514

theorem prob_nonneg (T : Tree) (A : Path T → Prop) : 0≤prob T A := by
  induction T with
  | stop => classical simp [prob]; split <;> norm_num
  | trial m q l r hl hr =>
    have hq := q.2.1
    have hc : 0≤1-q.1 := by linarith [q.2.2]
    exact add_nonneg (mul_nonneg hc (hl _)) (mul_nonneg hq (hr _))

theorem prob_mono (T : Tree) (A B : Path T → Prop) (h : ∀ w, A w → B w) : prob T A≤prob T B := by
  induction T with
  | stop =>
    classical
    by_cases hA : A ()
    · simp [prob,hA,h () hA]
    · simp [prob,hA]; split <;> norm_num
  | trial m q l r hl hr =>
    have hc : 0≤1-q.1 := by linarith [q.2.2]
    exact add_le_add (mul_le_mul_of_nonneg_left (hl _ _ (fun w => h (.inl w))) hc)
      (mul_le_mul_of_nonneg_left (hr _ _ (fun w => h (.inr w))) q.2.1)

theorem prob_true (T : Tree) : prob T (fun _ => True)=1 := by
  induction T with
  | stop => simp [prob]
  | trial m q l r hl hr => simp [prob,hl,hr]

theorem prob_false (T : Tree) : prob T (fun _ => False)=0 := by
  induction T with
  | stop => simp [prob]
  | trial m q l r hl hr => simp [prob,hl,hr]

theorem prob_le_one (T : Tree) (A : Path T → Prop) : prob T A ≤ 1 :=
  (prob_mono T A _ (fun _ _ => trivial)).trans_eq (prob_true T)

theorem path_bounds (T : Tree) (w : Path T) :
    0≤rareMass T w ∧ rareMass T w≤2*variance T w ∧
    |centered T w|≤rareMass T w+(surprises T w:ℝ) := by
  induction T with
  | stop => simp [rareMass,variance,centered,surprises]
  | trial m q l r hl hr =>
    have hq := q.2.1
    have hc := q.2.2
    have h1 : q.1≤2*(mean m q*(1-mean m q)) := by
      cases m <;> simp [mean] <;> nlinarith [mul_nonneg hq (sub_nonneg.mpr hc)]
    cases w with
    | inl w =>
      obtain ⟨ha,hv,hs⟩ := hl w
      have hinc : |bit m-mean m q|=q.1 := by cases m <;> simp [bit,mean,abs_of_nonneg hq]
      refine ⟨add_nonneg hq ha,by dsimp [rareMass,variance];linarith,?_⟩
      dsimp [centered,rareMass,surprises]
      calc
        _ ≤ |bit m-mean m q|+|centered l w| := abs_add_le _ _
        _ ≤ _ := by rw [hinc];linarith
    | inr w =>
      obtain ⟨ha,hv,hs⟩ := hr w
      have hinc : |bit (!m)-mean m q|≤q.1+1 := by
        cases m <;> simp [bit,mean] <;> apply abs_le.mpr <;> constructor <;> linarith
      refine ⟨add_nonneg hq ha,by dsimp [rareMass,variance];linarith,?_⟩
      dsimp [centered,rareMass,surprises]
      calc
        _ ≤ |bit (!m)-mean m q|+|centered r w| := abs_add_le _ _
        _ ≤ _ := by push_cast;linarith

end RareBernoulli
end

section
namespace RareBernoulli
open Set OMA.S_mo_482514

theorem pow_tangent (x q : ℝ) (hx : 0≤x) (hq : 0≤q) (n : ℕ) :
    x^(n+1) + (n+1:ℕ)*q*x^n ≤ (x+q)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have H := mul_le_mul_of_nonneg_right ih (add_nonneg hx hq)
    rw [pow_succ (x+q) (n+1)]
    apply le_trans _ H
    push_cast
    rw [pow_succ x (n+1),pow_succ x n]
    nlinarith [mul_nonneg (mul_nonneg (show (0:ℝ)≤(n:ℝ)+1 by positivity) (pow_nonneg hx n)) (sq_nonneg q)]

theorem bound_step (x q : ℝ) (hx : 0≤x) (hq : 0≤q) (n : ℕ) :
    (1-q)*bound x (n+1) + q*bound x n ≤ bound (x+q) (n+1) := by
  have hpos : 0≤bound x (n+1) := by dsimp [bound]; positivity
  calc
    _ ≤ bound x (n+1) + q*bound x n := by linarith [mul_nonneg hq hpos]
    _ = (x^(n+1) + (n+1:ℕ)*q*x^n)/(Nat.factorial (n+1):ℝ) := by
      simp only [bound,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (pow_tangent _ _ hx hq n) (by positivity)

theorem count_bound (T : Tree) (r : ℝ) (k : ℕ) (hr : 0≤r) :
    prob T (fun w => rareMass T w≤r ∧ k≤ surprises T w) ≤ bound r k := by
  induction T generalizing r k with
  | stop =>
    cases k with
    | zero => simp [prob,rareMass,surprises,hr,bound]
    | succ k => simp [prob,rareMass,surprises,hr,bound]; positivity
  | trial m q l u hl hu =>
    cases k with
    | zero => simpa [bound] using prob_le_one (.trial m q l u) _
    | succ k =>
      by_cases small : q.1≤r
      · have h₀ := hl (r-q.1) (k+1) (sub_nonneg.mpr small)
        have h₁ := hu (r-q.1) k (sub_nonneg.mpr small)
        have aux : (prob (.trial m q l u) (fun w => rareMass (.trial m q l u) w≤r ∧
            k+1≤ surprises (.trial m q l u) w)) =
            (1-q.1)*prob l (fun w => rareMass l w≤r-q.1 ∧ k+1≤ surprises l w) +
            q.1*prob u (fun w => rareMass u w≤r-q.1 ∧ k≤ surprises u w) := by
          simp [prob,rareMass,surprises,le_sub_iff_add_le,add_comm (a:=q.1)]
        rw [aux]
        calc
          _ ≤ (1-q.1)*bound (r-q.1) (k+1) + q.1*bound (r-q.1) k :=
            add_le_add (mul_le_mul_of_nonneg_left h₀ (by linarith [q.2.2]))
              (mul_le_mul_of_nonneg_left h₁ q.2.1)
          _ ≤ _ := by simpa using bound_step (r-q.1) q.1 (sub_nonneg.mpr small) q.2.1 k
      · have hbad (w : Path (.trial m q l u)) : ¬rareMass (.trial m q l u) w≤r := by
          cases w with
          | inl w => dsimp [rareMass];linarith [(path_bounds l w).1]
          | inr w => dsimp [rareMass];linarith [(path_bounds u w).1]
        simp_rw [show ∀ w : Path (.trial m q l u), (rareMass (.trial m q l u) w≤r ∧
          k+1≤ surprises (.trial m q l u) w) ↔ False from fun w => by simp [hbad w]]
        rw [prob_false]
        dsimp [bound];positivity

theorem source_bound (T : Tree) (r : ℝ) (k : ℕ) (hr : 0≤r) :
    prob T (fun w => rareMass T w≤r ∧ r+k< |centered T w|) ≤ min 1 (bound r (k+1)) := by
  apply le_min (prob_le_one _ _)
  apply le_trans (prob_mono T _ _ (fun w h => (?_ : rareMass T w≤r ∧ k+1≤ surprises T w)))
    (count_bound T r (k+1) hr)
  refine ⟨h.1,?_⟩
  have hlt : (k:ℝ)<(surprises T w:ℝ) := by linarith [(path_bounds T w).2.2,h.1,h.2]
  exact_mod_cast hlt

theorem variance_bound (T : Tree) (v : ℝ) (k : ℕ) (hv : 0≤v) :
    prob T (fun w => variance T w≤v ∧ 2*v+k< |centered T w|) ≤ min 1 (bound (2*v) (k+1)) := by
  apply le_trans (prob_mono T _ _ (fun w h => (?_ : rareMass T w≤2*v ∧ 2*v+k< |centered T w|)))
    (source_bound T (2*v) k (by positivity))
  exact ⟨by linarith [(path_bounds T w).2.1,h.1],h.2⟩

end RareBernoulli
end

section
namespace RareBernoulli
open Set OMA.S_mo_482514

theorem single_trial_exact (q : Icc (0:ℝ) (1/2)) (hq : q.1<1/2) :
    prob (singleTrial q) (fun w => |centered (singleTrial q) w|≤q.1) = 1-q.1 ∧
    prob (singleTrial q) (fun w => q.1< |centered (singleTrial q) w|) = q.1 := by
  have hp : 0≤1-q.1 := by linarith
  have hh : q.1<1-q.1 := by linarith
  simp [singleTrial,prob,centered,bit,mean,abs_of_nonneg q.2.1,abs_of_nonneg hp,
    hh,not_le.mpr hh]

theorem question_example (N : ℕ) (hN : 3≤N) :
    ∃ q : Icc (0:ℝ) (1/2), q.1=1/(N:ℝ) ∧
      prob (singleTrial q) (fun w => |centered (singleTrial q) w|≤1/(N:ℝ))=1-1/(N:ℝ) ∧
      prob (singleTrial q) (fun w => 1/(N:ℝ)< |centered (singleTrial q) w|)=1/(N:ℝ) := by
  have hn : (2:ℝ)<N := by exact_mod_cast (show 2<N by omega)
  have hp : 1/(N:ℝ)<1/2 := by apply one_div_lt_one_div_of_lt (by norm_num) hn
  let q : Icc (0:ℝ) (1/2) := ⟨1/(N:ℝ),by positivity,hp.le⟩
  exact ⟨q,rfl,single_trial_exact q hp⟩

end RareBernoulli
end

theorem OMA.solution : type_of% @OMA.S_mo_482514.main :=
  ⟨fun T r k hr => ⟨RareBernoulli.source_bound T r k hr,RareBernoulli.variance_bound T r k hr⟩,
    RareBernoulli.question_example⟩
