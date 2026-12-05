import OMAStatements.S_oeis_a073330

/-!
Credit: @chenran818.

A different reduction than the direct conjunction split. Let F(n)=floor(π n)
and G(n)=floor(n/π). For n>0, G(F(n))=G(F(n)-1)=n-1 by irrationality of π
and π>2. Consequently, if an odd starting value first reaches an even
value after r multiplications by F, its actual trajectory goes up r steps
and down r steps, returning to n-1. Universal termination is therefore
reduced to escape from the odd-only multiplication chain.

Moreover, the exact first-hit time a(0)=1 satisfies a(n)=a(G(n))+1 on positive
even inputs and a(n)=a(n-1)+2r on such odd runs. H2 concerns this strictly
contracting scalar recurrence, with no reference to the original stopping
time or the up/down orbit. Its mean can be attacked by distribution of odd
run lengths and Beatty-type preimage weights of G.
-/

namespace OMA.R_oeis_a073330_R2
open OMA.S_oeis_a073330 Filter Asymptotics
open scoped Topology

/-- Escape of the odd-only multiplication chain. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → ∃ r : ℕ, Even ((fun x : ℕ => ⌊Real.pi * (x : ℝ)⌋₊)^[r] n)

/-- Asymptotic for the contracting recurrence; its odd cost is twice the
length of the multiplication run until the first even value. -/
def H2 : Prop :=
  let F := fun x : ℕ => ⌊Real.pi * (x : ℝ)⌋₊
  ∀ A : ℕ → ℕ, A 0 = 1 →
    (∀ n : ℕ, 0 < n → Even n → A n = A ⌊(n : ℝ) / Real.pi⌋₊ + 1) →
    (∀ n r : ℕ, Odd n → (∀ i < r, Odd (F^[i] n)) → Even (F^[r] n) →
      A n = A (n-1) + 2*r) →
    ∃ C : ℝ, 2.8 ≤ C ∧ C < 2.9 ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun N : ℕ => ((∑ k ∈ Finset.Icc 1 N, A k : ℕ) : ℝ))
        (fun N : ℕ => C * N * Real.log N)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073330.main := by
  classical
  intro h1 h2
  let F (n : ℕ) : ℕ := ⌊Real.pi * (n : ℝ)⌋₊
  let G (n : ℕ) : ℕ := ⌊(n : ℝ) / Real.pi⌋₊
  have Flarge (n : ℕ) (hn : 0<n) : n+1 ≤ F n := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    have hpi := Real.pi_gt_three
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    push_cast
    nlinarith
  have Gsmall (n : ℕ) (hn : 0<n) : G n < n := by
    apply (Nat.floor_lt (by positivity)).mpr
    rw [div_lt_iff₀ Real.pi_pos]
    have hpi := Real.pi_gt_three
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    nlinarith
  have inverse_two (n d : ℕ) (hn : 0<n) (hd : d≤1) : G (F n - d) = n-1 := by
    have hpi := Real.pi_gt_three
    have hFlt : (F n : ℝ) < Real.pi*n := by
      have hle := Nat.floor_le (by positivity : 0≤Real.pi*(n:ℝ))
      have hirr : Irrational (Real.pi*(n:ℝ)) :=
        irrational_mul_natCast_iff.mpr ⟨by omega,irrational_pi⟩
      exact lt_of_le_of_ne hle (Ne.symm (hirr.ne_nat (F n)))
    have hlo : Real.pi*(n:ℝ) < (F n:ℝ)+1 := Nat.lt_floor_add_one _
    have hnd : d≤F n := by have := Flarge n hn; omega
    have hd' : (d:ℝ)≤1 := by exact_mod_cast hd
    unfold G
    apply (Nat.floor_eq_iff (by positivity)).mpr
    rw [Nat.cast_sub (by omega : 1≤n), Nat.cast_sub hnd]
    push_cast
    constructor
    · rw [le_div_iff₀ Real.pi_pos]
      nlinarith
    · rw [div_lt_iff₀ Real.pi_pos]
      nlinarith
  have step_odd {n : ℕ} (h : Odd n) : step n = F n := by
    simp [step,F,Nat.not_even_iff_odd.mpr h]
  have step_even {n : ℕ} (h : Even n) : step n = G n := by
    simp [step,G,h]
  have odd_sub_even {n : ℕ} (h : Odd n) : Even (n-1) := by
    rcases h with ⟨k,hk⟩
    refine ⟨k,?_⟩
    omega
  have forward (n r : ℕ) (ho : ∀ i<r, Odd (F^[i] n)) :
      step^[r] n = F^[r] n := by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih (fun i hi => ho i (by omega))]
        exact step_odd (ho r (by omega))
  have reverse (n r : ℕ) (ho : ∀ i≤r, Odd (F^[i] n)) :
      step^[r] (F^[r] n-1) = n-1 := by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [Function.iterate_succ_apply,step_even (odd_sub_even (ho (r+1) le_rfl)),
          Function.iterate_succ_apply']
        have hp : 0<F^[r] n := (ho r (by omega)).pos
        rw [inverse_two _ 1 hp le_rfl]
        exact ih (fun i hi => ho i (by omega))
  have returned (n r : ℕ) (ho : ∀ i<r, Odd (F^[i] n)) (he : Even (F^[r] n))
      (hr : 0<r) : step^[r+r] n = n-1 := by
    rw [Function.iterate_add_apply,forward n r ho]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
    rw [Function.iterate_succ_apply,step_even he,Function.iterate_succ_apply']
    have hp : 0<F^[k] n := (ho k (by omega)).pos
    rw [show G (F (F^[k] n)) = F^[k] n-1 from by
      simpa using inverse_two (F^[k] n) 0 hp (by decide)]
    exact reverse n k (fun i hi => ho i (by omega))
  have terminates (h : ∀ n : ℕ, Odd n → ∃ r : ℕ, Even (F^[r] n)) :
      ∀ n : ℕ, ∃ k, step^[k] n=0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        by_cases hz : n=0
        · exact ⟨0,by simpa using hz⟩
        by_cases he : Even n
        · obtain ⟨k,hk⟩ := ih (G n) (Gsmall n (by omega))
          refine ⟨k+1,?_⟩
          rw [Function.iterate_succ_apply,step_even he,hk]
        · have ho : Odd n := Nat.not_even_iff_odd.mp he
          let r := Nat.find (h n ho)
          have hr : Even (F^[r] n) := Nat.find_spec (h n ho)
          have hmin (i : ℕ) (hi : i<r) : Odd (F^[i] n) :=
            Nat.not_even_iff_odd.mp (Nat.find_min (h n ho) hi)
          have hrpos : 0<r := by
            by_contra! hh
            have h0 : r=0 := by omega
            rw [h0] at hr
            exact he hr
          obtain ⟨k,hk⟩ := ih (n-1) (by omega)
          refine ⟨k+(r+r),?_⟩
          rw [Function.iterate_add_apply,returned n r hmin hr hrpos,hk]

  have hit_mem (ht : ∀ n : ℕ, ∃ k, step^[k] n=0) (n : ℕ) :
      1≤a n ∧ step^[a n-1] n=0 := by
    change sInf {k : ℕ | 1 ≤ k ∧ step^[k-1] n=0} ∈ {k : ℕ | 1 ≤ k ∧ step^[k-1] n=0}
    apply Nat.sInf_mem
    obtain ⟨k,hk⟩ := ht n
    exact ⟨k+1,by simp [hk]⟩
  have a_zero : a 0=1 := by
    apply le_antisymm
    · apply Nat.sInf_le
      simp
    · have h : {k : ℕ | 1≤k ∧ step^[k-1] 0=0}.Nonempty := ⟨1,by simp⟩
      exact (Nat.sInf_mem h).1
  have a_step (ht : ∀ n : ℕ, ∃ k, step^[k] n=0) (n : ℕ) (hn : 0<n) :
      a n = a (step n)+1 := by
    have h1 := hit_mem ht n
    have h2 := hit_mem ht (step n)
    have hn2 : 2≤a n := by
      by_contra! hh
      have hEq : a n - 1 = 0 := by omega
      rw [hEq] at h1
      exact (Nat.ne_of_gt hn) h1.2
    apply le_antisymm
    · apply Nat.sInf_le
      refine ⟨by omega,?_⟩
      rw [show a (step n)+1-1=(a (step n)-1)+1 by omega,Function.iterate_succ_apply,h2.2]
    · have hl : a (step n)≤a n-1 := by
        apply Nat.sInf_le
        refine ⟨by omega,?_⟩
        have hm := h1.2
        rw [show a n-1=(a n-1-1)+1 by omega,Function.iterate_succ_apply] at hm
        exact hm
      omega
  have a_forward (ht : ∀ n : ℕ, ∃ k, step^[k] n=0) (n r : ℕ)
      (ho : ∀ i<r, Odd (F^[i] n)) :
      a n=a (F^[r] n)+r := by
    induction r with
    | zero => simp
    | succ r ih =>
        have h := ih (fun i hi => ho i (by omega))
        have hs := a_step ht (F^[r] n) (ho r (by omega)).pos
        rw [step_odd (ho r (by omega))] at hs
        rw [Function.iterate_succ_apply']
        omega
  have a_reverse (ht : ∀ n : ℕ, ∃ k, step^[k] n=0) (n r : ℕ)
      (ho : ∀ i≤r, Odd (F^[i] n)) : a (F^[r] n-1)=a (n-1)+r := by
    induction r with
    | zero => simp
    | succ r ih =>
        have hp := (ho r (by omega)).pos
        have hlarge := Flarge (F^[r] n) hp
        have hpos : 0<F^[r+1] n-1 := by rw [Function.iterate_succ_apply']; omega
        rw [a_step ht _ hpos,step_even (odd_sub_even (ho (r+1) le_rfl)),
          Function.iterate_succ_apply', inverse_two _ 1 hp le_rfl,
          ih (fun i hi => ho i (by omega))]
        omega
  have a_odd_run (ht : ∀ n : ℕ, ∃ k, step^[k] n=0) (n r : ℕ)
      (hon : Odd n) (ho : ∀ i<r, Odd (F^[i] n)) (he : Even (F^[r] n)) :
      a n = a (n-1)+2*r := by
    have hr : 0<r := by
      by_contra! hn
      have hr0 : r=0 := by omega
      rw [hr0] at he
      exact (Nat.not_even_iff_odd.mpr hon) he
    have hf := a_forward ht n r ho
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
    have hp := (ho k (by omega)).pos
    have hpos : 0<F^[k+1] n := by rw [Function.iterate_succ_apply']; have := Flarge (F^[k] n) hp; omega
    have hs := a_step ht (F^[k+1] n) hpos
    rw [step_even he,Function.iterate_succ_apply'] at hs
    rw [show G (F (F^[k] n)) = F^[k] n-1 from by simpa using inverse_two _ 0 hp (by decide)] at hs
    have hb := a_reverse ht n k (fun i hi => ho i (by omega))
    simp only [Nat.succ_eq_add_one] at hf
    rw [Function.iterate_succ_apply'] at hf
    omega
  have ht := terminates h1
  refine ⟨fun n _ => ht n, ?_⟩
  apply h2 a a_zero
  · intro n hn he
    simpa only [step_even he] using a_step ht n hn
  · intro n r hn ho he
    exact a_odd_run ht n r hn ho he

end OMA.R_oeis_a073330_R2
