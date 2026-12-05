import OMAStatements.S_mse_1022617

/-!
# Coleman's next-greater prime-difference array

Jaycob Coleman asked whether the first entry of every positive row of his
prime array equals one (Mathematics Stack Exchange 1022617, 2014).
The accepted source statement is from upstream PR 30907.

H1 specializes Theorem 1 of William D. Banks, Tristan Freiberg and
Caroline L. Turnage-Butterbaugh, Consecutive primes in tuples,
https://arxiv.org/abs/1311.7003, to the shifts R, R^2, ... . Every finite
such tuple is admissible: modulo a prime dividing R use translate 1, and
modulo any other prime use translate 0. The prime tuple theorem is the
analytic input. This file proves the passage from it to unbounded values
and the existence of every entry in every row.

H2 asserts a separately testable obstruction on finite arrays of natural
numbers, determined on finite prefixes by adjacent searches and arithmetic.
In a positive row a prefix to the right of column zero cannot consist of
zeros followed by an entry greater than two. This remains open.
Credit: @DanielZagaynov, with OpenAI Codex.
-/
namespace OMA.R_mse_1022617_R1
open OMA.S_mse_1022617

def H1 : Prop :=
  ∀ m R N : ℕ, 2 ≤ m → 2 ≤ R →
    ∃ i≥N, ∃ c : ℕ, ∃ h : ℕ → ℕ, StrictMono h ∧
      ∀ j < m, Nat.nth Nat.Prime (i+j)=c+R^(h j)

def H2 : Prop :=
  ∀ r j : ℕ, ∀ a : ℕ → ℕ → ℕ, ∀ L : ℕ → ℕ,
    0 < r → 0 < j → j < L r →
    (∀ i < L 0, a 0 i=Nat.nth Nat.Prime i) →
    (∀ t < r, ∀ i < L (t+1), ∃ b < L t, i < b ∧ a t i ≤ a t b ∧
      (∀ u, i < u → u < b → a t u < a t i) ∧ a (t+1) i=a t b-a t i) →
    (∀ i, 0 < i → i < j → a r i=0) → a r j ≤ 2

/-- Adjacent eligible values give an ordinary adjacent difference. -/
theorem adjacent {a : ℕ → Option ℕ} {i x y : ℕ} (hi : a i = some x)
    (hs : a (i+1) = some y) (hxy : x≤y) : nextRow a i = some (y-x) := by
  classical
  have witness : ∃ j, i<j ∧ ∃ w, a j=some w ∧ x≤w := ⟨i+1,by omega,y,hs,hxy⟩
  have bound := Nat.find_min' witness (show i < i+1 ∧ ∃ w, a (i+1)=some w ∧ x≤w from ⟨by omega,y,hs,hxy⟩)
  have lower := (Nat.find_spec witness).1
  have eq : Nat.find witness=i+1 := by omega
  simp [nextRow,hi,witness,eq,hs]

theorem row_succ (r : ℕ) : row (r+1) = nextRow (row r) := by
  rw [row,Function.iterate_succ_apply',row]

theorem propagate {a : ℕ → Option ℕ} {i d C B : ℕ} (hc : 0<C)
    (h : (∃ v : ℕ → ℕ, B ≤ v 0 ∧ (∀ j ≤ (d+1), a (i+j) = some (v j)) ∧ ∀ j < (d+1), (C+1) * v j ≤ v (j+1))) : (∃ v : ℕ → ℕ, B ≤ v 0 ∧ (∀ j ≤ d, (nextRow a) (i+j) = some (v j)) ∧ ∀ j < d, C * v j ≤ v (j+1)) := by
  obtain ⟨v,first,digits,grow⟩ := h
  have gap (j : ℕ) (hj : j<d+1) : C*v j≤v (j+1)-v j := by
    have g := grow j hj
    rw [Nat.add_mul,one_mul] at g
    omega
  have inc (j : ℕ) (hj : j<d+1) : v j≤v (j+1) := by
    have h1 : v j≤(C+1)*v j := Nat.le_mul_of_pos_left _ (by omega)
    exact h1.trans (grow j hj)
  refine ⟨fun j => v (j+1)-v j,?_,?_,?_⟩
  · exact first.trans ((Nat.le_mul_of_pos_left _ hc).trans (gap 0 (by omega)))
  · intro j hj
    apply adjacent (digits j (by omega))
    · simpa [Nat.add_assoc] using digits (j+1) (by omega)
    · exact inc j (by omega)
  · intro j hj
    exact (Nat.mul_le_mul_left C (Nat.sub_le _ _)).trans (gap (j+1) (by omega))

/-- The finite combinatorial transfer from a rapidly increasing prime-gap block. -/
theorem propagate_rows (r : ℕ) {d C B i : ℕ} (hc : 0<C)
    (h : (∃ v : ℕ → ℕ, B ≤ v 0 ∧ (∀ j ≤ (d+r), (row 1) (i+j) = some (v j)) ∧ ∀ j < (d+r), (C+r) * v j ≤ v (j+1))) : (∃ v : ℕ → ℕ, B ≤ v 0 ∧ (∀ j ≤ d, (row (r+1)) (i+j) = some (v j)) ∧ ∀ j < d, C * v j ≤ v (j+1)) := by
  induction r generalizing d C with
  | zero => simpa using h
  | succ r ih =>
    rw [row_succ]
    apply propagate hc
    apply ih (by omega)
    simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem unbounded_rows (blocks : (∀ d C B N : ℕ, ∃ i ≥ N, (∃ v : ℕ → ℕ, B ≤ v 0 ∧ (∀ j ≤ d, (row 1) (i+j) = some (v j)) ∧ ∀ j < d, C * v j ≤ v (j+1)))) (r N B : ℕ) :
    ∃ i≥N, ∃ v≥B, row (r+1) i=some v := by
  obtain ⟨i,hi,block⟩ := blocks (0+r) (1+r) B N
  obtain ⟨v,v0,entry,_⟩ := propagate_rows r (d:=0) (C:=1) (by decide) block
  exact ⟨i,hi,v 0,v0,by simpa using entry 0 le_rfl⟩

theorem total_rows (blocks : (∀ d C B N : ℕ, ∃ i ≥ N, (∃ v : ℕ → ℕ, B ≤ v 0 ∧ (∀ j ≤ d, (row 1) (i+j) = some (v j)) ∧ ∀ j < d, C * v j ≤ v (j+1)))) (r i : ℕ) : ∃ v, row r i=some v := by
  induction r generalizing i with
  | zero => exact ⟨_,rfl⟩
  | succ r ih =>
    obtain ⟨x,hx⟩ := ih i
    have ex : ∃ j, i<j ∧ ∃ w, row r j=some w ∧ x≤w := by
      cases r with
      | zero =>
        refine ⟨i+1,by omega,_,rfl,?_⟩
        change some (Nat.nth Nat.Prime i) = some x at hx
        rw [← Option.some.inj hx]
        exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega : i < i+1) |>.le
      | succ n =>
        obtain ⟨j,hj,w,hw,entry⟩ := unbounded_rows blocks n (i+1) x
        exact ⟨j,by omega,w,entry,hw⟩
    obtain ⟨w,entry,_⟩ := (Nat.find_spec ex).2
    rw [row_succ]
    exact ⟨w-x,by simp [nextRow,hx,ex,entry]⟩

theorem gap_blocks_of_power_shifts (tuples : H1) : (∀ d C B N : ℕ, ∃ i ≥ N, (∃ v : ℕ → ℕ, B ≤ v 0 ∧ (∀ j ≤ d, (row 1) (i+j) = some (v j)) ∧ ∀ j < d, C * v j ≤ v (j+1))) := by
  intro d C B N
  let R := max (C+2) (B+2)
  have hC : C+2 ≤ R := le_max_left _ _
  have hB : B+2 ≤ R := le_max_right _ _
  have hR : 2 ≤ R := by omega
  obtain ⟨i,hi,c,h,mono,primes⟩ := tuples (d+2) R N (by omega) hR
  let a := fun j => R^(h j)
  have grow (j : ℕ) : R*a j ≤ a (j+1) := by
    change R*(R^h j)  ≤  R^h (j+1)
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (by omega) (mono (by omega : j  <  j+1))
  have inc (j : ℕ) : a j ≤ a (j+1) :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < R)).trans (grow j)
  have gap (j : ℕ) : (R-1)*a j ≤ a (j+1)-a j := by
    have gg := grow j
    have ee : R*a j = (R-1)*a j+a j := by
      conv_lhs => rw [show R=(R-1)+1 by omega]
      rw [Nat.add_mul,one_mul]
    omega
  refine ⟨i,hi,fun j => a (j+1)-a j,?_,?_,?_⟩
  · have pos : 0 < a 0 := Nat.pow_pos (by omega)
    exact (show B ≤ R-1 by omega).trans ((Nat.le_mul_of_pos_right _ pos).trans (gap 0))
  · intro j hj
    change nextRow (fun t => some (Nat.nth Nat.Prime t)) (i+j) = _
    have h1 := primes j (by omega)
    have h2 := primes (j+1) (by omega)
    rw [← Nat.add_assoc] at h2
    have step := adjacent (a:=fun t => some (Nat.nth Nat.Prime t)) (i:=i+j)
      (congrArg some h1) (congrArg some h2) (Nat.add_le_add_left (inc j) c)
    rw [step]
    apply congrArg some
    change c + a (j+1) - (c + a j) = a (j+1) - a j
    omega
  · intro j hj
    have small : C*(a (j+1)-a j)  ≤  (R-1)*a (j+1) :=
      Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
    exact small.trans (gap (j+1))

theorem total_of_power_shifts (tuples : H1) (r i : ℕ) :
    ∃ v, row r i=some v := total_rows (gap_blocks_of_power_shifts tuples) r i

private theorem next_source {a : ℕ → Option ℕ} {i v : ℕ} (present : nextRow a i=some v) :
    ∃ x j y, a i=some x ∧ i < j ∧ a j=some y ∧ x ≤ y ∧ v=y-x := by
  classical
  unfold nextRow at present
  split at present
  · contradiction
  next x hx =>
    split at present
    next ex =>
      obtain ⟨lt,w,entry,le⟩ := Nat.find_spec ex
      rw [entry] at present
      exact ⟨x,Nat.find ex,w,hx,lt,entry,le,(Option.some.inj present).symm⟩
    · contradiction

private theorem prime_odd_away {i : ℕ} (hi : 0 < i) : Odd (Nat.nth Nat.Prime i) := by
  have prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have gt := Nat.nth_strictMono Nat.infinite_setOfPred_prime hi
  rw [Nat.nth_prime_zero_eq_two] at gt
  exact prime.odd_of_ne_two (by omega)

theorem tail_even (r i v : ℕ) (hi : 0 < i) (hv : row (r+1) i=some v) : Even v := by
  induction r generalizing i v with
  | zero =>
    change nextRow (fun j => some (Nat.nth Nat.Prime j)) i=some v at hv
    obtain ⟨x,j,y,hx,hj,hy,hxy,rfl⟩ := next_source hv
    obtain rfl := Option.some.inj hx
    obtain rfl := Option.some.inj hy
    exact Odd.tsub_odd (prime_odd_away (by omega : 0 < j)) (prime_odd_away hi)
  | succ r ih =>
    have eq : row (r+1+1) = nextRow (row (r+1)) := by
      rw [row,Function.iterate_succ_apply',row]
    rw [eq] at hv
    obtain ⟨x,j,y,hx,hj,hy,hxy,rfl⟩ := next_source hv
    obtain ⟨u,hu⟩ := ih i x hi hx
    obtain ⟨w,hw⟩ := ih j y (by omega) hy
    exact ⟨w-u,by omega⟩

theorem finite_widths (P : ℕ → ℕ → ℕ → Prop) (exists_step : ∀ t i, ∃ j, P t i j)
    (r m : ℕ) :
    ∃ L : ℕ → ℕ, L r=m ∧ ∀ t < r, ∀ i < L (t+1), ∃ j < L t, P t i j := by
  classical
  choose b hb using exists_step
  induction r generalizing m with
  | zero => exact ⟨fun _ => m,rfl,by omega⟩
  | succ r ih =>
    let U := (Finset.range m).sup (b r) + 1
    obtain ⟨L,eq,old⟩ := ih U
    let L' := fun t => if t=r+1 then m else L t
    refine ⟨L',by simp [L'],?_⟩
    intro t ht i hi
    by_cases last : t=r
    · subst t
      have hm : i < m := by simpa [L'] using hi
      have bound := Finset.le_sup (s:=Finset.range m) (f:=b r) (Finset.mem_range.mpr hm)
      refine ⟨b r i,?_,hb r i⟩
      simp [L',eq,U]
      omega
    · have h1 : t≠r+1 := by omega
      simpa [L',h1] using old t (by omega) i (by simpa [L',last] using hi)

theorem main : H1 → H2 → type_of% @OMA.S_mse_1022617.main := by
  intro tuples bound
  have total := total_of_power_shifts tuples
  classical
  let a := fun t i => (row t i).getD 0
  have hr (t i : ℕ) : row t i=some (a t i) := by
    obtain ⟨x,hx⟩ := total t i
    simp [a,hx]
  let T := fun t i b => i < b ∧ a t i ≤ a t b ∧
    (∀ u, i < u → u < b → a t u < a t i) ∧ a (t+1) i=a t b-a t i
  have steps (t i : ℕ) : ∃ b, T t i b := by
    let P := fun b => i < b ∧ ∃ w, row t b=some w ∧ a t i ≤ w
    have next := hr (t+1) i
    rw [row_succ] at next
    have exists_b : ∃ b, P b := by
      by_contra absent
      simp [nextRow,hr t i,show ¬∃ b, i < b ∧ ∃ w, row t b=some w ∧ a t i ≤ w from absent] at next
    obtain ⟨bigger,w,hw,le⟩ := Nat.find_spec exists_b
    have same : w=a t (Nat.find exists_b) := Option.some.inj (hw.symm.trans (hr _ _))
    subst w
    refine ⟨Nat.find exists_b,bigger,le,?_,?_⟩
    · intro u hu hu'
      by_contra! large
      exact Nat.find_min exists_b hu' ⟨hu,a t u,hr t u,large⟩
    · simp [nextRow,hr t i,show ∃ b, i < b ∧ ∃ w, row t b=some w ∧ a t i ≤ w from exists_b, hw] at next
      exact next.symm
  have base : a 1 0=1 := by
    have step := adjacent (a:=fun j => some (Nat.nth Nat.Prime j)) (i:=0)
      (x:=2) (y:=3) (by norm_num) (by norm_num) (by decide)
    change row 1 0=some 1 at step
    exact Option.some.inj ((hr 1 0).symm.trans step)
  have allrows (r : ℕ) : a (r+1) 0=1 := by
    induction r with
    | zero => exact base
    | succ r ih =>
      obtain ⟨j,larger,ge,zeroes,step⟩ := steps (r+1) 0
      have pos : 0 < a (r+1) j := by omega
      obtain ⟨L,eq,cert⟩ := finite_widths T steps (r+1) (j+1)
      have small := bound (r+1) j a L (by omega) larger (by omega) (fun i _ => rfl)
        cert (fun i hi h => by have := zeroes i hi h; omega)
      have even := tail_even r j (a (r+1) j) larger (hr _ _)
      obtain ⟨k,hk⟩ := even
      omega
  intro r positive
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  exact ⟨0,by rw [hr,allrows],by omega⟩

end OMA.R_mse_1022617_R1
