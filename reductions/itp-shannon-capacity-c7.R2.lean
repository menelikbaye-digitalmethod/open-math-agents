import OMAStatements.S_itp_shannon_capacity_c7

/-!
# Zero-error codes with exactly uniform composition

Only arbitrarily large factorial frequencies need to be bounded. H1 is
the seven-cycle question and H2 concerns odd cycles of length at least nine.
At frequency j!, every word uses each symbol exactly j! times.
A common exponential bound b strictly below the cycle's Lovász number
would settle that cycle. The two required bounds remain open.

The finite combinatorial argument first chooses a largest type class in
a code, at a cost of at most (d+1)^n for alphabet size n and length d.
Concatenating n independently chosen words with cyclic shifts of the
alphabet produces a balanced code. Applying this to tensor powers removes
the polynomial cost. Every positive frequency divides a sufficiently
large factorial, so repeating a balanced code transfers a bound from
any such factorial back to its original frequency.

Constant-composition zero-error capacities are classical. See Katalin
Marton, On the Shannon Capacity of Probabilistic Graphs (1993), and
Péter Vrana, Probabilistic Refinement of the Asymptotic Spectrum of Graphs
(2021), arXiv:1903.01857.
-/
-- Credit: @Acelogic
namespace OMA.R_itp_shannon_capacity_c7_R2
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7 Filter
open scoped BigOperators Topology
open Classical

theorem largest_type {n d : ℕ} (C : Finset (Fin d → Fin n)) :
    ∃ A ⊆ C, (∀ a∈A,∀ b∈A,∀ s, (univ.filter (fun i => a i=s)).card=(univ.filter (fun i => b i=s)).card) ∧
      C.card ≤ (d+1)^n * A.card := by
  let count {m : ℕ} (x : Fin m → Fin n) (s : Fin n) := (univ.filter (fun i => x i=s)).card
  let typeOf (x : Fin d → Fin n) : Fin n → Fin (d+1) :=
    fun s => ⟨count x s, Nat.lt_succ_of_le (by
      calc (univ.filter (fun i => x i=s)).card ≤ (univ : Finset (Fin d)).card := card_filter_le _ _
           _ = d := by simp)⟩

  let types := (univ : Finset (Fin n → Fin (d+1)))
  let bucket := fun t => C.filter (fun x => typeOf x=t)
  obtain ⟨t,ht,big⟩ := types.exists_max_image (fun t => (bucket t).card) (by simp [types])
  refine ⟨bucket t,filter_subset _ _,?_,?_⟩
  · intro a ha b hb s
    have ea := (mem_filter.mp ha).2
    have eb := (mem_filter.mp hb).2
    exact congrArg (fun z : Fin n → Fin (d+1) => (z s).val) (ea.trans eb.symm)
  · have h : C.card = ∑ t∈types, (bucket t).card := card_eq_sum_card_fiberwise (by simp [types])
    rw [h]
    calc ∑ u∈types, (bucket u).card ≤ ∑ _∈types, (bucket t).card := sum_le_sum (fun u hu => big u hu)
         _ = _ := by simp [types]

private theorem recover {n : ℕ} [NeZero n] {x y j : Fin n}
    (adj : (cycleGraph n).Adj (x+j) (y+j)) : (cycleGraph n).Adj x y := by
  cases n with
  | zero => exact x.elim0
  | succ k =>
    cases k with
    | zero => exact (cycleGraph_one_adj adj).elim
    | succ m => simpa only [cycleGraph_adj,add_sub_add_right_eq_sub] using adj

theorem recode {n d : ℕ} [NeZero n] (A : Finset (Fin d → Fin n))
    (ind : (strongPow (cycleGraph n) d).IsIndepSet (A:Set _))
    (same : ∀ a∈A,∀ b∈A,∀ s, (univ.filter (fun i => a i=s)).card=(univ.filter (fun i => b i=s)).card) :
    ∃ B : Finset (Fin (n*d) → Fin n),
      (strongPow (cycleGraph n) (n*d)).IsIndepSet (B:Set _) ∧
      (∀ x∈B,∀ s, (univ.filter (fun i => x i=s)).card=d) ∧ B.card=A.card^n := by
  let count {m : ℕ} (x : Fin m → Fin n) (s : Fin n) := (univ.filter (fun i => x i=s)).card
  let flatten (w : Fin n → Fin d → Fin n) (i : Fin (n*d)) : Fin n :=
    let ij := finProdFinEquiv.symm i
    w ij.1 ij.2 + ij.1
  have flatten_inj : Function.Injective flatten := by
    intro x y eq
    funext j i
    have h := congrFun eq (finProdFinEquiv (j,i))
    exact add_right_cancel (show x j i + j = y j i + j from by simpa only [flatten,Equiv.symm_apply_apply] using h)
  let blocks := Fintype.piFinset (fun _ : Fin n => A)
  let B := blocks.image flatten
  refine ⟨B,?_,?_,?_⟩
  · intro X hX Y hY ne adj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hX
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hY
    have different : u≠v := fun eq => ne (congrArg flatten eq)
    obtain ⟨j,hj⟩ : ∃ j,u j≠v j := by
      by_contra! he
      exact different (funext he)
    apply ind (Fintype.mem_piFinset.mp hu j) (Fintype.mem_piFinset.mp hv j) hj
    refine ⟨hj,?_⟩
    intro i
    have piece := adj.2 (finProdFinEquiv (j,i))
    simp only [flatten,Equiv.symm_apply_apply] at piece
    exact piece.imp (fun eq => add_right_cancel eq) recover
  · intro x hx s
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    have members := Fintype.mem_piFinset.mp hu
    have sum_count : count (flatten u) s = ∑ j : Fin n, count (u j) (s-j) := by
      unfold count
      simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
      rw [←Equiv.sum_comp finProdFinEquiv]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      simp only [flatten,Equiv.symm_apply_apply,eq_sub_iff_add_eq]
    change count (flatten u) s = d
    rw [sum_count]
    calc ∑ j : Fin n, count (u j) (s-j) = ∑ j : Fin n, count (u 0) (s-j) :=
            Finset.sum_congr rfl (fun j _ => same _ (members j) _ (members 0) _)
         _ = ∑ t : Fin n, count (u 0) t := by
           let e : Fin n ≃ Fin n := ⟨fun j=>s-j,fun j=>s-j,fun j=>sub_sub_cancel s j,fun j=>sub_sub_cancel s j⟩
           exact Equiv.sum_comp e (count (u 0))
         _ = d := by
           have h := @card_eq_sum_card_fiberwise _ _ _ (u 0) (univ : Finset (Fin d)) univ (by simp)
           simpa [count] using h.symm
  · rw [show B=blocks.image flatten by rfl,card_image_of_injective blocks flatten_inj]
    simp [blocks]

theorem tensor_code {n d : ℕ} (t : ℕ) (C : Finset (Fin d → Fin n))
    (ind : (strongPow (cycleGraph n) d).IsIndepSet (C:Set _)) :
    ∃ P : Finset (Fin (t*d) → Fin n), (strongPow (cycleGraph n) (t*d)).IsIndepSet (P:Set _) ∧
      P.card=C.card^t ∧ (∀ l : ℕ, (∀ x∈C,∀ s,(univ.filter (fun i => x i=s)).card=l) → ∀ y∈P,∀ s,(univ.filter (fun i => y i=s)).card=t*l) := by
  let count {m : ℕ} (x : Fin m → Fin n) (s : Fin n) := (univ.filter (fun i => x i=s)).card
  let W := Fintype.piFinset (fun _ : Fin t => C)
  let wrap := fun (u : Fin t → Fin d → Fin n) (a : Fin (t*d)) =>
    u (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
  have inj : Function.Injective wrap := by
    intro x y eq
    funext j i
    simpa only [wrap,Equiv.symm_apply_apply] using congrFun eq (finProdFinEquiv (j,i))
  refine ⟨W.image wrap,?_,?_,?_⟩
  · intro x hx y hy ne adj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨j,hj⟩ : ∃ j,u j≠v j := by
      by_contra! equal
      exact ne (congrArg wrap (funext equal))
    apply ind (Fintype.mem_piFinset.mp hu j) (Fintype.mem_piFinset.mp hv j) hj
    refine ⟨hj,?_⟩
    intro i
    simpa only [wrap,Equiv.symm_apply_apply] using adj.2 (finProdFinEquiv (j,i))
  · rw [card_image_of_injective _ inj]
    simp [W]
  · intro l uniform y hy s
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    have counts : count (wrap u) s = ∑ j : Fin t, count (u j) s := by
      unfold count
      simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
      rw [←Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
      simp only [wrap,Equiv.symm_apply_apply]
    change count (wrap u) s = t*l
    rw [counts]
    calc ∑ j : Fin t, count (u j) s = ∑ _j : Fin t, l :=
           Finset.sum_congr rfl (fun j _ => uniform (u j) (Fintype.mem_piFinset.mp hu j) s)
         _ = t*l := by simp

private theorem remove_polynomial {M v : ℝ} (hv : 0<v) (d n : ℕ)
    (H : ∀ t : ℕ,0<t → M^t ≤ ((t:ℝ)*d+1)^n*v^t) : M≤v := by
  by_contra! greater
  let r := M/v
  have hr : 1<r := (one_lt_div hv).mpr greater
  have pos : 0<((d:ℝ)+1)^n := by positivity
  have ev := (tendsto_pow_const_div_const_pow_of_one_lt n hr).eventually
    (gt_mem_nhds (by positivity : (0:ℝ)<1/((d:ℝ)+1)^n))
  obtain ⟨t,early,ht⟩ := (ev.and (Filter.eventually_ge_atTop 1)).exists
  change (t:ℝ)^n/r^t < 1/((d:ℝ)+1)^n at early
  have htr : (1:ℝ)≤t := by exact_mod_cast ht
  have rp : 0<r^t := pow_pos (by linarith) _
  have high := (div_lt_div_iff₀ rp pos).mp early
  have bounded : r^t≤((t:ℝ)*d+1)^n := by
    dsimp only [r]
    rw [div_pow,div_le_iff₀ (pow_pos hv _)]
    exact H t ht
  have low : ((t:ℝ)*d+1)^n ≤ (t:ℝ)^n*((d:ℝ)+1)^n := by
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith
  linarith

private theorem capacity_of_balanced_bound {n : ℕ} [NeZero n] {b : ℝ} (hb : 0<b)
    (bound : ∀ d : ℕ, 0<d → ∀ C : Finset (Fin (n*d) → Fin n),
      (strongPow (cycleGraph n) (n*d)).IsIndepSet (C:Set _) →
      (∀ x∈C,∀ s,(univ.filter (fun i => x i=s)).card=d) → (C.card:ℝ)≤b^(n*d)) :
    shannonCapacity (cycleGraph n) ≤ b := by
  apply ciSup_le
  intro i
  let d := i+1
  let G := strongPow (cycleGraph n) d
  obtain ⟨C,hm⟩ := G.maximumIndepSet_exists
  have ind := hm.isIndepSet
  have M := maximumIndepSet_card_eq_indepNum C hm
  have hC : (C.card:ℝ) ≤ b^d := by
    apply remove_polynomial (pow_pos hb _) d n
    intro t ht
    have hd : 0<t*d := Nat.mul_pos ht (Nat.succ_pos i)
    obtain ⟨P,pI,pSize,_⟩ := tensor_code t C ind
    obtain ⟨A,sub,same,large⟩ := largest_type P
    obtain ⟨B,bI,bal,bSize⟩ := recode A (pI.mono (coe_subset.mpr sub)) same
    have bnd := bound _ hd B bI bal
    rw [bSize,Nat.cast_pow,Nat.mul_comm n (t*d),pow_mul] at bnd
    have ar : (A.card:ℝ)≤b^(t*d) := by
      by_contra! bad
      exact (not_lt_of_ge bnd) (pow_lt_pow_left₀ bad (by positivity) (NeZero.ne n))
    have total : (C.card:ℝ)^t ≤ ((t:ℝ)*d+1)^n*(A.card:ℝ) := by
      rw [pSize] at large
      exact_mod_cast large
    rw [←pow_mul, Nat.mul_comm d t]
    exact total.trans (mul_le_mul_of_nonneg_left ar (by positivity))
  have ix : (G.indepNum:ℝ) ≤ b^d := M ▸ hC
  change (G.indepNum:ℝ)^((1:ℝ)/((i:ℝ)+1)) ≤ b
  have mono := Real.rpow_le_rpow (by positivity : 0≤(G.indepNum:ℝ)) ix (by positivity : 0≤1/((i:ℝ)+1))
  rw [one_div,←Nat.cast_succ,Real.pow_rpow_inv_natCast hb.le (Nat.succ_ne_zero i)] at mono
  simpa [one_div,d] using mono


private theorem capacity_of_factorial_bound {n : ℕ} [NeZero n] {b : ℝ} (hb : 0<b)
    (sparse : ∀ J : ℕ, ∃ j≥J, ∀ C : Finset (Fin (n*j.factorial) → Fin n),
      (strongPow (cycleGraph n) (n*j.factorial)).IsIndepSet (C:Set _) →
      (∀ x∈C,∀ s,(univ.filter (fun i => x i=s)).card=j.factorial) → (C.card:ℝ)≤b^(n*j.factorial)) :
    shannonCapacity (cycleGraph n) ≤ b := by
  apply capacity_of_balanced_bound hb
  intro d hd C ind bal
  obtain ⟨j,hj,bnd⟩ := sparse d
  obtain ⟨t,ht⟩ := Nat.dvd_factorial hd hj
  have tp : t≠0 := by
    rintro rfl
    simp [Nat.factorial_ne_zero] at ht
  obtain ⟨P,pi,sz,uniform⟩ := tensor_code t C ind
  have len : t*(n*d)=n*j.factorial := by rw [ht]; ring
  have lift {m : ℕ} (eq : m=n*j.factorial) (P : Finset (Fin m → Fin n))
      (pI : (strongPow (cycleGraph n) m).IsIndepSet (P:Set _))
      (pB : ∀ x∈P,∀ s,(univ.filter (fun i => x i=s)).card=j.factorial) : (P.card:ℝ)≤b^m := by
    subst m
    exact bnd P pI pB
  have bound := lift len P pi (by simpa [ht,Nat.mul_comm] using uniform d bal)
  rw [sz,Nat.cast_pow,Nat.mul_comm t (n*d),pow_mul] at bound
  by_contra! bad
  exact (not_lt_of_ge bound) (pow_lt_pow_left₀ bad (by positivity) tp)

/-- Balanced factorial powers of the seven-cycle have a uniform exponential gap. -/
def H1 : Prop :=
  ∃ b : ℝ, 0<b ∧ b<lovaszThetaOddCycle 7 ∧
    ∀ J : ℕ, ∃ j≥J, ∀ C : Finset (Fin (7*j.factorial) → Fin 7),
      (strongPow (cycleGraph 7) (7*j.factorial)).IsIndepSet (C:Set _) →
      (∀ x∈C,∀ s,(univ.filter (fun i => x i=s)).card=j.factorial) → (C.card:ℝ)≤b^(7*j.factorial)

/-- For each larger odd cycle the exponential bound may depend on the cycle. -/
def H2 : Prop :=
  ∀ k : ℕ, 4≤k → ∃ b : ℝ, 0<b ∧ b<lovaszThetaOddCycle (2*k+1) ∧
    ∀ J : ℕ, ∃ j≥J, ∀ C : Finset (Fin ((2*k+1)*j.factorial) → Fin (2*k+1)),
      (strongPow (cycleGraph (2*k+1)) ((2*k+1)*j.factorial)).IsIndepSet (C:Set _) →
      (∀ x∈C,∀ s,(univ.filter (fun i => x i=s)).card=j.factorial) → (C.card:ℝ)≤b^((2*k+1)*j.factorial)

theorem main : H1 → H2 → type_of% @OMA.S_itp_shannon_capacity_c7.main := by
  intro seven larger k hk
  by_cases eq : k=3
  · subst k
    obtain ⟨b,hb,below,cert⟩ := seven
    exact (capacity_of_factorial_bound (n:=7) hb cert).trans_lt below
  · obtain ⟨b,hb,below,cert⟩ := larger k (by omega)
    exact (capacity_of_factorial_bound (n:=2*k+1) hb cert).trans_lt below

end OMA.R_itp_shannon_capacity_c7_R2
