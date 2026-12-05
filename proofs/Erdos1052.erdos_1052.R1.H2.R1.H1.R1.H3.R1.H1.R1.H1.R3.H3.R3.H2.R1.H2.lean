import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H2_R1
import Mathlib

/-! Exterior prime factors of a jointly realizable ray with unbounded multipliers.
The component-limit and exterior-product helpers are from futurum-dev PRs 52532 and 52476. -/

namespace RayExterior
open Finset Filter Topology

theorem component_limit (l : Ultrafilter ℕ) (x : ℕ → ℕ) : ∃ w : ℚ,
    (∀ᶠ i in l, w ≤ 1+1/(x i:ℚ)) ∧ Tendsto (fun i => 1+1/(x i:ℚ)) l (𝓝 w) := by
  classical
  by_cases small : ∃ a : ℕ, ∀ᶠ i in l, x i=a
  · obtain ⟨a,ha⟩ := small
    have he : (fun i => 1+1/(x i:ℚ)) =ᶠ[l] (fun _ => 1+1/(a:ℚ)) := ha.mono (fun i h => by simp [h])
    exact ⟨_,he.mono (fun _ h => h.ge),tendsto_const_nhds.congr' he.symm⟩
  · have top : Tendsto x l atTop := by
      apply tendsto_atTop.mpr
      intro K
      have ev : ∀ᶠ i in l, ∀ j ∈ range K, x i ≠ j :=
        (Filter.eventually_all_finset _).mpr (fun j _ => l.eventually_not.mpr (fun h => small ⟨j,h⟩))
      exact ev.mono fun i hi => by by_contra! lt; exact hi _ (mem_range.mpr lt) rfl
    refine ⟨1,Eventually.of_forall (fun i => le_add_of_nonneg_right (by positivity)),?_⟩
    simpa using (tendsto_const_nhds (x := (1:ℚ))).add (tendsto_one_div_atTop_nhds_zero_nat.comp top)


theorem no_bounded_exterior (B : ℕ) (f m : ℕ → ℕ) (inc : StrictMono f)
    (pos : ∀ i, 0 < f i) (edge : ∀ i, f (i+1)+1=m i*f i)
    (large : ∀ A, ∃ i, A < m i) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ x : Fin B → ℕ,
      (∏ j, (1+1/(x j:ℚ))) * (∏ i ∈ range (k+1), (1+1/(f i:ℚ))) ≠ 2 := by
  classical
  by_contra! all
  choose k grows x eq using all
  let M (i : ℕ) := ∏ j ∈ range i, m j
  have step (i : ℕ) : 2 ≤ m i := by
    have h := edge i
    have rise := inc (Nat.lt_succ_self i)
    by_contra! small
    have le := Nat.mul_le_mul_right (f i) (show m i ≤ 1 by omega)
    rw [one_mul] at le
    have v : f (i+1)+1 ≤ f i := h.le.trans le
    exact (not_lt_of_ge v) ((show f i < f (i+1) from rise).trans (Nat.lt_succ_self _))
  have mp (i : ℕ) : 0 < M i := prod_pos fun j _ => lt_of_lt_of_le (by decide : 0 < 2) (step j)
  have ms (i : ℕ) : M (i+1)=M i*m i := prod_range_succ ..
  have ft (i : ℕ) : (0:ℚ)<f i := by exact_mod_cast pos i
  have E (i : ℕ) : (f (i+1):ℚ)+1=(m i:ℚ)*f i := by exact_mod_cast edge i
  have tel (j : ℕ) : (∏ i ∈ range (j+1), (1+1/(f i:ℚ))) * f j = (f 0+1:ℚ)*M j := by
    induction j with
    | zero => simp [M]; field_simp [(ft 0).ne']
    | succ j ih =>
      rw [prod_range_succ,ms,Nat.cast_mul]
      have h : (1+1/(f (j+1):ℚ))*f (j+1)=(m j:ℚ)*f j := by
        rw [←E]; field_simp [(ft _).ne']
      rw [mul_assoc,h]
      linear_combination (m j:ℚ)*ih
  let l := hyperfilter ℕ
  let w (j : ℕ) : ℚ := ∏ b, (1+1/(x j b:ℚ))
  choose c _ conv using fun b : Fin B => component_limit l (fun j => x j b)
  let A : ℚ := (f 0+1:ℚ)*(∏ b, c b)/2
  let a (j : ℕ) : ℚ := (f (k j):ℚ)/(M (k j))
  have ae (j : ℕ) : a j=(f 0+1:ℚ)*w j/2 := by
    have nm : (M (k j):ℚ) ≠ 0 := by exact_mod_cast (mp _).ne'
    apply (div_eq_iff nm).mpr
    have h := tel (k j)
    have ee : w j * (∏ i ∈ range (k j+1), (1+1/(f i:ℚ)))=2 := eq j
    linear_combination w j/2*h - (f (k j):ℚ)/2*ee
  have limw : Tendsto w l (𝓝 (∏ b, c b)) := tendsto_finsetProd _ (fun b _ => conv b)
  have lima : Tendsto a l (𝓝 A) := ((tendsto_const_nhds.mul limw).div_const 2).congr (fun j => (ae j).symm)
  let y (i : ℕ) (v : ℚ) := (f i:ℚ) - M i*v
  have carry (i : ℕ) (v : ℚ) : (m i:ℚ)*y i v=1+y (i+1) v := by
    dsimp [y]; rw [ms,Nat.cast_mul]; linear_combination -(E i)
  have finite (i j : ℕ) (hj : i ≤ k j) : 0 ≤ y i (a j) ∧ y i (a j) ≤ 1 := by
    induction hj using Nat.decreasingInduction with
    | self =>
      have z : y (k j) (a j)=0 := by
        dsimp [y,a]
        field_simp [(show (M (k j):ℚ) ≠ 0 by exact_mod_cast (mp _).ne')]
        <;> ring
      simp [z]
    | of_succ i h ih =>
      have e := carry i (a j)
      have two : (2:ℚ) ≤ m i := by exact_mod_cast step i
      refine ⟨?_,?_⟩
      · by_contra! neg
        have := mul_neg_of_pos_of_neg (show (0:ℚ) < m i by linarith) neg
        linarith [ih.1]
      · by_contra! high
        have := mul_lt_mul_of_pos_left high (show (0:ℚ) < m i by linarith)
        linarith [ih.2]
  have bounds (i : ℕ) : 0 ≤ y i A ∧ y i A ≤ 1 := by
    have late : ∀ᶠ j in l, i ≤ j := Nat.hyperfilter_le_atTop (eventually_ge_atTop i)
    have ev : ∀ᶠ j in l, i ≤ k j := late.mono (fun j hj => hj.trans (grows j))
    have lim : Tendsto (fun j => y i (a j)) l (𝓝 (y i A)) := tendsto_const_nhds.sub (tendsto_const_nhds.mul lima)
    exact ⟨ge_of_tendsto lim (ev.mono fun j h => (finite i j h).1),
      le_of_tendsto lim (ev.mono fun j h => (finite i j h).2)⟩
  have den : (0:ℚ) < A.den := by exact_mod_cast A.den_pos
  have scaled (i : ℕ) : (A.den:ℚ)*y i A =
      (((A.den:ℤ)*(f i:ℤ) - (M i:ℤ)*A.num : ℤ):ℚ) := by
    have rat : (A.num:ℚ)=A*(A.den:ℚ) := (div_eq_iff den.ne').mp A.num_div_den
    push_cast
    dsimp [y]
    rw [rat]
    ring
  have charge (i : ℕ) : 1 ≤ (A.den:ℚ)*y i A := by
    have positive : 0 < y i A := by
      have r := carry i A
      have b := (bounds (i+1)).1
      by_contra! neg
      have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (m i)) neg
      linarith
    have h := mul_pos den positive
    rw [scaled] at h ⊢
    have hi : (0:ℤ) < (A.den:ℤ)*(f i:ℤ)-(M i:ℤ)*A.num := by exact_mod_cast h
    exact_mod_cast (show (1:ℤ) ≤ _ by exact hi)
  obtain ⟨i,hi⟩ := large (2*A.den)
  have hi' : 2*(A.den:ℚ) < m i := by exact_mod_cast hi
  have e := carry i A
  have ge := mul_le_mul_of_nonneg_left (charge i) (Nat.cast_nonneg (m i) (α:=ℚ))
  have ub := mul_le_mul_of_nonneg_left (bounds (i+1)).2 den.le
  nlinarith only [hi',ge,ub,congrArg (fun t : ℚ => (A.den:ℚ)*t) e]


theorem exterior_tuple (S : Finset ℕ) (f : ℕ → ℕ) (B : ℕ) (h : S.card ≤ B) :
    ∃ x : Fin B → ℕ, (∏ i, (1+1/(x i:ℚ))) = ∏ p∈S,(1+1/(f p:ℚ)) := by
  classical
  induction B generalizing S with
  | zero =>
    have empty := card_eq_zero.mp (show S.card=0 by omega)
    exact ⟨fun _ => 0,by simp [empty]⟩
  | succ B ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨p,hp⟩ := ne
      obtain ⟨x,hx⟩ := ih (S.erase p) (by rw [card_erase_of_mem hp]; omega)
      refine ⟨Fin.cons (f p) x,?_⟩
      rw [Fin.prod_univ_succ,←mul_prod_erase S _ hp,←hx]
      simp
    · exact ⟨fun _ => 0,by simp [not_nonempty_iff_eq_empty.mp ne]⟩

theorem balance_weight {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p) = 2 := by
  have hpos := hn.2
  have hs := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hN : (∏ p ∈ n.primeFactors, (p : ℚ)^n.factorization p) = n := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hpos.ne').symm
  have hSigma : (∏ p ∈ n.primeFactors, (1 + (p : ℚ)^n.factorization p)) = 2*n := by
    exact_mod_cast hs
  calc ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ)^n.factorization p)
      = ∏ p ∈ n.primeFactors, ((1 + (p : ℚ)^n.factorization p) / (p : ℚ)^n.factorization p) := by
          apply Finset.prod_congr rfl
          intro p hp
          have hq : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
          rw [add_div, div_self (pow_pos hq _).ne', add_comm]
    _ = 2 := by
          rw [Finset.prod_div_distrib, hSigma, hN]
          have : (0 : ℚ) < n := by exact_mod_cast hpos
          field_simp

theorem many_outside (B : ℕ) (f m : ℕ → ℕ) (inc : StrictMono f)
    (prime : ∀ i, (f i).Prime) (edge : ∀ i, f (i+1)+1=m i*f i)
    (large : ∀ A, ∃ i, A < m i) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ n, Erdos1052.IsUnitaryPerfect n →
      (∀ i ≤ k, f i ∈ n.primeFactors ∧ n.factorization (f i)=1) →
      B < (n.primeFactors \ (Finset.range (k+1)).image f).card := by
  classical
  obtain ⟨K,cap⟩ := no_bounded_exterior B f m inc (fun i => (prime i).pos) edge large
  refine ⟨K,?_⟩
  intro k hk n hn mem
  by_contra! rest
  let I := (Finset.range (k+1)).image f
  let g (p : ℕ) := p^n.factorization p
  let w (p : ℕ) := 1+1/(g p:ℚ)
  have sub : I ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact (mem i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).1
  have inj : Set.InjOn f (↑(Finset.range (k+1)) : Set ℕ) := inc.injective.injOn
  obtain ⟨x,hx⟩ := exterior_tuple (n.primeFactors \ I) g B rest
  have prodI : I.prod w = ∏ j∈Finset.range (k+1),(1+1/(f j:ℚ)) := by
    rw [show I=(Finset.range (k+1)).image f from rfl, Finset.prod_image inj]
    apply Finset.prod_congr rfl
    intro j hj
    simp [w,g,(mem j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).2]
  have bal : (∏ j, (1+1/(x j:ℚ)))*(∏ j∈Finset.range (k+1),(1+1/(f j:ℚ)))=2 := by
    rw [hx,←prodI]
    change (n.primeFactors \ I).prod w * I.prod w=2
    rw [Finset.prod_sdiff sub]
    simpa [w,g] using balance_weight hn
  exact cap k hk x bal

end RayExterior

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H2_R1.H2 := RayExterior.many_outside
