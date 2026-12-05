import OMAStatements.S_oeis_a226875
import Mathlib

/-! The weak order of five letter counts in a uniform word has asymptotic probability
1/120 (Kotěšovec's conjecture, OEIS A226875). Sorting all five labels gives exact
symmetry off ties. A pair tie is a central coefficient in (X²+3X+1)^n; a binomial
expansion and Cauchy–Schwarz bound its probability by sqrt(5/(4(n+1))).
Xinjun Wang previously proved the related four-letter conjecture A092429.
https://oeis.org/A226875 · https://doi.org/10.5281/zenodo.20564977 -/

namespace FiveWords
open OMA.S_oeis_a226875 Finset Polynomial

private def charge (i j a : Fin 5) : ℕ := (if a=i then 1 else 0) + (if a=j then 0 else 1)
private theorem charge_eq {n} (i j : Fin 5) (w : Fin n → Fin 5) :
    ∑ k, charge i j (w k) = n ↔ cnt w i = cnt w j := by
  have hs : ∑ k : Fin n, ((if w k=j then 0 else 1 : ℕ) + (if w k=j then 1 else 0)) = n := by
    calc
      _ = ∑ _ : Fin n, 1 := sum_congr rfl (by intros; split <;> rfl)
      _ = _ := by simp
  simp only [sum_add_distrib, sum_boole] at hs
  simp only [charge,sum_add_distrib,sum_boole,cnt]
  simp only [Nat.cast_id] at hs ⊢
  omega

private theorem alphabet (i j : Fin 5) (hi : i≠j) :
    ∑ a : Fin 5, (X : ℕ[X])^charge i j a = (X+1)^2+X := by
  fin_cases i <;> fin_cases j <;> simp (disch := decide) [Fin.sum_univ_succ,charge] at * <;> ring

theorem exact_ties (n : ℕ) (i j : Fin 5) (h : i≠j) :
    ((univ : Finset (Fin n → Fin 5)).filter (fun w => cnt w i = cnt w j)).card =
      ∑ k ∈ range (n+1), n.choose k * Nat.centralBinom k := by
  classical
  have poly := Fintype.prod_sum (fun (_ : Fin n) (a : Fin 5) => (X : ℕ[X])^charge i j a)
  simp only [alphabet i j h,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum] at poly
  have coeff := congrArg (fun q : ℕ[X] => q.coeff n) poly
  simp only [finsetSum_coeff,coeff_X_pow] at coeff
  have hc : (∑ w : Fin n → Fin 5, if n = ∑ k, charge i j (w k) then (1:ℕ) else 0) =
      ((univ : Finset (Fin n → Fin 5)).filter (fun w => cnt w i = cnt w j)).card := by
    simp_rw [eq_comm (a:=n),charge_eq]; simp
  rw [←hc,←coeff,add_pow,finsetSum_coeff]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by simpa using hk
  rw [←pow_mul,coeff_mul_natCast,coeff_mul_X_pow',
    if_pos (Nat.sub_le ..),Nat.sub_sub_self hk',coeff_X_add_one_pow]
  simp [Nat.centralBinom,mul_comm]

end FiveWords

namespace FiveWords
open Finset

theorem central_sq (n : ℕ) : (n+1) * n.centralBinom^2 ≤ (4^n)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left (c := (n+1)^2) _ (by positivity)
    calc
      _ = (n+2) * ((n+1)*(n+1).centralBinom)^2 := by ring
      _ = (n+2)*(2*(2*n+1))^2*n.centralBinom^2 := by rw [Nat.succ_mul_centralBinom_succ]; ring
      _ ≤ (n+1)^2 * 16 * ((n+1)*n.centralBinom^2) := by
        have h : (n+2)*(2*(2*n+1))^2 ≤ (n+1)^2*16*(n+1) := by nlinarith
        simpa only [mul_assoc] using Nat.mul_le_mul_right (n.centralBinom^2) h
      _ ≤ (n+1)^2 * 16 * (4^n)^2 := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ 4]; ring

private theorem total (n : ℕ) : ∑ k ∈ range (n+1), n.choose k * 4^k = 5^n := by
  simpa [mul_comm] using (add_pow (4:ℕ) 1 n).symm

theorem tie_bound_sum (n : ℕ) :
    4*(n+1)*(∑ k ∈ range (n+1), n.choose k*k.centralBinom)^2 ≤ 5*(5^n)^2 := by
  let D := ∑ k ∈ range (n+1), n.choose k*k.centralBinom
  let f := fun k : ℕ => (n+1)*n.choose k*4^k
  let g := fun k : ℕ => (n+1).choose (k+1)*4^k
  let v := fun k : ℕ => (n+1)*(n.choose k*k.centralBinom)
  have ha (k : ℕ) : (v k)^2 ≤ f k * g k := by
    have c := Nat.add_one_mul_choose_eq n k
    calc
      _ = ((n+1)*n.choose k)*((n+1)*n.choose k)*k.centralBinom^2 := by dsimp [v]; ring
      _ = ((n+1)*n.choose k)*(n+1).choose (k+1)*((k+1)*k.centralBinom^2) := by
        conv_lhs => arg 1; arg 2; rw [c]
        ring
      _ ≤ ((n+1)*n.choose k)*(n+1).choose (k+1)*(4^k)^2 :=
        Nat.mul_le_mul_left _ (central_sq k)
      _ = _ := by dsimp [f,g]; ring
  have hh := sum_sq_le_sum_mul_sum_of_sq_le_mul (range (n+1)) (fun k _ => Nat.zero_le (f k))
      (fun k _ => Nat.zero_le (g k)) (fun k _ => ha k)
  have hv : ∑ k ∈ range (n+1), v k = (n+1)*D := by simp [v,D,mul_sum]
  have hf : ∑ k ∈ range (n+1), f k = (n+1)*5^n := by simp [f,mul_assoc,←mul_sum,total]
  have hg : 4*(∑ k ∈ range (n+1), g k) ≤ 5^(n+1) := by
    rw [←total, sum_range_succ' (fun k => (n+1).choose k * 4^k) (n+1)]
    calc
      _ = ∑ k ∈ range (n+1), (n+1).choose (k+1)*4^(k+1) := by
        rw [mul_sum]; apply sum_congr rfl; intro k _; dsimp [g]; ring
      _ ≤ _ := Nat.le_add_right _ _
  rw [hv,hf] at hh
  apply Nat.le_of_mul_le_mul_left (c:=n+1) _ (by omega)
  change (n+1)*(4*(n+1)*D^2) ≤ _
  calc
    _ = 4*((n+1)*D)^2 := by ring
    _ ≤ 4*((n+1)*5^n*(∑ k ∈ range (n+1), g k)) := Nat.mul_le_mul_left _ hh
    _ = ((n+1)*5^n)*(4*∑ k ∈ range (n+1), g k) := by ring
    _ ≤ ((n+1)*5^n)*5^(n+1) := Nat.mul_le_mul_left _ hg
    _ = _ := by rw [pow_succ 5]; ring

end FiveWords

namespace FiveWords
open OMA.S_oeis_a226875 Finset Filter Topology

theorem tie_prop_bound (n : ℕ) (i j : Fin 5) (hij : i ≠ j) :
    ((((univ : Finset (Fin n → Fin 5)).filter (fun w => cnt w i = cnt w j)).card : ℝ) /
      (5:ℝ)^n) ≤ Real.sqrt ((5/4 : ℝ) * (1/((n:ℝ)+1))) := by
  apply Real.le_sqrt_of_sq_le
  rw [exact_ties n i j hij]
  have b := tie_bound_sum n
  have b' : 4*((n:ℝ)+1) * (↑(∑ k ∈ range (n+1),n.choose k * k.centralBinom) : ℝ)^2 ≤
      5*((5:ℝ)^n)^2 := by exact_mod_cast b
  rw [div_pow,div_le_iff₀ (by positivity)]
  field_simp
  linarith

theorem tie_prop (i j : Fin 5) (hij : i ≠ j) :
    Tendsto (fun n : ℕ => (((univ : Finset (Fin n → Fin 5)).filter
      (fun w => cnt w i = cnt w j)).card : ℝ) / (5:ℝ)^n) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => by positivity) (fun n => tie_prop_bound n i j hij)
  simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    (5/4:ℝ)).sqrt

end FiveWords

namespace FiveWords
open Finset OMA.S_oeis_a226875

abbrev Perm := Equiv.Perm (Fin 5)
abbrev Word (n : ℕ) := Fin n → Fin 5

private def relabel (n : ℕ) (σ : Perm) : Word n ≃ Word n where
  toFun w := σ.symm ∘ w
  invFun w := σ ∘ w
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp

private theorem cnt_relabel {n} (σ : Perm) (w : Word n) :
    cnt (relabel n σ w) = cnt w ∘ σ := by
  funext i
  unfold cnt
  congr 1
  ext j
  simp only [mem_filter,mem_univ,true_and]
  exact σ.symm_apply_eq

noncomputable def orders {n} (w : Word n) : Finset Perm := by
  classical exact univ.filter (fun σ => Antitone (cnt w ∘ σ))

private theorem sorter {n} (w : Word n) : ∃ σ : Perm, Antitone (cnt w ∘ σ) := by
  let f : Fin 5 → ℕᵒᵈ := fun i => OrderDual.toDual (cnt w i)
  exact ⟨Tuple.sort f,Tuple.monotone_sort f⟩

theorem one_order {n} (w : Word n) : 1 ≤ (orders w).card := by
  classical
  obtain ⟨σ,h⟩ := sorter w
  exact Finset.card_pos.mpr ⟨σ,mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem unique_order {n} (w : Word n) (h : Function.Injective (cnt w)) :
    (orders w).card = 1 := by
  classical
  obtain ⟨σ,hσ⟩ := sorter w
  have eq : orders w = {σ} := by
    ext τ
    simp only [orders,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro hτ
      have e := Tuple.unique_antitone hτ hσ
      exact Equiv.ext fun i => h (congrFun e i)
    · rintro rfl; exact hσ
  simp [eq]

theorem sum_orders (n : ℕ) : ∑ w : Word n, (orders w).card = 120 * a n := by
  classical
  simp only [orders,card_filter]
  rw [sum_comm]
  have each (σ : Perm) : (∑ w : Word n, if Antitone (cnt w ∘ σ) then 1 else 0) = a n := by
    rw [a,card_filter]
    exact Fintype.sum_equiv (relabel n σ) _ _ (fun w => by simp only [cnt_relabel]; rfl)
  simp only [each,sum_const,nsmul_eq_mul,card_univ]
  rw [Fintype.card_perm,Fintype.card_fin]
  rfl

noncomputable def ties (n : ℕ) : Finset (Word n) := by
  classical exact univ.filter (fun w => ¬Function.Injective (cnt w))

theorem count_bounds (n : ℕ) :
    5^n ≤ 120*a n ∧ 120*a n ≤ 5^n + 120*(ties n).card := by
  classical
  have wt : Fintype.card (Word n) = 5^n := by simp [Word]
  have many : Fintype.card Perm = 120 := by rw [Fintype.card_perm,Fintype.card_fin]; decide
  rw [←sum_orders]
  constructor
  · have bound := sum_le_sum (s := (univ : Finset (Word n))) (fun w _ => one_order w)
    simpa [wt] using bound
  · have each (w : Word n) : (orders w).card ≤ 1+(if ¬Function.Injective (cnt w) then 120 else 0) := by
      by_cases h : Function.Injective (cnt w)
      · simp [h,unique_order _ h]
      · have le := (orders w).card_le_univ
        rw [many] at le
        simp [h]; omega
    have bound := sum_le_sum (s := (univ : Finset (Word n))) (fun w _ => each w)
    have scaled (w : Word n) : (if ¬Function.Injective (cnt w) then 120 else 0) =
        120*(if ¬Function.Injective (cnt w) then 1 else 0) := by split_ifs <;> decide
    simpa only [sum_add_distrib,scaled,←mul_sum,←card_filter,ties,sum_const,card_univ,nsmul_eq_mul,
      mul_one,wt,Nat.cast_id] using bound

end FiveWords

namespace FiveWords
open Finset OMA.S_oeis_a226875 Filter Topology
private abbrev Pair := {p : Fin 5 × Fin 5 // p.1 < p.2}

private def event (n : ℕ) (p : Pair) :=
  (univ : Finset (Word n)).filter (fun w => cnt w p.1.1 = cnt w p.1.2)

private theorem ties_le (n : ℕ) : (ties n).card ≤ ∑ p : Pair, (event n p).card := by
  classical
  apply le_trans (b := (univ.biUnion (event n)).card) _ card_biUnion_le
  apply card_le_card
  intro w hw
  have hi : ¬ Function.Injective (cnt w) := (mem_filter.mp hw).2
  have ex : ∃ i j, cnt w i = cnt w j ∧ i ≠ j := by
    by_contra! hn
    exact hi (fun i j hij => hn i j hij)
  obtain ⟨i,j,he,hd⟩ := ex
  rcases lt_or_gt_of_ne hd with h | h
  · exact mem_biUnion.mpr ⟨⟨(i,j),h⟩,mem_univ _,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  · exact mem_biUnion.mpr ⟨⟨(j,i),h⟩,mem_univ _,mem_filter.mpr ⟨mem_univ _,he.symm⟩⟩

theorem weak_order_asymptotic
    (ht : ∀ (i j : Fin 5), i ≠ j → Tendsto (fun n : ℕ =>
       (((univ : Finset (Fin n → Fin 5)).filter (fun w => cnt w i = cnt w j)).card : ℝ) /
        (5:ℝ)^n) atTop (𝓝 0)) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (5:ℝ)^n/120) := by
  classical
  have hsum : Tendsto (fun n : ℕ => ∑ p : Pair, ((event n p).card : ℝ) / (5:ℝ)^n) atTop (𝓝 0) := by
    simpa only [sum_const_zero,event] using
      (tendsto_finsetSum univ (fun (p : Pair) _ => ht p.val.1 p.val.2 p.prop.ne))
  have hties : Tendsto (fun n : ℕ => ((ties n).card : ℝ)/(5:ℝ)^n) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => by positivity) _ hsum
    intro n
    rw [← sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast ties_le n
  have hup : Tendsto (fun n : ℕ => 1+120*(((ties n).card : ℝ)/(5:ℝ)^n)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hties.const_mul 120)
  apply (Asymptotics.isEquivalent_iff_tendsto_one (Eventually.of_forall fun n => by positivity)).2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
  · intro n
    change 1 ≤ (a n : ℝ)/((5:ℝ)^n/120)
    have low : (5:ℝ)^n ≤ 120*(a n : ℝ) := by exact_mod_cast (count_bounds n).1
    apply (le_div_iff₀ (by positivity)).2
    linarith
  · intro n
    change (a n : ℝ)/((5:ℝ)^n/120) ≤ 1+120*(((ties n).card : ℝ)/(5:ℝ)^n)
    have high : 120*(a n : ℝ) ≤ (5:ℝ)^n+120*((ties n).card : ℝ) := by
      exact_mod_cast (count_bounds n).2
    field_simp
    linarith

end FiveWords

theorem OMA.solution : type_of% @OMA.S_oeis_a226875.main :=
  FiveWords.weak_order_asymptotic FiveWords.tie_prop
