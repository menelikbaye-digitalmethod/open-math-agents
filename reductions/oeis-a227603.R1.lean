import OMAStatements.S_oeis_a227603

-- Credit: @minimumnz
/-!
# Sorted paths with coordinate ceiling six
Grouping paths by the number of missing unit steps gives a two-part reduction:
the coefficient at fixed deficit and summable control of the tails.
Both are proved in writing in desk note #527072, by rectangular Schur
branching, the hook length formula and the Cauchy identity.
The Lean argument proves finiteness from the path predicate, the exact
partition by step deficit, summation of the negative binomial series and
the Stirling asymptotic of rectangular hook products in every fixed height.
-/
namespace OMA.R_oeis_a227603_R1

open OMA.S_oeis_a227603 Filter Finset
open scoped Topology
/-- At fixed step deficit, rectangular branching has a homogeneous Cauchy limit. -/
def H1 : Prop :=
  let H (n : ℕ) : ℝ := ((6*n).factorial:ℝ) * (∏ j ∈ Finset.range 6, (j.factorial:ℝ)) /
    ∏ j ∈ Finset.range 6, ((n+j).factorial:ℝ)
  let T (n m : ℕ) : ℝ := (Set.ncard {L | IsPath n L ∧ 6*n+1-L.length=m}:ℝ)/H n
  ∀ m : ℕ, Tendsto (fun n => T n m) atTop (𝓝 (((m+29).choose 29:ℝ)*(1/6:ℝ)^m))

/-- Summable domination of the path counts classified by step deficit. -/
def H2 : Prop :=
  let H (n : ℕ) : ℝ := ((6*n).factorial:ℝ) * (∏ j ∈ Finset.range 6, (j.factorial:ℝ)) /
    ∏ j ∈ Finset.range 6, ((n+j).factorial:ℝ)
  let T (n m : ℕ) : ℝ := (Set.ncard {L | IsPath n L ∧ 6*n+1-L.length=m}:ℝ)/H n
  ∃ G : ℕ → ℝ, Summable G ∧ ∀ᶠ n : ℕ in atTop, ∀ m, ‖T n m‖ ≤ G m

open Filter Finset Set
open scoped Topology

theorem path_bounds {n : ℕ} (p : Fin n → ℕ) (tail : List (Fin n → ℕ))
    (hc : (p::tail).IsChain Step) :
    tail.length ≤ ∑ i, p i ∧ ∀ q ∈ p::tail, ∀ i, q i ≤ p i := by
  induction tail generalizing p with
  | nil => simp
  | cons q t ih =>
    obtain ⟨edge, rest⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨j,hj,he⟩ := edge
    have leq (i : Fin n) : q i ≤ p i := by
      by_cases h : i = j
      · subst i; exact hj.le
      · exact (he i h).le
    have hlt : (∑ i, q i) < ∑ i, p i := Finset.sum_lt_sum (fun i _ => leq i) ⟨j,mem_univ _,hj⟩
    obtain ⟨hlen,hpoint⟩ := ih q rest
    constructor
    · simpa using Nat.succ_le_of_lt (hlen.trans_lt hlt)
    · intro x hx i
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact (hpoint x hx i).trans (leq i)

theorem path_set_finite (n : ℕ) : {L | IsPath n L}.Finite := by
  let dec : (Fin n → Fin 7) → (Fin n → ℕ) := fun v i => (v i).val
  let enc : (Fin n → ℕ) → (Fin n → Fin 7) := fun v i => ⟨min (v i) 6,by omega⟩
  apply ((List.finite_length_le (Fin n → Fin 7) (6*n+1)).image (List.map dec)).subset
  intro L hL
  obtain ⟨head,_,chain,_⟩ := hL
  cases L with
  | nil => simp at head
  | cons p t =>
    simp only [List.head?_cons, Option.some.injEq] at head
    subst p
    obtain ⟨hlen,hval⟩ := path_bounds (fun _ : Fin n => 6) t chain
    let L := (fun _ : Fin n => 6)::t
    refine ⟨L.map enc, ?_, ?_⟩
    · change (L.map enc).length ≤ _
      rw [List.length_map]
      simp [L] at *
      omega
    · rw [List.map_map, List.map_congr_left (g := id) (fun x hx => ?_)]
      · simp [L]
      · funext i
        exact min_eq_left (hval x hx i)

theorem count_by_missing_steps (n : ℕ) :
    (∑' m : ℕ, (Set.ncard {L | IsPath n L ∧ 6*n+1-L.length=m}:ℝ)) = (a n:ℝ) := by
  classical
  let S := (path_set_finite n).toFinset
  let f (L : List (Fin n → ℕ)) := 6*n+1-L.length
  have fiber (m : ℕ) : Set.ncard {L | IsPath n L ∧ f L=m} = (S.filter (fun L => f L=m)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [S]
  change (∑' m : ℕ, (Set.ncard {L | IsPath n L ∧ f L=m}:ℝ)) = _
  simp_rw [fiber]
  rw [tsum_eq_sum (s := range (6*n+2))]
  · have hcard := Finset.card_eq_sum_card_fiberwise (s:=S) (t:=range (6*n+2)) (f:=f)
        (fun L _ => mem_range.mpr (by dsimp [f]; omega))
    have ha : a n = S.card := Set.ncard_eq_toFinset_card _ (path_set_finite n)
    rw [ha]
    exact_mod_cast hcard.symm
  · intro m hm
    simp only [Finset.mem_range, not_lt] at hm
    have he : S.filter (fun L => f L=m) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro L _
      dsimp [f]
      omega
    simp [he]

set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227603.main := by
  classical
  intro localLimit tails
  let stir (n : ℕ) : ℝ := (n.factorial:ℝ)/(Real.sqrt n * ((n:ℝ)/Real.exp 1)^n)
  let hook (k n : ℕ) : ℝ :=
    ((k*n).factorial:ℝ) * (∏ j ∈ range k, (j.factorial:ℝ)) / ∏ j ∈ range k, ((n+j).factorial:ℝ)
  let U (k : ℕ) : ℝ :=
    Real.sqrt k * (∏ j ∈ range k, (j.factorial:ℝ)) / (Real.sqrt (2*Real.pi))^(k-1)

  have stir_lim : Tendsto stir atTop (𝓝 (Real.sqrt (2*Real.pi))) := by
    have ht := Stirling.tendsto_stirlingSeq_sqrt_pi.const_mul (Real.sqrt 2)
    rw [← Real.sqrt_mul (by norm_num)] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Stirling.stirlingSeq,stir,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    field_simp

  have shift_ratio (j : ℕ) : Tendsto (fun n:ℕ => (n:ℝ)^j * (n.factorial:ℝ) / ((n+j).factorial:ℝ))
      atTop (𝓝 1) := by
    induction j with
    | zero => simp [Nat.factorial_ne_zero]
    | succ j ih =>
      have h := ih.mul (tendsto_natCast_div_add_atTop (𝕜:=ℝ) ((j:ℝ)+1))
      rw [one_mul] at h
      apply h.congr
      intro n
      rw [show n+j.succ=(n+j)+1 by omega, Nat.factorial_succ]
      push_cast
      rw [pow_succ]
      have hn : ((n+j:ℕ):ℝ)+1 ≠ 0 := by positivity
      push_cast at hn
      field_simp [Nat.factorial_ne_zero]
      <;> ring

  have triangle (d : ℕ) :
      (d+1)^2-1 = d + 2*(∑ j ∈ range (d+1), j) := by
    have h := sum_range_id_mul_two (d+1)
    simp only [Nat.add_sub_cancel] at h
    have e : (d+1)^2 = (d+1)*d+d+1 := by ring
    omega

  have scaled_hook (d : ℕ) : Tendsto (fun n : ℕ =>
      hook (d+1) n * (Real.sqrt n)^((d+1)^2-1) / (d+1:ℝ)^((d+1)*n)) atTop (𝓝 (U (d+1))) := by
    let k := d+1
    have kpos : 0 < k := by dsimp [k]; omega
    have hkn : Tendsto (fun n : ℕ => k*n) atTop atTop :=
      tendsto_atTop.mpr (fun b => (eventually_ge_atTop b).mono (fun n hn =>
        hn.trans (by simpa using Nat.mul_le_mul_right n kpos)))
    have hs := (stir_lim.comp hkn).div (stir_lim.pow k) (by positivity)
    have ht := ((hs.const_mul (Real.sqrt k * (∏ j ∈ range k,(j.factorial:ℝ)))).mul
      (tendsto_finsetProd (range k) (fun j _ => shift_ratio j)))
    have hl : Real.sqrt k * (∏ j ∈ range k,(j.factorial:ℝ)) *
        (Real.sqrt (2*Real.pi) / Real.sqrt (2*Real.pi)^k) * (∏ _j ∈ range k,(1:ℝ)) = U k := by
      simp [U,k,pow_succ]
      field_simp
    rw [hl] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnP : (0:ℝ)<n := by exact_mod_cast hn
    have hkP : (0:ℝ)<k := by exact_mod_cast kpos
    have hm : ((k*n:ℕ):ℝ)/Real.exp 1 = (k:ℝ)*((n:ℝ)/Real.exp 1) := by push_cast; ring
    have hp : (((k*n:ℕ):ℝ)/Real.exp 1)^(k*n) = (k:ℝ)^(k*n)*(((n:ℝ)/Real.exp 1)^n)^k := by
      rw [hm, mul_pow, ← pow_mul]
      rw [Nat.mul_comm n k]
    have hex : (Real.sqrt n)^((d+1)^2-1) = (Real.sqrt n)^d * ∏ j ∈ range k, (n:ℝ)^j := by
      rw [triangle, pow_add, pow_mul, Real.sq_sqrt hnP.le, ← Finset.prod_pow_eq_pow_sum]
    rw [show (d:ℝ)+1 = (k:ℝ) from by simp [k]]
    change Real.sqrt k * (∏ j ∈ range k,(j.factorial:ℝ)) * (stir (k*n)/(stir n)^k) *
      (∏ j ∈ range k, ((n:ℝ)^j*(n.factorial:ℝ)/((n+j).factorial:ℝ))) =
      hook k n * (Real.sqrt n)^((d+1)^2-1) / (k:ℝ)^(k*n)
    rw [hex]
    simp only [stir,hook,hp,Nat.cast_mul,Real.sqrt_mul hkP.le,Finset.prod_div_distrib,
      Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,mul_pow,div_pow]
    have he : (Real.sqrt n)^k = (Real.sqrt n)^d * Real.sqrt n := pow_succ _ _
    rw [he]
    field_simp
    <;> ring
  let H (n : ℕ) : ℝ := ((6*n).factorial:ℝ) * (∏ j ∈ Finset.range 6, (j.factorial:ℝ)) /
    ∏ j ∈ Finset.range 6, ((n+j).factorial:ℝ)
  let T (n m : ℕ) : ℝ := (Set.ncard {L | IsPath n L ∧ 6*n+1-L.length=m}:ℝ)/H n
  obtain ⟨G,hG,major⟩ := tails
  have ht := tendsto_tsum_of_dominated_convergence (f := T) hG localLimit major
  have hs := tsum_choose_mul_geometric_of_norm_lt_one 29 (by norm_num : ‖(1/6:ℝ)‖ < 1)
  rw [hs] at ht
  have ratio : Tendsto (fun n : ℕ => (a n:ℝ) / H n) atTop (𝓝 ((6/5:ℝ)^30)) := by
    convert ht using 1
    · funext n
      simp only [T, tsum_div_const, count_by_missing_steps]
    · norm_num
  have href := scaled_hook 5
  have combined := ratio.mul href
  have hH (n : ℕ) : 0 < H n := by
    dsimp [H]
    positivity
  have cs : U 6 = Real.sqrt 6 * 34560 / (Real.sqrt (2*Real.pi))^5 := by
    norm_num [U, Finset.prod_range_succ, Nat.factorial]
  have posU : 0 < U 6 := by rw [cs]; positivity
  have target (n : ℕ) (hn : 0<n) :
      2^(5/2:ℝ) * 6^(6*(n:ℝ)+67/2) /
        (5^29 * Real.pi^(5/2:ℝ) * (n:ℝ)^(35/2:ℝ)) =
      ((6/5:ℝ)^30*U 6) * (6:ℝ)^(6*n) / (Real.sqrt n)^35 := by
    rw [Real.rpow_add (by norm_num : (0:ℝ)<6), ← Nat.cast_ofNat (R:=ℝ) (n:=6),
      ← Nat.cast_mul, Real.rpow_natCast]
    have ns : (n:ℝ)^(35/2:ℝ) = (Real.sqrt n)^35 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
      norm_num
    rw [ns]
    have cc : (2:ℝ)^(5/2:ℝ) * 6^(67/2:ℝ)/(5^29 * Real.pi^(5/2:ℝ)) = (6/5:ℝ)^30*U 6 := by
      rw [cs]
      have rr (x:ℝ) (hx : 0≤x) (m:ℕ) : x^((m:ℝ)/2) = (Real.sqrt x)^m := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx]
        congr 1
        ring
      rw [show (5/2:ℝ)=(5:ℕ)/2 by norm_num, rr 2 (by norm_num) 5,
        show (67/2:ℝ)=(67:ℕ)/2 by norm_num, rr 6 (by norm_num) 67,
        rr Real.pi Real.pi_pos.le 5, Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
      have hp2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
      have hp6 := Real.sq_sqrt (by norm_num : (0:ℝ)≤6)
      have hpπ := Real.sq_sqrt Real.pi_pos.le
      field_simp
      ring_nf
      rw [show Real.sqrt 2 ^ 10 = (2:ℝ)^5 by rw [show 10=2*5 by decide,pow_mul,hp2],
        show Real.sqrt 6 ^ 66 = (6:ℝ)^33 by rw [show 66=2*33 by decide,pow_mul,hp6]]
      norm_num
    linear_combination (norm := ring_nf) (6:ℝ)^(6*n)/(Real.sqrt n)^35 * cc
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hc : (6/5:ℝ)^30 * U 6 ≠ 0 := by positivity
  have ht' := combined.div_const ((6/5:ℝ)^30*U 6)
  change Tendsto _ atTop (𝓝 (((6/5:ℝ)^30*U 6)/((6/5:ℝ)^30*U 6))) at ht'
  rw [div_self hc] at ht'
  apply ht'.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  calc
    _ = (a n:ℝ) / (((6/5:ℝ)^30*U 6) * (6:ℝ)^(6*n) / (Real.sqrt n)^35) := by
      rw [show ((5:ℕ):ℝ)+1=6 by norm_num]
      change (↑(a n)/H n * (H n * (Real.sqrt n)^35 / (6:ℝ)^(6*n))) / _ = _
      field_simp [(hH n).ne',hc]
      <;> ring
    _ = _ := congrArg (fun x : ℝ => (a n:ℝ)/x) (target n hn).symm

end OMA.R_oeis_a227603_R1
