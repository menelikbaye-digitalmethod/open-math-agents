import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R1

/-!
# A uniform 2-component bound for the twenty residual repeated odd primes

For the hypotheses of H2 we prove no such unitary perfect n exists. The repeated prime can have any
exponent at least two. Assume first `a = v₂(n) ≥ 18`. Graham's path argument
reduces the odd simple components to Mersenne leaves and leaves of the form
`2^k * z^j - 1`. For a simple child c ≥ 103 in our table, a parent smaller
than `100*c - 1` must be one of `2*c - 1`, `8*c - 1`, and `32*c - 1`.
Twelve rational weights exploit these sharp local bounds. We isolate the
Mersenne prime 8191 before taking the tail and enumerate the z-leaves with
j = 1 or 2 below one million. Every omitted small candidate has an explicit
proper divisor. The weighted z-leaf product, including the repeated component,
is at most 6277/6250. All three low-prime configurations now contradict the
unitary divisor-sum product. The original congruences then exclude 10 and 14.
For a = 2 the forced shifts from 3 and 5 exhaust the complete 2-adic budget,
and for a = 6 the shifts from 3, 5, 7, and 13 exhaust it. The repeated odd
prime supplies an additional even shift in both cases.

The Graham path theorem, Mersenne gap bound, small-prime uniqueness and
the 7/13 restrictions are from the merged ancestors. The leaf estimate and
low-prime configurations are due to @adammcarter in H4.R2, and @ibrahimshahid1
isolated these twenty primes for a = 2 mod 4 in #39846. This proof uses the
kernel for each finite inequality and factor witness.
-/

/- Finite rational weights for the Graham paths at a repeated odd prime. -/

namespace OMA.FiniteOddKernel

def ordinary (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
def shift (p : ℕ) : ℚ := 1+1/(p:ℚ)

def weights : List (ℕ × ℕ) := [
  (103,10109601692),
  (127,10080327611),
  (277,10037256093),
  (313,10036959346),
  (397,10026767439),
  (421,10024229180),
  (457,10022320452),
  (823,10012393983),
  (2503,10004994507),
  (4447,10003654664),
  (8863,10001150855),
  (8893,10001405640)]

def weightKeys : Finset ℕ := (weights.map Prod.fst).toFinset
def weightNum (p : ℕ) : ℕ := (weights.lookup p).getD (p+1)
def weightDen (p : ℕ) : ℕ := if (weights.lookup p).isSome then 10000000000 else p-1
def high (p : ℕ) : ℚ := (weightNum p : ℚ) / weightDen p

def factorWitness (p : ℕ) : ℕ := (([(205,5), (253,11), (553,7), (625,5), (793,13), (841,29), (913,11), (1015,5), (1645,5), (2215,5), (3175,5), (3367,7), (3655,5), (4063,17), (5005,5), (6583,29), (13471,19), (14623,7), (17725,5), (17785,5), (26335,5), (70903,7), (283615,5)] : List (ℕ×ℕ)).lookup p).getD 1

def rowCheck (c : ℕ) : Prop := 103≤c ∧ c%3=1 ∧
    (c+1)*weightDen c ≤ c*weightNum c ∧ weightNum c*(c-1) ≤ (c+1)*weightDen c ∧
    (c+1)*(100*c-1+1)*weightDen c ≤ c*(100*c-1-1)*weightNum c ∧
    ∀ k∈({2,8,32} : Finset ℕ),
      (c+1)*weightNum (k*c-1)*weightDen c ≤ c*weightDen (k*c-1)*weightNum c ∨
      let d := factorWitness (k*c-1); 1<d ∧ d<k*c-1 ∧ d∣k*c-1

instance (c : ℕ) : Decidable (rowCheck c) := by unfold rowCheck; infer_instance

private theorem row_103 : rowCheck 103 := by decide +kernel
private theorem row_127 : rowCheck 127 := by decide +kernel
private theorem row_277 : rowCheck 277 := by decide +kernel
private theorem row_313 : rowCheck 313 := by decide +kernel
private theorem row_397 : rowCheck 397 := by decide +kernel
private theorem row_421 : rowCheck 421 := by decide +kernel
private theorem row_457 : rowCheck 457 := by decide +kernel
private theorem row_823 : rowCheck 823 := by decide +kernel
private theorem row_2503 : rowCheck 2503 := by decide +kernel
private theorem row_4447 : rowCheck 4447 := by decide +kernel
private theorem row_8863 : rowCheck 8863 := by decide +kernel
private theorem row_8893 : rowCheck 8893 := by decide +kernel

theorem table_arithmetic (c : ℕ) (hc : c∈weightKeys) : rowCheck c := by
  have hl : c ∈ weights.map Prod.fst := List.mem_toFinset.mp hc
  simp only [weights,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_103
  · exact row_127
  · exact row_277
  · exact row_313
  · exact row_397
  · exact row_421
  · exact row_457
  · exact row_823
  · exact row_2503
  · exact row_4447
  · exact row_8863
  · exact row_8893


theorem small_cofactors (t : ℕ) (ht : t∈Finset.range 100) (_ : 2∣t) (tm : t%3=2)
    (hh : ∀ r∈Finset.range 100, r.Prime → r≠2 → ¬r∣t) : t∈({2,8,32} : Finset ℕ) := by
  have tl := Finset.mem_range.mp ht
  have t0 : 0<t := by omega
  obtain ⟨k,hk⟩ : ∃ k : ℕ, t=2^k := ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd t0.ne' (by
    intro d hd dv
    by_contra nd
    exact hh d (Finset.mem_range.mpr ((Nat.le_of_dvd t0 dv).trans_lt tl)) hd nd dv)⟩
  have kl : k<7 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  subst t
  interval_cases k <;> first | decide | norm_num at tm

end OMA.FiniteOddKernel

/- The finite weights control all edges of the simple-prime graph with large child. -/

namespace OMA.FiniteOddKernel

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main

theorem weightDen_pos {p : ℕ} (hp : 2≤p) : 0<weightDen p := by
  unfold weightDen
  split <;> omega

theorem high_default {p : ℕ} (hp : 2≤p) (notKey : p∉weightKeys) : high p=ordinary p := by
  have hl : weights.lookup p=none := List.lookup_eq_none_iff.mpr (by
    intro a ha
    apply bne_iff_ne.mpr
    intro h
    exact notKey (by simpa only [weightKeys,List.mem_toFinset,h] using List.mem_map_of_mem (f:=Prod.fst) ha))
  simp [high,ordinary,weightNum,weightDen,hl,Nat.cast_sub (by omega : 1≤p)]

theorem shift_ratio {p : ℕ} (hp : 0<p) : shift p=((p+1:ℕ):ℚ)/p := by
  have hn : (p:ℚ)≠0 := by positivity
  simp only [shift,Nat.cast_add,Nat.cast_one]
  field_simp

theorem ordinary_ratio {p : ℕ} (hp : 2≤p) : ordinary p=((p+1:ℕ):ℚ)/(p-1:ℕ) := by
  simp [ordinary,Nat.cast_sub (by omega : 1≤p)]

private theorem frac_le {a b c d : ℕ} (hb : 0<b) (hd : 0<d) (h : a*d≤c*b) :
    (a:ℚ)/b≤(c:ℚ)/d := by
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by exact_mod_cast h)

private theorem frac_prod_le {a b c d e f : ℕ} (hb : 0<b) (hd : 0<d) (hf : 0<f)
    (h : a*c*f≤b*d*e) : (a:ℚ)/b*((c:ℚ)/d)≤(e:ℚ)/f := by
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [mul_comm (e:ℚ)]
  exact_mod_cast h

theorem table_checks (c : ℕ) (hc : c∈weightKeys) : 103≤c ∧ c%3=1 ∧ shift c≤high c ∧ high c≤ordinary c ∧
    shift c*ordinary (100*c-1)≤high c ∧
    ∀ k∈({2,8,32} : Finset ℕ), (k*c-1).Prime → shift c*high (k*c-1)≤high c := by
  obtain ⟨cl,cm,lo,hi,ha,hk⟩ := table_arithmetic c hc
  have pos := weightDen_pos (by omega : 2≤c)
  rw [shift_ratio (by omega),ordinary_ratio (by omega),ordinary_ratio (by omega : 2≤100*c-1)]
  refine ⟨cl,cm,frac_le (by omega) pos (by simpa only [Nat.mul_comm (weightNum c) c] using lo),
    frac_le pos (by omega) hi,frac_prod_le (by omega) (by omega) pos ha,?_⟩
  intro k km pp
  apply frac_prod_le (by omega) (weightDen_pos pp.two_le) pos
  refine (hk k km).resolve_right ?_
  rintro ⟨dlo,dhi,dd⟩
  rcases (Nat.dvd_prime pp).mp dd with h|h <;> omega

theorem high_bounds {p : ℕ} (hp : 2≤p) : shift p≤high p ∧ high p≤ordinary p := by
  by_cases h : p∈weightKeys
  · exact ⟨(table_checks p h).2.2.1,(table_checks p h).2.2.2.1⟩
  · simp only [high_default hp h,le_refl,and_true]
    exact one_add_le_B hp

theorem high_parent {P : Finset ℕ} {z c p : ℕ} (hz : 100≤z)
    (hP : ∀ x∈P, x.Prime ∧ x≠2) (h3 : ∀ x∈P, 3∣x+1 → x=5)
    (hp : p∈P) (hc : c∈P) (hkey : c∈weightKeys) (hd : c∣p+1)
    (hmin : ∀ r : ℕ, r.Prime → r≠2 → r∉ ({z} : Finset ℕ) → r∣p+1 → c≤r) :
    shift c*high p≤high c := by
  obtain ⟨cl,cm,_,_,hlarge,hfinite⟩ := table_checks c hkey
  have pp := (hP p hp).1
  have cp := (hP c hc).1
  obtain ⟨t,et⟩ := hd
  have pc : c≤p+1 := Nat.le_of_dvd (Nat.succ_pos _) ⟨t,et⟩
  have p3 : ¬3∣p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp h
    omega
  have p31 : p%3=1 := by
    have p32 : ¬3∣p+1 := fun h => by have := h3 p hp h;omega
    omega
  have po := Nat.odd_iff.mp (pp.odd_of_ne_two (hP p hp).2)
  have co := Nat.odd_iff.mp (cp.odd_of_ne_two (hP c hc).2)
  have eq2 := congrArg (fun i : ℕ => i%2) et
  have eq3 := congrArg (fun i : ℕ => i%3) et
  change (p+1)%2=(c*t)%2 at eq2
  change (p+1)%3=(c*t)%3 at eq3
  rw [Nat.add_mod,Nat.mul_mod,po,co] at eq2
  rw [Nat.add_mod,Nat.mul_mod,p31,cm] at eq3
  norm_num at eq2 eq3
  have te : 2∣t := by omega
  have t3 : t%3=2 := by omega
  by_cases lt : t<100
  · have ht : t∈({2,8,32} : Finset ℕ) := small_cofactors t (Finset.mem_range.mpr lt) te t3 (by
      intro r hr pr r2 hd
      have rlo := Finset.mem_range.mp hr
      have rz : r∉({z} : Finset ℕ) := by simp only [Finset.mem_singleton];omega
      have small := hmin r pr r2 rz (et ▸ hd.trans (dvd_mul_left t c))
      omega)
    have pt : p=t*c-1 := by rw [mul_comm t];omega
    exact pt ▸ hfinite t ht (pt ▸ pp)
  · have pbound : 100*c-1≤p := by
      have v := Nat.mul_le_mul_left c (show 100≤t by omega)
      rw [Nat.mul_comm 100 c]
      omega
    exact step_ge (by omega) pbound (high_bounds pp.two_le).2 hlarge

end OMA.FiniteOddKernel

/- A refined terminal estimate for the pure powers of two in Graham's paths. -/

namespace OMA.FiniteOddKernel

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main

def mersenneRoots : Finset ℕ := {3,7,31,127,8191}

private theorem mersenne_roots {p k : ℕ} (hp : p.Prime) (hk : p+1=2^k) (hl : p<131071) :
    p∈mersenneRoots := by
  have kl : k<17 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  have pe : p=2^k-1 := by omega
  subst p
  interval_cases k <;> first | decide | norm_num at hp

theorem mersenne_refined (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q∈L, q.Prime)
    (hLm : ∀ q∈L, ∃ k, q+1=2^k) (hpos : ∀ q∈L, 0≤β q)
    (hB : ∀ q∈L, β q≤((q:ℚ)+1)/(q-1)) (h1 : ∀ q∈mersenneRoots, 1≤β q) :
    ∏ q∈L, β q ≤ (∏ q∈mersenneRoots, β q)*(131072/131068) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q<131071) β
  have low : ∏ q∈L.filter (fun q => q<131071), β q ≤ ∏ q∈mersenneRoots, β q := by
    refine Finset.prod_le_prod_of_subset_of_one_le ?_ (fun q hq => hpos q (Finset.mem_filter.mp hq).1) (fun q hq _ => h1 q hq)
    intro q hq
    obtain ⟨hq,hl⟩ := Finset.mem_filter.mp hq
    obtain ⟨k,hk⟩ := hLm q hq
    exact mersenne_roots (hLp q hq) hk hl
  have hmem {q : ℕ} (hq : q∈L.filter (fun q => ¬q<131071)) : q∈L ∧ 131071≤q := by
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hq
    exact ⟨hm,by omega⟩
  have tail := tail_bound _ (L.filter (fun q => ¬q<131071)) 131071 rfl (by decide)
    (fun _ hq => (hmem hq).2) (by
      intro q hq p hp lt
      obtain ⟨i,hi⟩ := hLm q (hmem hq).1
      obtain ⟨j,hj⟩ := hLm p (hmem hp).1
      have ltij : i<j := by
        by_contra! h
        have := Nat.pow_le_pow_right (by decide : 0<2) h
        omega
      have := Nat.pow_le_pow_right (by decide : 0<2) ltij
      rw [pow_succ] at this
      omega)
  have tail' : ∏ q∈L.filter (fun q => ¬q<131071), β q ≤ 131072/131068 := by
    refine (Finset.prod_le_prod (fun q hq => hpos q (hmem hq).1) (fun q hq => hB q (hmem hq).1)).trans (tail.trans ?_)
    norm_num
  rw [←hsplit]
  exact mul_le_mul low tail' (Finset.prod_nonneg fun q hq => hpos q (hmem hq).1)
    (Finset.prod_nonneg fun q hq => zero_le_one.trans (h1 q hq))

end OMA.FiniteOddKernel

/- An exact finite reweighting of the z-leaf estimate in the merged H4.R2 ancestor. -/

namespace OMA.FiniteOddKernel

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2 (zleaf_mass)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_nonneg)

theorem weighted_leaf_mass {z X J : ℕ} (hz : 4≤z) (hX : 4≤X) (hJ : 1≤J) (T : Finset ℕ)
    (cover : ∀ q k j : ℕ, q.Prime → 1≤k → 1≤j → j<J → q<X → q+1=2^k*z^j → q∈T)
    (β : ℕ→ℚ) (hT : ∀ q∈T, 2≤q ∧ 1≤β q ∧ β q≤ordinary q) (L : Finset ℕ)
    (hL : ∀ q∈L, q.Prime ∧ ∃ k j, 1≤k ∧ 1≤j ∧ q+1=2^k*z^j)
    (hβ : ∀ q∈L, 0≤β q ∧ β q≤ordinary q) :
    ∏ q∈L, β q ≤ (∏ q∈T, β q)*((((X:ℚ)+1)/(X-3))^J*((z:ℚ)^J/((z:ℚ)^J-3))) := by
  classical
  let C := T.filter fun q => q.Prime ∧ ∃ k j : ℕ, 1≤k ∧ 1≤j ∧ q+1=2^k*z^j
  have CT : C⊆T := Finset.filter_subset _ _
  have CU : C⊆L∪C := Finset.subset_union_right
  have cform (q : ℕ) (hq : q∈C) := (Finset.mem_filter.mp hq).2
  have cap := zleaf_mass hz hX hJ C (by
    intro q k j pq hk hj jl ql eq
    exact Finset.mem_filter.mpr ⟨cover q k j pq hk hj jl ql eq,pq,k,j,hk,hj,eq⟩)
    (fun q h => (hT q (CT h)).1) (L∪C) (by
      intro q hq
      rcases Finset.mem_union.mp hq with h|h
      · exact hL q h
      · exact cform q h)
  let R := (L∪C)\C
  have ordin_pos {q : ℕ} (qh : q∈C) : 0<ordinary q :=
    lt_of_lt_of_le zero_lt_one ((hT q (CT qh)).2.1.trans (hT q (CT qh)).2.2)
  have rc : (∏ q∈R, ordinary q)*(∏ q∈C, ordinary q)=∏ q∈L∪C, ordinary q := Finset.prod_sdiff CU
  change (∏ q∈L∪C, ordinary q)≤(∏ q∈C, ordinary q)*_ at cap
  rw [←rc,mul_comm (∏ q∈C,ordinary q)] at cap
  have bound := le_of_mul_le_mul_right cap (Finset.prod_pos fun _ hq => ordin_pos hq)
  have RL : R⊆L := by
    intro q hq
    obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hq
    exact (Finset.mem_union.mp hu).resolve_right hn
  have rem := (Finset.prod_le_prod (fun q hq => (hβ q (RL hq)).1) (fun q hq => (hβ q (RL hq)).2)).trans bound
  have grow : ∏ q∈L, β q ≤ ∏ q∈L∪C, β q := Finset.prod_le_prod_of_subset_of_one_le
    Finset.subset_union_left (fun q hq => (hβ q hq).1) (fun q hu hn => (hT q (CT ((Finset.mem_union.mp hu).resolve_left hn))).2.1)
  have widen : ∏ q∈C, β q ≤ ∏ q∈T, β q := Finset.prod_le_prod_of_subset_of_one_le CT
    (fun q hq => zero_le_one.trans (hT q (CT hq)).2.1) (fun q hq _ => (hT q hq).2.1)
  rw [←Finset.prod_sdiff CU,mul_comm] at grow
  exact grow.trans (mul_le_mul widen rem (Finset.prod_nonneg fun q hq => (hβ q (RL hq)).1)
    (Finset.prod_nonneg fun q hq => zero_le_one.trans (hT q hq).2.1))

end OMA.FiniteOddKernel

/- Kernel-replayable tables of the possible z-leaves below one million. -/

namespace OMA.FiniteOddKernel

def allowed : Finset ℕ := {131,137,139,157,173,197,199,211,227,229,263,271,307,331,337,367,379,439,499,619}
def leafData : List (ℕ × List ℕ × List ℕ) := [
  (131, [523], [3,1,3,5,3,83,3,5,3,53,3,5,1,7,3,23,3,17,1,1,1,1,1,1,1,1]),
  (137, [547,37537,150151], [3,1,3,7,3,11,3,17,3,7,3,73,1,1,3,1,3,7,1,1,1,1,1,1,1,1]),
  (139, [277,4447,17791,71167,618271], [1,3,11,3,1,3,1,3,1,3,23,3,1,17,3,7,3,1,1,1,1,1,1,1,1,1]),
  (157, [313,5023,49297], [1,3,5,3,1,3,5,3,31,3,5,3,1,1,3,31,3,7,1,1,1,1,1,1,1,1]),
  (173, [691,2767,11071,239431], [3,1,3,1,3,1,3,67,3,13,3,23,1,7,3,1,3,743,1,1,1,1,1,1,1,1]),
  (197, [787,77617], [3,1,3,23,3,7,3,29,3,61,3,7,1,1,3,7,3,1,1,1,1,1,1,1,1,1]),
  (199, [397,6367,25471,79201], [1,3,37,3,1,3,1,3,139,3,109,3,1,1,3,41,3,1,1,1,1,1,1,1,1,1]),
  (211, [421,89041], [1,3,7,3,43,3,113,3,7,3,193,3,1,1,3,7,3,1,1,1,1,1,1,1,1,1]),
  (227, [907,3631,58111,929791], [3,1,3,1,3,73,3,1,3,191,3,1,1,257,3,73,3,1,1,1,1,1,1,1,1,1]),
  (229, [457,1831,29311,419527], [1,3,1,3,17,3,1,3,13,3,59,3,1,7,3,1,3,1,1,1,1,1,1,1,1,1]),
  (263, [1051,16831,138337,553351], [3,1,3,7,3,1,3,13,3,7,3,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1]),
  (271, [541,34687,587527], [1,3,11,3,13,3,1,3,89,3,71,1,1,7,3,1,1,1,1,1,1,1,1,1,1,1]),
  (307, [613], [1,3,5,3,11,3,5,3,13,3,5,1,1,233,3,7,1,1,1,1,1,1,1,1,1,1]),
  (331, [661,2647,169471], [1,3,1,3,7,3,13,3,1,3,7,1,1,7,3,409,1,1,1,1,1,1,1,1,1,1]),
  (337, [673], [1,3,5,3,41,3,5,3,7,3,5,1,1,17,3,7,1,1,1,1,1,1,1,1,1,1]),
  (367, [733,11743,269377], [1,3,5,3,1,3,5,3,41,3,5,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1]),
  (379, [757,287281], [1,3,7,3,67,3,139,3,7,3,13,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1]),
  (439, [877,3511], [1,3,1,3,11,3,83,3,73,3,211,1,1,7,3,1,1,1,1,1,1,1,1,1,1,1]),
  (499, [997,255487], [1,3,13,3,7,3,23,3,1,3,1,1,1,7,3,1,1,1,1,1,1,1,1,1,1,1]),
  (619, [1237,4951,79231,766321], [1,3,1,3,29,3,1,3,13,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])]

def leafSet (z : ℕ) : Finset ℕ := ((leafData.lookup z).getD ([],[])).1.toFinset
def leafDiv (z j k : ℕ) : ℕ := (((leafData.lookup z).getD ([],[])).2[(j-1)*13+(k-1)]?).getD 1
def budget : ℚ := 6277/6250
def million : ℕ := 1000000
def leafTail (z : ℕ) : ℚ := (((million:ℚ)+1)/(million-3))^3*((z:ℚ)^3/((z:ℚ)^3-3))

def leafRow (z : ℕ) : Prop := 131≤z ∧ (∀ q∈leafSet z, 131≤q) ∧
    ∀ j∈({1,2} : Finset ℕ), ∀ k∈Finset.Icc 1 13,
    let q:=2^k*z^j-1; million≤q ∨ q∈leafSet z ∨
      (1<leafDiv z j k ∧ leafDiv z j k<q ∧ leafDiv z j k∣q)

instance (z : ℕ) : Decidable (leafRow z) := by unfold leafRow;infer_instance

private theorem good_131 : leafRow 131 := by decide +kernel
private theorem good_137 : leafRow 137 := by decide +kernel
private theorem good_139 : leafRow 139 := by decide +kernel
private theorem good_157 : leafRow 157 := by decide +kernel
private theorem good_173 : leafRow 173 := by decide +kernel
private theorem good_197 : leafRow 197 := by decide +kernel
private theorem good_199 : leafRow 199 := by decide +kernel
private theorem good_211 : leafRow 211 := by decide +kernel
private theorem good_227 : leafRow 227 := by decide +kernel
private theorem good_229 : leafRow 229 := by decide +kernel
private theorem good_263 : leafRow 263 := by decide +kernel
private theorem good_271 : leafRow 271 := by decide +kernel
private theorem good_307 : leafRow 307 := by decide +kernel
private theorem good_331 : leafRow 331 := by decide +kernel
private theorem good_337 : leafRow 337 := by decide +kernel
private theorem good_367 : leafRow 367 := by decide +kernel
private theorem good_379 : leafRow 379 := by decide +kernel
private theorem good_439 : leafRow 439 := by decide +kernel
private theorem good_499 : leafRow 499 := by decide +kernel
private theorem good_619 : leafRow 619 := by decide +kernel
theorem leaf_table {z : ℕ} (hz : z∈allowed) : leafRow z := by
  simp only [allowed,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact good_131
  · exact good_137
  · exact good_139
  · exact good_157
  · exact good_173
  · exact good_197
  · exact good_199
  · exact good_211
  · exact good_227
  · exact good_229
  · exact good_263
  · exact good_271
  · exact good_307
  · exact good_331
  · exact good_337
  · exact good_367
  · exact good_379
  · exact good_439
  · exact good_499
  · exact good_619

private theorem mass_131 : (1+1/(131:ℚ)^2)*(∏ q∈leafSet 131,high q)*leafTail 131≤budget := by
  rw [show leafSet 131=({523} : Finset ℕ) by decide]
  rw [Finset.prod_singleton]
  simp only [high,show weightNum 523=524 by decide,show weightDen 523=522 by decide]
  norm_num [leafTail,million,budget]

private theorem mass_137 : (1+1/(137:ℚ)^2)*(∏ q∈leafSet 137,high q)*leafTail 137≤budget := by
  rw [show leafSet 137=({547,37537,150151} : Finset ℕ) by decide]
  rw [Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_singleton]
  simp only [high,show weightNum 547=548 by decide,show weightDen 547=546 by decide,show weightNum 37537=37538 by decide,show weightDen 37537=37536 by decide,show weightNum 150151=150152 by decide,show weightDen 150151=150150 by decide]
  norm_num [leafTail,million,budget]

private theorem mass_139 : (1+1/(139:ℚ)^2)*(∏ q∈leafSet 139,high q)*leafTail 139≤budget := by
  rw [show leafSet 139=({277,4447,17791,71167,618271} : Finset ℕ) by decide]
  rw [Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_singleton]
  simp only [high,show weightNum 277=10037256093 by decide,show weightDen 277=10000000000 by decide,show weightNum 4447=10003654664 by decide,show weightDen 4447=10000000000 by decide,show weightNum 17791=17792 by decide,show weightDen 17791=17790 by decide,show weightNum 71167=71168 by decide,show weightDen 71167=71166 by decide,show weightNum 618271=618272 by decide,show weightDen 618271=618270 by decide]
  norm_num [leafTail,million,budget]

private theorem mass_157 : (1+1/(157:ℚ)^2)*(∏ q∈leafSet 157,high q)*leafTail 157≤budget := by
  rw [show leafSet 157=({313,5023,49297} : Finset ℕ) by decide]
  rw [Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_singleton]
  simp only [high,show weightNum 313=10036959346 by decide,show weightDen 313=10000000000 by decide,show weightNum 5023=5024 by decide,show weightDen 5023=5022 by decide,show weightNum 49297=49298 by decide,show weightDen 49297=49296 by decide]
  norm_num [leafTail,million,budget]

private theorem mass_173 : (1+1/(173:ℚ)^2)*(∏ q∈leafSet 173,high q)*leafTail 173≤budget := by
  rw [show leafSet 173=({691,2767,11071,239431} : Finset ℕ) by decide]
  rw [Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_singleton]
  simp only [high,show weightNum 691=692 by decide,show weightDen 691=690 by decide,show weightNum 2767=2768 by decide,show weightDen 2767=2766 by decide,show weightNum 11071=11072 by decide,show weightDen 11071=11070 by decide,show weightNum 239431=239432 by decide,show weightDen 239431=239430 by decide]
  norm_num [leafTail,million,budget]

private theorem mass_197 : (1+1/(197:ℚ)^2)*(∏ q∈leafSet 197,high q)*leafTail 197≤budget := by
  rw [show leafSet 197=({787,77617} : Finset ℕ) by decide]
  rw [Finset.prod_insert (by decide),Finset.prod_singleton]
  simp only [high,show weightNum 787=788 by decide,show weightDen 787=786 by decide,show weightNum 77617=77618 by decide,show weightDen 77617=77616 by decide]
  norm_num [leafTail,million,budget]

private theorem mass_199 : (1+1/(199:ℚ)^2)*(∏ q∈leafSet 199,high q)*leafTail 199≤budget := by
  rw [show leafSet 199=({397,6367,25471,79201} : Finset ℕ) by decide]
  rw [Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_singleton]
  simp only [high,show weightNum 397=10026767439 by decide,show weightDen 397=10000000000 by decide,show weightNum 6367=6368 by decide,show weightDen 6367=6366 by decide,show weightNum 25471=25472 by decide,show weightDen 25471=25470 by decide,show weightNum 79201=79202 by decide,show weightDen 79201=79200 by decide]
  norm_num [leafTail,million,budget]

private theorem mass_211 : (1+1/(211:ℚ)^2)*(∏ q∈leafSet 211,high q)*leafTail 211≤budget := by
  rw [show leafSet 211=({421,89041} : Finset ℕ) by decide]
  rw [Finset.prod_insert (by decide),Finset.prod_singleton]
  simp only [high,show weightNum 421=10024229180 by decide,show weightDen 421=10000000000 by decide,show weightNum 89041=89042 by decide,show weightDen 89041=89040 by decide]
  norm_num [leafTail,million,budget]

private theorem mass_227 : (1+1/(227:ℚ)^2)*(∏ q∈leafSet 227,high q)*leafTail 227≤budget := by
  rw [show leafSet 227=({907,3631,58111,929791} : Finset ℕ) by decide]
  rw [Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_singleton]
  simp only [high,show weightNum 907=908 by decide,show weightDen 907=906 by decide,show weightNum 3631=3632 by decide,show weightDen 3631=3630 by decide,show weightNum 58111=58112 by decide,show weightDen 58111=58110 by decide,show weightNum 929791=929792 by decide,show weightDen 929791=929790 by decide]
  norm_num [leafTail,million,budget]

private theorem mass_229 : (1+1/(229:ℚ)^2)*(∏ q∈leafSet 229,high q)*leafTail 229≤budget := by
  rw [show leafSet 229=({457,1831,29311,419527} : Finset ℕ) by decide]
  rw [Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_singleton]
  simp only [high,show weightNum 457=10022320452 by decide,show weightDen 457=10000000000 by decide,show weightNum 1831=1832 by decide,show weightDen 1831=1830 by decide,show weightNum 29311=29312 by decide,show weightDen 29311=29310 by decide,show weightNum 419527=419528 by decide,show weightDen 419527=419526 by decide]
  norm_num [leafTail,million,budget]

private theorem mass_263 : (1+1/(263:ℚ)^2)*(∏ q∈leafSet 263,high q)*leafTail 263≤budget := by
  rw [show leafSet 263=({1051,16831,138337,553351} : Finset ℕ) by decide]
  rw [Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_singleton]
  simp only [high,show weightNum 1051=1052 by decide,show weightDen 1051=1050 by decide,show weightNum 16831=16832 by decide,show weightDen 16831=16830 by decide,show weightNum 138337=138338 by decide,show weightDen 138337=138336 by decide,show weightNum 553351=553352 by decide,show weightDen 553351=553350 by decide]
  norm_num [leafTail,million,budget]

private theorem mass_271 : (1+1/(271:ℚ)^2)*(∏ q∈leafSet 271,high q)*leafTail 271≤budget := by
  rw [show leafSet 271=({541,34687,587527} : Finset ℕ) by decide]
  rw [Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_singleton]
  simp only [high,show weightNum 541=542 by decide,show weightDen 541=540 by decide,show weightNum 34687=34688 by decide,show weightDen 34687=34686 by decide,show weightNum 587527=587528 by decide,show weightDen 587527=587526 by decide]
  norm_num [leafTail,million,budget]

private theorem mass_307 : (1+1/(307:ℚ)^2)*(∏ q∈leafSet 307,high q)*leafTail 307≤budget := by
  rw [show leafSet 307=({613} : Finset ℕ) by decide]
  rw [Finset.prod_singleton]
  simp only [high,show weightNum 613=614 by decide,show weightDen 613=612 by decide]
  norm_num [leafTail,million,budget]

private theorem mass_331 : (1+1/(331:ℚ)^2)*(∏ q∈leafSet 331,high q)*leafTail 331≤budget := by
  rw [show leafSet 331=({661,2647,169471} : Finset ℕ) by decide]
  rw [Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_singleton]
  simp only [high,show weightNum 661=662 by decide,show weightDen 661=660 by decide,show weightNum 2647=2648 by decide,show weightDen 2647=2646 by decide,show weightNum 169471=169472 by decide,show weightDen 169471=169470 by decide]
  norm_num [leafTail,million,budget]

private theorem mass_337 : (1+1/(337:ℚ)^2)*(∏ q∈leafSet 337,high q)*leafTail 337≤budget := by
  rw [show leafSet 337=({673} : Finset ℕ) by decide]
  rw [Finset.prod_singleton]
  simp only [high,show weightNum 673=674 by decide,show weightDen 673=672 by decide]
  norm_num [leafTail,million,budget]

private theorem mass_367 : (1+1/(367:ℚ)^2)*(∏ q∈leafSet 367,high q)*leafTail 367≤budget := by
  rw [show leafSet 367=({733,11743,269377} : Finset ℕ) by decide]
  rw [Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_singleton]
  simp only [high,show weightNum 733=734 by decide,show weightDen 733=732 by decide,show weightNum 11743=11744 by decide,show weightDen 11743=11742 by decide,show weightNum 269377=269378 by decide,show weightDen 269377=269376 by decide]
  norm_num [leafTail,million,budget]

private theorem mass_379 : (1+1/(379:ℚ)^2)*(∏ q∈leafSet 379,high q)*leafTail 379≤budget := by
  rw [show leafSet 379=({757,287281} : Finset ℕ) by decide]
  rw [Finset.prod_insert (by decide),Finset.prod_singleton]
  simp only [high,show weightNum 757=758 by decide,show weightDen 757=756 by decide,show weightNum 287281=287282 by decide,show weightDen 287281=287280 by decide]
  norm_num [leafTail,million,budget]

private theorem mass_439 : (1+1/(439:ℚ)^2)*(∏ q∈leafSet 439,high q)*leafTail 439≤budget := by
  rw [show leafSet 439=({877,3511} : Finset ℕ) by decide]
  rw [Finset.prod_insert (by decide),Finset.prod_singleton]
  simp only [high,show weightNum 877=878 by decide,show weightDen 877=876 by decide,show weightNum 3511=3512 by decide,show weightDen 3511=3510 by decide]
  norm_num [leafTail,million,budget]

private theorem mass_499 : (1+1/(499:ℚ)^2)*(∏ q∈leafSet 499,high q)*leafTail 499≤budget := by
  rw [show leafSet 499=({997,255487} : Finset ℕ) by decide]
  rw [Finset.prod_insert (by decide),Finset.prod_singleton]
  simp only [high,show weightNum 997=998 by decide,show weightDen 997=996 by decide,show weightNum 255487=255488 by decide,show weightDen 255487=255486 by decide]
  norm_num [leafTail,million,budget]

private theorem mass_619 : (1+1/(619:ℚ)^2)*(∏ q∈leafSet 619,high q)*leafTail 619≤budget := by
  rw [show leafSet 619=({1237,4951,79231,766321} : Finset ℕ) by decide]
  rw [Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_singleton]
  simp only [high,show weightNum 1237=1238 by decide,show weightDen 1237=1236 by decide,show weightNum 4951=4952 by decide,show weightDen 4951=4950 by decide,show weightNum 79231=79232 by decide,show weightDen 79231=79230 by decide,show weightNum 766321=766322 by decide,show weightDen 766321=766320 by decide]
  norm_num [leafTail,million,budget]

theorem terminal_mass {z : ℕ} (hz : z∈allowed) : (1+1/(z:ℚ)^2)*(∏ q∈leafSet z,high q)*leafTail z≤budget := by
  simp only [allowed,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mass_131
  · exact mass_137
  · exact mass_139
  · exact mass_157
  · exact mass_173
  · exact mass_197
  · exact mass_199
  · exact mass_211
  · exact mass_227
  · exact mass_229
  · exact mass_263
  · exact mass_271
  · exact mass_307
  · exact mass_331
  · exact mass_337
  · exact mass_367
  · exact mass_379
  · exact mass_439
  · exact mass_499
  · exact mass_619

theorem terminal_cover {z : ℕ} (hz : z∈allowed) {q k j : ℕ} (pq : q.Prime)
    (hk : 1≤k) (hj : 1≤j) (hj3 : j<3) (ql : q < million) (eq : q+1=2^k*z^j) : q∈leafSet z := by
  obtain ⟨zl,_,rows⟩ := leaf_table hz
  have jmem : j∈({1,2} : Finset ℕ) := by simp only [Finset.mem_insert,Finset.mem_singleton];omega
  have kmax : k≤13 := by
    by_contra! h
    have h2 := Nat.pow_le_pow_right (by decide : 0<2) h
    have hzj : z≤z^j := by simpa using Nat.pow_le_pow_right (by omega : 0<z) hj
    have bound := Nat.mul_le_mul h2 (zl.trans hzj)
    change q<1000000 at ql
    omega
  have entry := rows j jmem k (Finset.mem_Icc.mpr ⟨hk,kmax⟩)
  have val : 2^k*z^j-1=q := by omega
  change million≤2^k*z^j-1 ∨ 2^k*z^j-1∈leafSet z ∨ _ at entry
  rw [val] at entry
  rcases entry with h|h|⟨dlo,dhi,dd⟩
  · omega
  · exact h
  · rcases (Nat.dvd_prime pq).mp dd with e|e <;> omega

end OMA.FiniteOddKernel

/- The three low-prime configurations used by Graham's method in H4.R2. -/

namespace OMA.FiniteOddKernel

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main

def atThirteen (s : ℕ) : ℚ := shift 13 * (if s=2 then high 103 else ordinary 1663)
def atSeven (s : ℕ) : ℚ := shift 7 * (if s=0 then ordinary 223 else atThirteen s)
def graphWeight (s p : ℕ) : ℚ := if p=3 then 8/5 else if p=5 then 6/5 else
  if p=7 then atSeven s else if p=13 then atThirteen s else if p=31 then (if s=0 then ordinary 31 else 1)
  else if p=127 ∧ s=2 then 1 else high p

theorem high103 : high 103=10109601692/10000000000 := by
  rw [high,show weightNum 103=10109601692 by decide,show weightDen 103=10000000000 by decide]
  norm_num

theorem high127 : high 127=10080327611/10000000000 := by
  rw [high,show weightNum 127=10080327611 by decide,show weightDen 127=10000000000 by decide]
  norm_num

theorem graph_high {s p : ℕ} (hp : 128≤p) : graphWeight s p=high p := by
  simp [graphWeight,show p≠3 by omega,show p≠5 by omega,show p≠7 by omega,show p≠13 by omega,
    show p≠31 by omega,show p≠127 by omega]

structure Regime (P : Finset ℕ) (s : ℕ) : Prop where
  le_two : s≤2
  missing13 : s=0 → 13∉P
  has13 : s≠0 → 13∈P
  missing103 : s=1 → 103∉P
  has103 : s=2 → 103∈P
  missing31 : s≠0 → 31∉P
  missing127 : s=2 → 127∉P

theorem choose_regime {m z K K' : ℕ} {P : Finset ℕ} (hP : ∀ p∈P, p.Prime ∧ p≠2)
    (hN : ∀ y∈({z} : Finset ℕ), y.Prime ∧ 128≤y ∧ ({z} : Finset ℕ).card+3≤y)
    (hK : ∀ c : ℕ, c.Prime → c∣K → c∈({z} : Finset ℕ)) (hKK : K≤K')
    (E : (2^m+1)*K'*(∏ p∈P,(p+1))=2^(m+1)*K*(∏ p∈P,p)) (h4 : m%4=2) : ∃ s, Regime P s := by
  obtain ⟨h5,h3,_,_⟩ := case3_pre hP hN hK E h4
  by_cases h13 : 13∈P
  · have h7 := (facts hP hK E).1 7 (by decide) (by decide) (small_notMem hN (by decide)) 13 h13 (by decide)
    have n31 : 31∉P := by
      intro h31
      have sub : ({3,5,7,13,31} : Finset ℕ)⊆P := by
        intro q hmem
        simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
        rcases hmem with rfl|rfl|rfl|rfl|rfl <;> assumption
      have h := S_abund hP (K_pos hN hK) hKK E sub
      revert h
      decide
    by_cases h103 : 103∈P
    · have n127 : 127∉P := by
        intro h127
        have sub : ({3,5,7,13,103,127} : Finset ℕ)⊆P := by
          intro q hmem
          simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
          rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
        have h := S_abund hP (K_pos hN hK) hKK E sub
        revert h
        decide
      exact ⟨2,by exact ⟨by decide,by omega,fun _ => h13,by omega,fun _ => h103,fun _ => n31,fun _ => n127⟩⟩
    · exact ⟨1,by exact ⟨by decide,by omega,fun _ => h13,fun _ => h103,by omega,fun _ => n31,by omega⟩⟩
  · exact ⟨0,by exact ⟨by decide,fun _ => h13,by simp,by omega,by omega,by simp,by omega⟩⟩

theorem graph_bounds {P : Finset ℕ} {s p : ℕ} (hR : Regime P s) (hp : p∈P) (pp : 2≤p) :
    shift p≤graphWeight s p ∧ graphWeight s p≤ordinary p := by
  have sl := hR.le_two
  by_cases h3 : p=3
  · subst p;norm_num [graphWeight,shift,ordinary]
  by_cases h5 : p=5
  · subst p;norm_num [graphWeight,shift,ordinary]
  by_cases h7 : p=7
  · subst p;interval_cases s <;> norm_num [graphWeight,atSeven,atThirteen,shift,ordinary,high103]
  by_cases h13 : p=13
  · subst p;interval_cases s <;> norm_num [graphWeight,atThirteen,shift,ordinary,high103]
  by_cases h31 : p=31
  · subst p
    have sz : s=0 := by by_contra n; exact hR.missing31 n hp
    norm_num [graphWeight,sz,shift,ordinary]
  have n127 : ¬(p=127 ∧ s=2) := by rintro ⟨rfl,h⟩;exact hR.missing127 h hp
  simp only [graphWeight,if_neg h3,if_neg h5,if_neg h7,if_neg h13,if_neg h31,if_neg n127]
  exact high_bounds pp

theorem low_mersenne (s : ℕ) (sl : s≤2) : (∀ q∈mersenneRoots, 1≤graphWeight s q) ∧
    (262145/262144:ℚ)*((∏ q∈mersenneRoots,graphWeight s q)*(131072/131068))*budget<2 := by
  have val : high 8191=ordinary 8191 := high_default (by decide) (by decide)
  constructor
  · intro q hq
    simp only [mersenneRoots,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> interval_cases s <;>
      norm_num [graphWeight,atSeven,atThirteen,high103,high127,shift,ordinary,val]
  · rw [mersenneRoots,Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_insert (by decide),
      Finset.prod_insert (by decide),Finset.prod_singleton]
    interval_cases s <;> norm_num [graphWeight,atSeven,atThirteen,high103,high127,shift,ordinary,val,budget]

end OMA.FiniteOddKernel

/- Verification of the low graph edges from the parent branch facts. -/

namespace OMA.FiniteOddKernel

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main

theorem graph_edges {m z K K' s : ℕ} {P : Finset ℕ} (hP : ∀ p∈P, p.Prime ∧ p≠2)
    (hN : ∀ y∈({z} : Finset ℕ), y.Prime ∧ 128≤y ∧ ({z} : Finset ℕ).card+3≤y)
    (hK : ∀ c : ℕ, c.Prime → c∣K → c∈({z} : Finset ℕ))
    (E : (2^m+1)*K'*(∏ p∈P,(p+1))=2^(m+1)*K*(∏ p∈P,p)) (h4 : m%4=2) (hR : Regime P s)
    (p : ℕ) (hp : p∈P) (c : ℕ) (hc : c∈P) (hd : c∣p+1)
    (hm : ∀ r : ℕ, r.Prime → r≠2 → r∉({z} : Finset ℕ) → r∣p+1 → c≤r)
    (hneq : graphWeight s c≠ordinary c) : shift c*graphWeight s p≤graphWeight s c := by
  obtain ⟨_,_,T3,T5⟩ := case3_pre hP hN hK E h4
  obtain ⟨S1,_,S2,_,_,S4b,_,_⟩ := facts hP hK E
  have val := (graph_bounds hR hp (hP p hp).1.two_le).2
  by_cases e3 : c=3
  · subst c
    obtain rfl := T3 p hp hd
    norm_num [graphWeight,shift]
  by_cases e5 : c=5
  · subst c;exact (T5 p hp hd).elim
  by_cases e7 : c=7
  · subst c
    by_cases sz : s=0
    · have miss := hR.missing13 sz
      have hge : 223≤p := R7 (hP p hp).1 hd
        (fun h => by have := hm 3 (by decide) (by decide) (small_notMem hN (by decide)) h;omega)
        (T5 p hp) (fun h => miss (S1 13 (by decide) (by decide) (small_notMem hN (by decide)) p hp h))
        (S4b 7 (by decide) (by decide) (small_notMem hN (by decide)) p hp) (fun eq => miss (eq ▸ hp))
      exact step_ge (by decide) hge val (by simp [graphWeight,atSeven,sz,shift,ordinary])
    · obtain rfl : p=13 := S2 7 (by decide) (by decide) (small_notMem hN (by decide)) p hp 13 (hR.has13 sz) hd (by decide)
      simp [graphWeight,atSeven,sz]
  by_cases e13 : c=13
  · subst c
    by_cases s0 : s=0
    · exact (hR.missing13 s0 hc).elim
    by_cases s2 : s=2
    · obtain rfl : p=103 := S2 13 (by decide) (by decide) (small_notMem hN (by decide)) p hp 103 (hR.has103 s2) hd (by decide)
      simp [graphWeight,atThirteen,s2]
    · have sl := hR.le_two
      have miss := hR.missing103 (by omega)
      have h11 : 11∉P := fun h => by have := T3 11 h (by decide);omega
      have h17 : 17∉P := fun h => by have := T3 17 h (by decide);omega
      have h43 : 43∉P := fun h => h11 (S1 11 (by decide) (by decide) (small_notMem hN (by decide)) 43 h (by decide))
      have hge : 1663≤p := R13 (hP p hp).1 hd
        (fun h => by have := hm 3 (by decide) (by decide) (small_notMem hN (by decide)) h;omega)
        (T5 p hp)
        (fun h => by have := hm 7 (by decide) (by decide) (small_notMem hN (by decide)) h;omega)
        (fun h => by have := hm 11 (by decide) (by decide) (small_notMem hN (by decide)) h;omega)
        (fun h => h17 (S1 17 (by decide) (by decide) (small_notMem hN (by decide)) p hp h))
        (fun h => h43 (S1 43 (by decide) (by decide) (small_notMem hN (by decide)) p hp h))
        (S4b 13 (by decide) (by decide) (small_notMem hN (by decide)) p hp) (fun eq => miss (eq ▸ hp))
      exact step_ge (by decide) hge val (by simp [graphWeight,atThirteen,s2,shift,ordinary])
  by_cases e31 : c=31
  · subst c
    have sz : s=0 := by by_contra n;exact hR.missing31 n hc
    exact (hneq (by simp [graphWeight,sz])).elim
  have n127 : ¬(c=127 ∧ s=2) := by rintro ⟨rfl,hs⟩;exact hR.missing127 hs hc
  have cw : graphWeight s c=high c := by simp [graphWeight,e3,e5,e7,e13,e31,n127]
  by_cases key : c∈weightKeys
  · have cl := (table_checks c key).1
    have pl := two_mul_le (hP c hc).1 (hP c hc).2 (hP p hp).1 (hP p hp).2 hd
    have zl := (hN z (by simp)).2.1
    rw [cw,graph_high (by omega)]
    exact high_parent (by omega) hP T3 hp hc key hd hm
  · exact (hneq (cw.trans (high_default (hP c hc).1.two_le key))).elim

end OMA.FiniteOddKernel

/- The bounded 2-component when the repeated odd prime is one of the twenty residual primes. -/

namespace OMA.FiniteOddKernel

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen zleaf_form filter_mem_singleton)

theorem contradict_large {m e z : ℕ} {P : Finset ℕ} (zset : z∈allowed) (zp : z.Prime)
    (el : 2≤e) (al : 18 ≤ m) (amod : m%4=2) (hP : ∀ p∈P, p.Prime ∧ p≠2)
    (E : (2^m+1)*(1+z^e)*(∏ p∈P,(p+1))=2^(m+1)*z^e*(∏ p∈P,p)) : False := by
  classical
  have rz := leaf_table zset
  have zl := rz.1
  have z2 : z≠2 := by omega
  have hN : ∀ y∈({z} : Finset ℕ), y.Prime ∧ 128≤y ∧ ({z} : Finset ℕ).card+3≤y := by
    intro y hy
    obtain rfl := Finset.mem_singleton.mp hy
    exact ⟨zp,by omega,by simp;omega⟩
  have hK : ∀ c : ℕ, c.Prime → c∣z^e → c∈({z} : Finset ℕ) := fun c pc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pc zp).mp (pc.dvd_of_dvd_pow hd))
  obtain ⟨s,reg⟩ := choose_regime hP hN hK (Nat.le_add_left _ _) E amod
  let β := graphWeight s
  have hB (q : ℕ) (hq : q∈P) : shift q≤β q ∧ β q≤ordinary q := graph_bounds reg hq (hP q hq).1.two_le
  have positive {q : ℕ} (hq : q∈P) : 0≤β q := by
    have : (0:ℚ) ≤ shift q := by unfold shift;positivity
    exact this.trans (hB q hq).1
  obtain ⟨L,LP,hLeaf,main⟩ := master_gen hP hK (pow_pos zp.pos _) E β
    (fun q hq => hB q hq) (graph_edges hP hN hK E amod reg)
  let U := L.filter (fun q => ∃ k : ℕ, q+1=2^k)
  let V := L.filter (fun q => ¬∃ k : ℕ, q+1=2^k)
  have UP : U⊆P := (Finset.filter_subset _ _).trans LP
  have VP : V⊆P := (Finset.filter_subset _ _).trans LP
  have split : (∏ q∈U,β q)*(∏ q∈V,β q)=∏ q∈L,β q := Finset.prod_filter_mul_prod_filter_not L _ β
  have sm := mersenne_refined β U (fun q hq => (hP q (UP hq)).1) (fun _ hq => (Finset.mem_filter.mp hq).2)
    (fun _ hq => positive (UP hq)) (fun q hq => (hB q (UP hq)).2) (low_mersenne s reg.le_two).1
  have inT {q : ℕ} (h : q∈leafSet z) : 131≤q := rz.2.1 q h
  have table_eq : (∏ q∈leafSet z,β q)=∏ q∈leafSet z,high q :=
    Finset.prod_congr rfl (fun q hq => graph_high ((by decide : 128≤131).trans (inT hq)))
  have zv := weighted_leaf_mass (by omega : 4≤z) (by decide : 4 ≤ million) (by decide : 1≤3) (leafSet z)
    (fun _ _ _ => terminal_cover zset) β (by
      intro q hq
      have ql := inT hq
      change 2≤q ∧ 1≤graphWeight s q ∧ graphWeight s q≤ordinary q
      rw [graph_high (by omega)]
      have hb := high_bounds (by omega : 2≤q)
      have one : (1:ℚ) ≤ shift q := le_add_of_nonneg_right (by positivity)
      exact ⟨by omega,one.trans hb.1,hb.2⟩) V (by
      intro q hq
      obtain ⟨hl,non⟩ := Finset.mem_filter.mp hq
      obtain ⟨pq,n2⟩ := hP q (LP hl)
      exact ⟨pq,zleaf_form zp z2 pq n2 (hLeaf q hl) non⟩) (fun q hq => ⟨positive (VP hq),(hB q (VP hq)).2⟩)
  rw [table_eq] at zv
  change (∏ q∈V,β q) ≤ (∏ q∈leafSet z,high q)*leafTail z at zv
  have zq : (1:ℚ)≤z := by exact_mod_cast (show 1≤z by omega)
  have powZ := pow_le_pow_right₀ zq el
  have zk : (((1+z^e:ℕ):ℚ)/(z^e:ℕ)) ≤ 1+1/(z:ℚ)^2 := by
    push_cast
    have ze : (0:ℚ)<(z:ℚ)^e := by positivity
    have zz : (0:ℚ)<(z:ℚ)^2 := by positivity
    rw [div_le_iff₀ ze]
    have rhs : 1≤1/(z:ℚ)^2*(z:ℚ)^e := by
      rw [one_div,←div_eq_inv_mul,le_div_iff₀ zz]
      simpa using powZ
    nlinarith
  have vpos : 0≤∏ q∈V,β q := Finset.prod_nonneg fun _ hq => positive (VP hq)
  have ub : (((1+z^e:ℕ):ℚ)/(z^e:ℕ))*(∏ q∈V,β q) ≤ budget := by
    have h := mul_le_mul zk zv vpos (by positivity : (0:ℚ)≤1+1/(z:ℚ)^2)
    rw [←mul_assoc] at h
    exact h.trans (terminal_mass zset)
  have base : 1+1/(2:ℚ)^m ≤ 262145/262144 := by
    have inc := one_div_le_one_div_of_le (by positivity : (0:ℚ)<2^18) (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) al)
    norm_num at inc ⊢
    linarith
  have upos : 0≤∏ q∈U,β q := Finset.prod_nonneg fun _ hq => positive (UP hq)
  have x := mul_le_mul base sm upos (by norm_num : (0:ℚ)≤262145/262144)
  have vfull : (0:ℚ)≤(((1+z^e:ℕ):ℚ)/(z^e:ℕ))*(∏ q∈V,β q) := mul_nonneg (by positivity) vpos
  have leftpos : (0:ℚ)≤(1+1/(2:ℚ)^m)*(∏ q∈U,β q) := mul_nonneg (by positivity) upos
  have finish := mul_le_mul x ub vfull (leftpos.trans x)
  rw [←split] at main
  have re : (1+1/(2:ℚ)^m)*(((1+z^e:ℕ):ℚ)/(z^e:ℕ))*((∏ q∈U,β q)*(∏ q∈V,β q)) =
      ((1+1/(2:ℚ)^m)*(∏ q∈U,β q))*((((1+z^e:ℕ):ℚ)/(z^e:ℕ))*(∏ q∈V,β q)) := by ring
  exact (not_lt_of_ge ((main.trans_eq re).trans finish)) (low_mersenne s reg.le_two).2

theorem six_bound {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z∈allowed)
    (hS : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z) (h4 : padicValNat 2 n%4=2)
    (h20 : padicValNat 2 n%20≠10) (h28 : padicValNat 2 n%28≠14) : padicValNat 2 n≤6 := by
  by_contra! hg
  have ha : 18≤padicValNat 2 n := by omega
  have n0 := h.2.ne'
  have zp := ((hS z).mpr rfl).1
  have zl := (leaf_table hz).1
  have z2 : z≠2 := by omega
  have f2 := Nat.factorization_def n Nat.prime_two
  rw [←f2] at ha h4
  have h2 : 2∣n := Nat.dvd_of_factorization_pos (by omega)
  obtain ⟨hzn,hsim⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated n0 hS
  have zpf := Nat.mem_primeFactors.mpr ⟨zp,hzn,n0⟩
  have ze := (zp.pow_dvd_iff_le_factorization n0).mp ((hS z).mpr rfl).2.2
  have simple : ∀ r∈n.primeFactors, r≠2 → r∉({z}:Finset ℕ) → n.factorization r=1 :=
    fun r hr hr2 hrz => hsim r hr hr2 (fun eq => hrz (Finset.mem_singleton.mpr eq))
  have E := kernel_balance (N:={z}) h h2 simple
  rw [filter_mem_singleton zpf z2,Finset.prod_singleton,Finset.prod_singleton] at E
  exact contradict_large hz zp ze ha h4 (fun p hp => by
    have he := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase he),Finset.ne_of_mem_erase he⟩) E

end OMA.FiniteOddKernel

/- The two low 2-components cannot occur with an additional repeated odd prime. -/

namespace OMA.FiniteOddKernel

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (filter_mem_singleton)

private theorem exhausted {m z e : ℕ} {P A : Finset ℕ} (hP : ∀ p∈P, p.Prime ∧ p≠2)
    (zp : z.Prime) (z2 : z≠2) (Ain : A⊆P) (full : 2^(m+1)∣∏ p∈A,(p+1))
    (E : (2^m+1)*(1+z^e)*(∏ p∈P,(p+1))=2^(m+1)*z^e*(∏ p∈P,p)) : False := by
  have even : 2∣1+z^e := by
    have odd := (zp.odd_of_ne_two z2).pow (n:=e)
    rw [add_comm]
    exact even_iff_two_dvd.mp odd.add_one
  have lower := full.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p => p+1) Ain)
  have dv := (mul_dvd_mul even lower).mul_left (2^m+1)
  rw [←mul_assoc,E,Nat.mul_comm 2 (2^(m+1)),Nat.mul_assoc (2^(m+1))] at dv
  have h := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<2^(m+1)) dv
  rcases Nat.prime_two.dvd_mul.mp h with dz|dp
  · exact z2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two zp).mp (Nat.prime_two.dvd_of_dvd_pow dz)).symm
  · obtain ⟨p,hp,h2p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp dp
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp h2p).symm

theorem no_unitary {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z∈allowed)
    (hS : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z) (h4 : padicValNat 2 n%4=2)
    (h20 : padicValNat 2 n%20≠10) (h28 : padicValNat 2 n%28≠14) : False := by
  have small := six_bound h hz hS h4 h20 h28
  have n0 := h.2.ne'
  have zp := ((hS z).mpr rfl).1
  have zl := (leaf_table hz).1
  have z2 : z≠2 := by omega
  have f2 := Nat.factorization_def n Nat.prime_two
  rw [←f2] at small h4
  have h2 : 2∣n := Nat.dvd_of_factorization_pos (by omega)
  obtain ⟨hzn,hsim⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated n0 hS
  have zpf := Nat.mem_primeFactors.mpr ⟨zp,hzn,n0⟩
  have simple : ∀ r∈n.primeFactors, r≠2 → r∉({z}:Finset ℕ) → n.factorization r=1 :=
    fun r hr hr2 hrz => hsim r hr hr2 (fun eq => hrz (Finset.mem_singleton.mpr eq))
  let P := (n.primeFactors.erase 2).filter (fun r => r∉({z}:Finset ℕ))
  have hP : ∀ p∈P, p.Prime ∧ p≠2 := fun p hp => by
    have he := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase he),Finset.ne_of_mem_erase he⟩
  have E := kernel_balance (N:={z}) h h2 simple
  rw [filter_mem_singleton zpf z2,Finset.prod_singleton,Finset.prod_singleton] at E
  have hK : ∀ c : ℕ, c.Prime → c∣z^(n.factorization z) → c∈({z} : Finset ℕ) := fun c pc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pc zp).mp (pc.dvd_of_dvd_pow hd))
  have hN : ∀ y∈({z} : Finset ℕ), y.Prime ∧ 128≤y ∧ ({z} : Finset ℕ).card+3≤y := by
    intro y hy
    obtain rfl := Finset.mem_singleton.mp hy
    exact ⟨zp,by omega,by simp;omega⟩
  obtain ⟨h5,h3,_,_⟩ := case3_pre hP hN hK E h4
  rcases (show n.factorization 2=2 ∨ n.factorization 2=6 by omega) with htwo|hsix
  · apply exhausted (A:=({3,5}:Finset ℕ)) hP zp z2 ?_ ?_ E
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl|hq
      · exact h3
      · exact Finset.mem_singleton.mp hq ▸ h5
    · rw [htwo];decide
  · obtain ⟨S1,S5,_,_,_,_,_,_⟩ := facts hP hK E
    have h13 : 13∈P := S5 13 (by decide) (by decide) (small_notMem hN (by decide)) (by rw [hsix];decide)
    have h7 : 7∈P := S1 7 (by decide) (by decide) (small_notMem hN (by decide)) 13 h13 (by decide)
    apply exhausted (A:=({3,5,7,13}:Finset ℕ)) hP zp z2 ?_ ?_ E
    · intro q hq
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl <;> assumption
    · rw [hsix];decide

end OMA.FiniteOddKernel

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R1.H2 := by
  exact ⟨0,fun _ h _ hz hS h4 _ h20 h28 => (OMA.FiniteOddKernel.no_unitary h hz hS h4 h20 h28).elim⟩
