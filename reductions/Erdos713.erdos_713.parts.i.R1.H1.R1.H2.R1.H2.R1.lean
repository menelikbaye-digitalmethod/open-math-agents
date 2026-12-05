import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1

/-!
A reduction of the girth-six case of Erdős Problem 713(i).

The parent provides Wenger's construction on two copies of the third Cartesian
power of a finite field. Interpolation using Bertrand's postulate gives an
explicit lower bound at every host order from 16 onwards. Choosing primes p(k) at most k with p(k)/k tending to one
improves the coefficient in the asymptotic lower bound.

It suffices to study host orders of the form 2 * k^3. A general sampling
lemma proves that normalized limits along a sequence whose successive terms
have ratio tending to one extend to all orders. The two remaining questions
concern the hexagon itself and its proper supergraphs. In the latter case
we prove that at least eight vertices and nine edges are necessary. Three
internally disjoint paths of length three show that both bounds are attained.

References: R. Wenger, Extremal graphs with no C4's, C6's, or C10's,
J. Combin. Theory Ser. B 52 (1991), 113-116. Z. Füredi, A. Naor and
J. Verstraëte, On the Turán number for the hexagon, Adv. Math. 203 (2006),
476-496.
-/

-- Credit: @MacChan1203

section

open SimpleGraph Filter
open scoped Classical Topology

namespace E713WengerInterpolation

private theorem cube_bracket (n : ℕ) :
    ∃ k : ℕ, 2 * k ^ 3 ≤ n ∧ n < 2 * (k + 1) ^ 3 := by
  have ex : ∃ k : ℕ, n < 2 * (k + 1) ^ 3 := by
    refine ⟨n, ?_⟩
    nlinarith [Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 2)]
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  cases h : Nat.find ex with
  | zero => simp
  | succ j =>
      have hj : j < Nat.find ex := by omega
      exact le_of_not_gt (Nat.find_min ex hj)

/-- Wenger's prime-order lower bound interpolated to every sufficiently large order. -/
theorem lower (f : ℕ → ℕ) (mono : Monotone f)
    (subseq : ∀ p : ℕ, p.Prime → p ^ 4 ≤ f (2 * p ^ 3))
    (p : ℕ → ℕ) (prime : ∀ᶠ k : ℕ in atTop, (p k).Prime ∧ p k ≤ k)
    (dense : Tendsto (fun k : ℕ => (p k : ℝ) / k) atTop (𝓝 1))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1 - ε) * ((n : ℝ) / 2) ^ (4 / 3 : ℝ) ≤ (f n : ℝ) := by
  choose k hle hlt using cube_bracket
  have kt : Tendsto k atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (2 * (b + 1) ^ 3)] with n hn
    by_contra! hb
    have hr := Nat.pow_le_pow_left (by omega : k n + 1 ≤ b + 1) 3
    have hn' := hlt n
    omega
  have sr : Tendsto (fun n => (k n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp kt)
  have inv : Tendsto (fun n => ((k n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp sr
  have near : Tendsto (fun n => (p (k n) : ℝ) / ((k n : ℝ) + 1)) atTop (𝓝 1) := by
    have prod := (dense.comp kt).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub inv)
    simp only [sub_zero, mul_one] at prod
    apply prod.congr'
    filter_upwards [kt.eventually (eventually_ge_atTop (1 : ℕ))] with n hn
    have pk : (k n : ℝ) ≠ 0 := by exact_mod_cast (show k n ≠ 0 by omega)
    have ps : (k n : ℝ) + 1 ≠ 0 := by positivity
    change ((p (k n) : ℝ) / (k n : ℝ)) * (1 - ((k n : ℝ) + 1)⁻¹) = _
    field_simp [pk, ps]
    ring
  have four : Tendsto (fun n => ((p (k n) : ℝ) / ((k n : ℝ) + 1)) ^ 4) atTop (𝓝 1) := by
    simpa using near.pow 4
  by_cases he1 : 1 ≤ ε
  · filter_upwards with n
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)).trans
      (Nat.cast_nonneg _)
  have coeff : 0 ≤ 1 - ε := by linarith
  filter_upwards [kt.eventually prime,
    four.eventually (eventually_ge_nhds (show 1 - ε < 1 by linarith))] with n hp hn
  have sz : 2 * p (k n) ^ 3 ≤ n :=
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hp.2 3)).trans (hle n)
  have edge : (p (k n) : ℝ) ^ 4 ≤ (f n : ℝ) := by
    exact_mod_cast (subseq _ hp.1).trans (mono sz)
  have hn' : (n : ℝ) < 2 * ((k n : ℝ) + 1) ^ 3 := by exact_mod_cast hlt n
  have base : (n : ℝ) / 2 ≤ ((k n : ℝ) + 1) ^ 3 := by linarith
  have scale : ((n : ℝ) / 2) ^ (4/3 : ℝ) ≤ ((k n : ℝ) + 1) ^ 4 := by
    calc
      _ ≤ (((k n : ℝ) + 1) ^ (3 : ℕ)) ^ (4/3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) base (by norm_num)
      _ = ((k n : ℝ) + 1) ^ 4 := by
        rw [← Real.rpow_natCast ((k n : ℝ) + 1) 3, ← Real.rpow_mul (by positivity)]
        norm_num
  have pp : 0 < ((k n : ℝ) + 1) ^ 4 := by positivity
  change 1 - ε ≤ ((p (k n) : ℝ) / ((k n : ℝ) + 1)) ^ 4 at hn
  rw [div_pow] at hn
  exact ((mul_le_mul_of_nonneg_left scale coeff).trans ((le_div_iff₀ pp).mp hn)).trans edge

/-- The finite-order estimate obtained from Bertrand's postulate alone. -/
theorem lower_bertrand (f : ℕ → ℕ) (mono : Monotone f)
    (subseq : ∀ p : ℕ, p.Prime → p ^ 4 ≤ f (2 * p ^ 3))
    (n : ℕ) (hn : 16 ≤ n) : n ^ 4 ≤ 16 ^ 4 * (f n) ^ 3 := by
  obtain ⟨k, hlo, hhi⟩ := cube_bracket n
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> norm_num at hhi <;> omega
  obtain ⟨p, hp, ha, hb⟩ := Nat.exists_prime_lt_and_le_two_mul (k / 2) (by omega)
  have le : p ≤ k := by omega
  have lt : k + 1 ≤ 2 * p := by omega
  have sub := (subseq p hp).trans (mono ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left le 3)).trans hlo))
  have cap : n ≤ 16 * p ^ 3 := by
    have h := Nat.pow_le_pow_left lt 3
    nlinarith
  calc
    n ^ 4 ≤ (16 * p ^ 3) ^ 4 := Nat.pow_le_pow_left cap 4
    _ = 16 ^ 4 * (p ^ 4) ^ 3 := by ring
    _ ≤ 16 ^ 4 * (f n) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sub 3)

theorem extremal_mono {V : Type*} (J : SimpleGraph V) (active : ∀ v, ¬ J.IsIsolated v) :
    Monotone (fun n => extremalNumber n J) := by
  classical
  intro m n hmn
  rw [← Fintype.card_fin m, extremalNumber_le_iff (V := Fin m)]
  intro X _ free
  have h := E713Amplify.padding J active X free n (by simpa only [Fintype.card_fin] using hmn)
  convert! h

private theorem six_mono : Monotone (fun n => extremalNumber n (cycleGraph 6)) := by
  classical
  apply extremal_mono
  intro v
  apply exists_adj_iff_not_isIsolated.mp
  exact (by decide : ∀ x : Fin 6, ∃ y, (cycleGraph 6).Adj x y) v

/-- A uniform integer lower bound for every forbidden graph containing a six-cycle. -/
theorem graph_lower_bertrand {V : Type*} (J : SimpleGraph V) (hex : cycleGraph 6 ⊑ J)
    (n : ℕ) (hn : 16 ≤ n) : n ^ 4 ≤ 16 ^ 4 * (extremalNumber n J) ^ 3 := by
  have hs := lower_bertrand _ six_mono
    (fun _ hp => OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1.cycle_six_extremal_subseq hp) n hn
  exact hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hex.extremalNumber_le 3))

/-- The asymptotic lower estimate for every forbidden graph containing a six-cycle. -/
theorem graph_lower {V : Type*} (J : SimpleGraph V) (hex : cycleGraph 6 ⊑ J)
    (p : ℕ → ℕ) (prime : ∀ᶠ k : ℕ in atTop, (p k).Prime ∧ p k ≤ k)
    (dense : Tendsto (fun k : ℕ => (p k : ℝ) / k) atTop (𝓝 1))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1 - ε) * ((n : ℝ) / 2) ^ (4 / 3 : ℝ) ≤ (extremalNumber n J : ℝ) := by
  have hs := lower _ six_mono
    (fun _ hp => OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1.cycle_six_extremal_subseq hp)
    p prime dense ε he
  filter_upwards [hs] with n hn
  exact hn.trans (by exact_mod_cast (hex.extremalNumber_le (n := n)))

end E713WengerInterpolation

end

section

open Filter
open scoped Topology

namespace E713GirthSixSampling

theorem dense_sampling (u f : ℕ → ℕ) (inc : StrictMono u) (mono : Monotone f)
    (a c : ℝ) (ha : 0 ≤ a)
    (gap : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 1))
    (sample : Tendsto (fun k => (f (u k) : ℝ) / (u k : ℝ) ^ a) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ) ^ a) atTop (𝓝 c) := by
  let k (n : ℕ) := Nat.findGreatest (fun j => u j ≤ n) n
  have kt : Tendsto k atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (u b)] with n hn
    exact Nat.le_findGreatest ((inc.id_le b).trans hn) hn
  have ks : Tendsto (fun n => k n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ (k n)) kt
  have upper (n : ℕ) : n < u (k n + 1) := by
    by_contra! hn
    have h : k n + 1 ≤ k n := Nat.le_findGreatest ((inc.id_le _).trans hn) hn
    omega
  have lower (n : ℕ) (hn : u 0 ≤ n) : u (k n) ≤ n :=
    Nat.findGreatest_spec (P := fun j => u j ≤ n) (Nat.zero_le n) hn
  have powered : Tendsto (fun n : ℕ => ((u (k n + 1) : ℝ) / u (k n)) ^ a) atTop (𝓝 1) := by
    simpa only [Real.one_rpow, Function.comp_def] using (gap.comp kt).rpow_const (p := a) (Or.inl one_ne_zero)
  have nz : ∀ᶠ n in atTop, 0 < u (k n) := by
    filter_upwards [kt.eventually (eventually_ge_atTop (1 : ℕ))] with n hn
    exact lt_of_lt_of_le (by omega : 0 < k n) (inc.id_le _)
  have left : Tendsto (fun n : ℕ => (f (u (k n)) : ℝ) / (u (k n + 1) : ℝ) ^ a) atTop (𝓝 c) := by
    have t := (sample.comp kt).div powered one_ne_zero
    rw [div_one] at t
    apply t.congr'
    filter_upwards [nz] with n hpos
    have hU : (0 : ℝ) < u (k n) := by exact_mod_cast hpos
    change (f (u (k n)) : ℝ) / (u (k n) : ℝ) ^ a / (((u (k n + 1) : ℝ) / u (k n)) ^ a) = _
    rw [Real.div_rpow (by positivity) (by positivity), div_div_eq_mul_div, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hU a).ne']
  have right : Tendsto (fun n : ℕ => (f (u (k n + 1)) : ℝ) / (u (k n) : ℝ) ^ a) atTop (𝓝 c) := by
    have t := (sample.comp ks).mul powered
    rw [mul_one] at t
    apply t.congr'
    filter_upwards [nz] with n hpos
    have hV : (0 : ℝ) < u (k n + 1) := by exact_mod_cast hpos.trans (inc (Nat.lt_succ_self _))
    change (f (u (k n + 1)) : ℝ) / (u (k n + 1) : ℝ) ^ a *
      (((u (k n + 1) : ℝ) / u (k n)) ^ a) = _
    rw [Real.div_rpow (by positivity) (by positivity), ← mul_div_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hV a).ne']
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' left right
  · filter_upwards [eventually_ge_atTop (u 0), nz] with n hn hpos
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hpos.trans_le (lower n hn)
    apply div_le_div₀ (by positivity) (Nat.cast_le.mpr (mono (lower n hn))) (Real.rpow_pos_of_pos hn' _)
    exact Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (upper n).le) ha
  · filter_upwards [eventually_ge_atTop (u 0), nz] with n hn hpos
    have hu' : 0 < (u (k n) : ℝ) := by exact_mod_cast hpos
    apply div_le_div₀ (by positivity) (Nat.cast_le.mpr (mono (upper n).le)) (Real.rpow_pos_of_pos hu' _)
    exact Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (lower n hn)) ha

theorem cube_sampling (f : ℕ → ℕ) (mono : Monotone f) (a c : ℝ) (ha : 0 ≤ a)
    (sample : Tendsto (fun k : ℕ => (f (2 * k ^ 3) : ℝ) / ((2 * k ^ 3 : ℕ) : ℝ) ^ a)
      atTop (𝓝 c)) : Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ) ^ a) atTop (𝓝 c) := by
  apply dense_sampling (fun k : ℕ => 2 * k ^ 3) f ?_ mono a c ha ?_ sample
  · intro i j hij
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hij (by decide : 3 ≠ 0)) (by decide)
  · have inv : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have t := ((tendsto_const_nhds (x := (1 : ℝ))).add inv).pow 3
    rw [add_zero, one_pow] at t
    apply t.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hpos : 0 < (k : ℝ) := by exact_mod_cast hk
    change (1 + (k : ℝ)⁻¹) ^ 3 = _
    push_cast
    field_simp

end E713GirthSixSampling

end

section

open SimpleGraph
open scoped Classical
open OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1

namespace E713HexagonOrder

private theorem short_paths (i j : Fin 6) :
    i = j ∨ (cycleGraph 6).Adj i j ∨
    (∃ a, (cycleGraph 6).Adj i a ∧ (cycleGraph 6).Adj a j) ∨
    (∃ a b, i ≠ b ∧ a ≠ j ∧ (cycleGraph 6).Adj i a ∧
      (cycleGraph 6).Adj a b ∧ (cycleGraph 6).Adj b j) := by
  revert i j
  decide

/-- A bipartite quadrilateral-free graph of minimum degree two containing a
proper hexagon has at least eight vertices. -/
theorem eight_vertices {r : ℕ} (J : SimpleGraph (Fin r)) (bip : J.IsBipartite)
    (minDegree : ∀ v, 2 ≤ J.degree v)
    (free : ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ J)
    (hex : cycleGraph 6 ⊑ J) (proper : ¬ Nonempty (J ≃g cycleGraph 6)) : 8 ≤ r := by
  classical
  obtain ⟨f⟩ := hex
  obtain ⟨c⟩ := bip
  have edge {i j : Fin 6} (h : (cycleGraph 6).Adj i j) : J.Adj (f i) (f j) :=
    f.toHom.map_rel' h
  have two {u v w} (hu : J.Adj u v) (hw : J.Adj v w) : c u = c w :=
    fin2_eq_of_ne_ne (c.valid hu) (c.valid hw).symm
  have reflect {i j : Fin 6} (h : J.Adj (f i) (f j)) : (cycleGraph 6).Adj i j := by
    rcases short_paths i j with eq | adj | ⟨a,ia,aj⟩ | ⟨a,b,ib,aj,ia,ab,bj⟩
    · exact (h.ne (congrArg f eq)).elim
    · exact adj
    · exact (c.valid h (two (edge ia) (edge aj))).elim
    · exact (no_c4_pair J free (f.injective.ne ib) (f.injective.ne aj) (edge ia) h
        (edge ab).symm (edge bj)).elim
  have notSurjective : ¬ Function.Surjective f := by
    intro surj
    let e := Equiv.ofBijective f ⟨f.injective,surj⟩
    let iso : cycleGraph 6 ≃g J := ⟨e, ⟨reflect,edge⟩⟩
    exact proper ⟨iso.symm⟩
  obtain ⟨x,hx⟩ : ∃ x, ∀ i, f i ≠ x := by simpa [Function.Surjective] using notSurjective
  have unique {i j : Fin 6} (hi : J.Adj x (f i)) (hj : J.Adj x (f j)) : i = j := by
    have same := two hi.symm hj
    rcases short_paths i j with eq | adj | ⟨a,ia,aj⟩ | ⟨a,b,_,_,ia,ab,bj⟩
    · exact eq
    · exact (c.valid (edge adj) same).elim
    · by_contra ne
      exact no_c4_pair J free (hx a).symm (f.injective.ne ne) hi hj (edge ia).symm (edge aj)
    · exact (c.valid (edge bj) ((two (edge ia) (edge ab)).symm.trans same)).elim
  obtain ⟨v,hv,_⟩ := exists_other_neighbor J minDegree x x
  obtain ⟨w,hw,ne⟩ := exists_other_neighbor J minDegree x v
  have second : ∃ y, y ≠ x ∧ ∀ i, f i ≠ y := by
    by_cases mem : ∃ i, f i = v
    · obtain ⟨i,rfl⟩ := mem
      refine ⟨w,hw.ne.symm,?_⟩
      intro j eq
      have ij := unique hv (eq ▸ hw)
      exact ne ((congrArg f ij).trans eq).symm
    · exact ⟨v,hv.ne.symm,fun i eq => mem ⟨i,eq⟩⟩
  obtain ⟨y,yx,hy⟩ := second
  let S := (Finset.univ : Finset (Fin 6)).map f.toEmbedding
  have xs : x ∉ S := by
    intro h
    obtain ⟨i,_,eq⟩ := Finset.mem_map.mp h
    exact hx i eq
  have ys : y ∉ S := by
    intro h
    obtain ⟨i,_,eq⟩ := Finset.mem_map.mp h
    exact hy i eq
  have card := Finset.card_le_univ (insert y (insert x S))
  rw [Finset.card_insert_of_notMem (by simpa only [Finset.mem_insert, not_or] using And.intro yx ys),
    Finset.card_insert_of_notMem xs] at card
  simpa [S] using card

set_option maxHeartbeats 900000 in
/-- Two vertices outside the six-cycle require three further distinct edges. -/
theorem nine_edges {r : ℕ} (J : SimpleGraph (Fin r)) (minDegree : ∀ v, 2 ≤ J.degree v)
    (hex : cycleGraph 6 ⊑ J) (hr : 8 ≤ r) : 9 ≤ J.edgeFinset.card := by
  classical
  obtain ⟨f⟩ := hex
  let S := (Finset.univ : Finset (Fin 6)).map f.toEmbedding
  have sc : S.card = 6 := by simp [S]
  have small : S.card < (Finset.univ : Finset (Fin r)).card := by
    rw [sc, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨x,_,xs⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  have small' : (insert x S).card < (Finset.univ : Finset (Fin r)).card := by
    rw [Finset.card_insert_of_notMem xs, sc, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨y,_,out⟩ := Finset.exists_mem_notMem_of_card_lt_card small'
  have outside : y ≠ x ∧ y ∉ S := by simpa only [Finset.mem_insert, not_or] using out
  obtain ⟨yx,ys⟩ := outside
  let T := (cycleGraph 6).edgeFinset.map f.toEmbedding.sym2Map
  have incl : T ⊆ J.edgeFinset := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hz
    induction e using Sym2.ind with
    | h i j =>
      exact J.mem_edgeFinset.mpr (f.toHom.map_rel' ((cycleGraph 6).mem_edgeFinset.mp he))
  have fresh {u v : Fin r} (hu : u ∉ S) : s(u,v) ∉ T := by
    rintro hz
    obtain ⟨e,_,he⟩ := Finset.mem_map.mp hz
    induction e using Sym2.ind with
    | h i j =>
      change s(f i,f j) = s(u,v) at he
      rcases Sym2.eq_iff.mp he with h | h
      · exact hu (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,h.1⟩)
      · exact hu (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,h.2⟩)
  obtain ⟨a,ha,_⟩ := exists_other_neighbor J minDegree x x
  obtain ⟨b,hb,ba⟩ := exists_other_neighbor J minDegree x a
  obtain ⟨d,hd,dx⟩ := exists_other_neighbor J minDegree y x
  have different (z : Fin r) : s(x,z) ≠ s(y,d) := by
    intro h
    have mem : x ∈ s(x,z) := by simp
    rw [h, Sym2.mem_iff] at mem
    exact mem.elim (Ne.symm yx) (Ne.symm dx)
  have ab : s(x,a) ≠ s(x,b) := by
    intro h
    rcases Sym2.eq_iff.mp h with h | h
    · exact ba h.2.symm
    · exact ba (h.1.symm.trans h.2.symm)
  have count : (cycleGraph 6).edgeFinset.card = 6 := by
    have sum := (cycleGraph 6).sum_degrees_eq_twice_card_edges
    have deg (v : Fin 6) : (cycleGraph 6).degree v = 2 := cycleGraph_degree_three_le (n := 3)
    simp only [deg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at sum
    omega
  have mc : T.card = 6 := (Finset.card_map _).trans count
  have sx : s(x,b) ∉ insert s(y,d) T :=
    fun h => (Finset.mem_insert.mp h).elim (different b) (fresh xs)
  have sy : s(x,a) ∉ insert s(x,b) (insert s(y,d) T) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨ab,different a,fresh xs⟩
  have incl' : insert s(x,a) (insert s(x,b) (insert s(y,d) T)) ⊆ J.edgeFinset :=
    Finset.insert_subset (J.mem_edgeFinset.mpr ha) (Finset.insert_subset (J.mem_edgeFinset.mpr hb)
      (Finset.insert_subset (J.mem_edgeFinset.mpr hd) incl))
  have bound := Finset.card_le_card incl'
  rw [Finset.card_insert_of_notMem sy, Finset.card_insert_of_notMem sx,
    Finset.card_insert_of_notMem (fresh ys), mc] at bound
  exact bound

end E713HexagonOrder

end

section

open SimpleGraph

namespace E713Sharp

/- Three internally disjoint paths of length three between two vertices
attain both bounds for proper hexagon-containing cores. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem sharp_example : ∃ (J : SimpleGraph (Fin 8)) (_ : DecidableRel J.Adj),
    J.IsBipartite ∧ J.Connected ∧ (∀ v, 2 ≤ J.degree v) ∧
    ¬(completeBipartiteGraph (Fin 2) (Fin 2) ⊑ J) ∧
    (cycleGraph 6 ⊑ J) ∧ J.edgeFinset.card = 9 := by
  let rel (i j : Fin 8) : Prop :=
    (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨
    (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 5) ∨ (i = 3 ∧ j = 6) ∨
    ((i = 4 ∨ i = 5 ∨ i = 6) ∧ j = 7)
  let : DecidableRel rel := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
  let J := SimpleGraph.fromRel rel
  let : DecidableRel J.Adj := inferInstanceAs (DecidableRel (SimpleGraph.fromRel rel).Adj)
  let color : Fin 8 → Fin 2 := ([0,1,1,1,0,0,0,1] : List (Fin 2)).get
  let path : Fin 8 → Fin 8 := ([1,4,7,5,2,0,3,6] : List (Fin 8)).get
  let hex : Fin 6 → Fin 8 := ([0,1,4,7,5,2] : List (Fin 8)).get
  refine ⟨J, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : ∀ a b, J.Adj a b → color a ≠ color b := by decide +revert
    exact ⟨⟨color, fun {a b} => h a b⟩⟩
  · have h : ∀ a b : Fin 8, a.val+1=b.val ∨ b.val+1=a.val → J.Adj (path a) (path b) := by decide +revert
    let f : pathGraph 8 →g J := ⟨path, fun {a b} hab => h a b (pathGraph_adj.mp hab)⟩
    have sur : ∀ b, ∃ a, path a = b := by decide +revert
    exact ⟨(pathGraph_preconnected 8).map f sur⟩
  · decide +revert
  · have unique : ∀ a b x y : Fin 8, a ≠ b → J.Adj a x → J.Adj a y →
        J.Adj b x → J.Adj b y → x = y := by
      dsimp only [J, rel]
      decide
    rintro ⟨f⟩
    let a : Fin 2 ⊕ Fin 2 := Sum.inl 0
    let b : Fin 2 ⊕ Fin 2 := Sum.inl 1
    let x : Fin 2 ⊕ Fin 2 := Sum.inr 0
    let y : Fin 2 ⊕ Fin 2 := Sum.inr 1
    have e := unique (f a) (f b) (f x) (f y) (f.injective.ne (by simp [a,b]))
      (f.toHom.map_adj (by simp [a,x,completeBipartiteGraph_adj])) (f.toHom.map_adj (by simp [a,y,completeBipartiteGraph_adj]))
      (f.toHom.map_adj (by simp [b,x,completeBipartiteGraph_adj])) (f.toHom.map_adj (by simp [b,y,completeBipartiteGraph_adj]))
    exact (by simp [x,y] : x ≠ y) (f.injective e)
  · have adj : ∀ a b, (cycleGraph 6).Adj a b → J.Adj (hex a) (hex b) := by decide +revert
    have inj : ∀ a b, hex a = hex b → a = b := by decide +revert
    exact ⟨⟨⟨hex, fun {a b} => adj a b⟩, fun {a b} => inj a b⟩⟩
  · have sum : ∑ v, J.degree v = 18 := by decide +revert
    have h := J.sum_degrees_eq_twice_card_edges
    omega

end E713Sharp

end

section

open Filter
open scoped Topology

namespace E713WengerInterpolation

theorem exponent_lower (f : ℕ → ℕ) (a c : ℝ)
    (bound : ∀ n : ℕ, 16 ≤ n → n ^ 4 ≤ 16 ^ 4 * (f n) ^ 3)
    (limit : Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ) ^ a) atTop (𝓝 c)) :
    (4 / 3 : ℝ) ≤ a := by
  by_contra! h
  have growing : Tendsto (fun n : ℕ => (n : ℝ) ^ (4 - a * 3)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have bounded := (tendsto_const_nhds (x := (16 : ℝ) ^ 4)).mul (limit.pow 3)
  have upper := (tendsto_order.mp bounded).2 ((16 : ℝ)^4 * c^3 + 1) (by linarith)
  have lower := tendsto_atTop.mp growing ((16 : ℝ)^4 * c^3 + 1)
  obtain ⟨n, ⟨large, small⟩, hn⟩ := ((lower.and upper).and (eventually_ge_atTop (16 : ℕ))).exists
  have positive : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have natbound : (n : ℝ)^4 ≤ (16 : ℝ)^4 * (f n : ℝ)^3 := by exact_mod_cast bound n hn
  have scale : (n : ℝ) ^ (4 - a * 3) ≤ (16 : ℝ)^4 * ((f n : ℝ) / (n : ℝ)^a)^3 := by
    have cube : (n : ℝ) ^ (a * 3) = ((n : ℝ) ^ a) ^ 3 := by
      simpa using Real.rpow_mul_natCast positive.le a 3
    rw [Real.rpow_sub positive, cube, Real.rpow_ofNat]
    rw [div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right natbound (by positivity)
  exact (not_lt_of_ge (large.trans scale)) small

end E713WengerInterpolation

end

section

open SimpleGraph Asymptotics Filter
open scoped Classical Topology

namespace OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1

/-- The leading coefficient of the hexagon at host orders of the form 2 * k^3. -/
def H1 : Prop := ∃ c : ℝ, 0 < c ∧
    Tendsto (fun k : ℕ => (extremalNumber (2 * k ^ 3) (cycleGraph 6) : ℝ) /
      ((2 * k ^ 3 : ℕ) : ℝ) ^ (4 / 3 : ℝ)) atTop (𝓝 c)

/-- Proper supergraphs of the hexagon, with a uniform lower bound already available.
The limit only uses the host orders 2 * k^3. -/
def H2 : Prop := ∀ (r : ℕ) (J : SimpleGraph (Fin r)), J.IsBipartite → J.Connected →
    (∀ v, 2 ≤ J.degree v) → 8 ≤ r → 9 ≤ J.edgeFinset.card →
    ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ J →
    cycleGraph 6 ⊑ J →
    (∀ n : ℕ, 16 ≤ n → n ^ 4 ≤ 16 ^ 4 * (extremalNumber n J) ^ 3) →
    ∃ a c : ℝ, a ∈ Set.Ico 0 2 ∧ 0 < c ∧
      Tendsto (fun k : ℕ => (extremalNumber (2 * k ^ 3) J : ℝ) /
        ((2 * k ^ 3 : ℕ) : ℝ) ^ a) atTop (𝓝 c)

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1.H2 := by
  intro hexLimit properLimit r J bip conn degree _ _ noSquare hex _ _
  have active (v : Fin r) : ¬ J.IsIsolated v := by
    intro isolated
    have z := isolated.degree_eq_zero
    have d := degree v
    omega
  have mono := E713WengerInterpolation.extremal_mono J active
  have bound := E713WengerInterpolation.graph_lower_bertrand J hex
  have data : ∃ a c : ℝ, a ∈ Set.Ico 0 2 ∧ 0 < c ∧
      Tendsto (fun k : ℕ => (extremalNumber (2 * k ^ 3) J : ℝ) /
        ((2 * k ^ 3 : ℕ) : ℝ) ^ a) atTop (𝓝 c) := by
    by_cases same : Nonempty (J ≃g cycleGraph 6)
    · obtain ⟨e⟩ := same
      obtain ⟨c, hc, lim⟩ := hexLimit
      refine ⟨4/3, c, ⟨by norm_num, by norm_num⟩, hc, ?_⟩
      simpa only [extremalNumber_congr_right e] using lim
    · have h8 := E713HexagonOrder.eight_vertices J bip degree noSquare hex same
      exact properLimit r J bip conn degree h8 (E713HexagonOrder.nine_edges J degree hex h8)
        noSquare hex bound
  obtain ⟨a, c, ha, hc, lim⟩ := data
  have full := E713GirthSixSampling.cube_sampling _ mono a c ha.1 lim
  have lower := E713WengerInterpolation.exponent_lower _ a c bound full
  refine ⟨a, c, ⟨by linarith, ha.2⟩, hc, isEquivalent_of_tendsto_one ?_⟩
  have t := full.div_const c
  rw [div_self hc.ne'] at t
  apply t.congr'
  filter_upwards with n
  change (extremalNumber n J : ℝ) / (n : ℝ) ^ a / c =
    (extremalNumber n J : ℝ) / (c * (n : ℝ) ^ a)
  rw [div_div, mul_comm]

end OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1

end
