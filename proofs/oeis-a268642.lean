import OMAStatements.S_oeis_a268642

open OMA.S_oeis_a268642

namespace OMA.A268642

private def p (x : ℕ) := (x + 1) / 2
private def x (M n : ℕ) := (terms M n).headD 0

private theorem step (M n : ℕ) :
    x M (n+1) = if p (x M n) ∈ terms M n then M * x M n else p (x M n) := rfl

private theorem cons (M n : ℕ) : terms M (n+1) = x M (n+1) :: terms M n := rfl

private theorem mem (M n : ℕ) : x M n ∈ terms M n := by
  cases n <;> simp [x, terms]

private theorem pos (M : ℕ) (hM : 1 < M) (n : ℕ) : 0 < x M n := by
  induction n with
  | zero => simp [x, terms]
  | succ n ih =>
    rw [step]
    split
    · positivity
    · unfold p
      omega

private theorem parent_mem (M n : ℕ) {y : ℕ} (hy : y ∈ terms M n) :
    y = x M n ∨ p y ∈ terms M n := by
  induction n with
  | zero => simpa [x, terms] using Or.inl hy
  | succ n ih =>
    rw [cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact Or.inl rfl
    · apply Or.inr
      rw [cons, List.mem_cons]
      rcases ih hy with rfl | h
      · rw [step]
        split <;> simp_all
      · exact Or.inr h

/-- After `k` rounded halvings of `z`, the result is `y`. -/
private def anc (k z y : ℕ) : Prop := z ≤ 2^k * y ∧ 2^k * y < z + 2^k

private theorem anc_zero (z : ℕ) : anc 0 z z := by simp [anc]

private theorem anc_step {k z y : ℕ} (h : anc k z y) : anc (k+1) z (p y) := by
  unfold anc at *
  rw [pow_succ]
  have hp : y ≤ 2 * p y ∧ 2 * p y ≤ y + 1 := by unfold p; omega
  constructor
  · calc
      z ≤ 2^k * y := h.1
      _ ≤ 2^k * (2 * p y) := Nat.mul_le_mul_left _ hp.1
      _ = _ := by ring
  · calc
      2^k * 2 * p y ≤ 2^k * (y+1) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hp.2
      _ < z + 2^k + 2^k := by rw [mul_add, mul_one]; omega
      _ = _ := by ring

private theorem anc_unique {k z u v : ℕ} (hu : anc k z u) (hv : anc k z v) :
    u = v := by
  unfold anc at hu hv
  rcases lt_trichotomy u v with h | h | h
  · have hh := Nat.mul_le_mul_left (2^k) (show u+1 ≤ v by omega)
    rw [mul_add, mul_one] at hh
    omega
  · exact h
  · have hh := Nat.mul_le_mul_left (2^k) (show v+1 ≤ u by omega)
    rw [mul_add, mul_one] at hh
    omega

private theorem anc_closed {l : List ℕ} (hl : ∀ y ∈ l, p y ∈ l)
    {z : ℕ} (hz : z ∈ l) (k : ℕ) : ∃ y ∈ l, anc k z y := by
  induction k with
  | zero => exact ⟨z, hz, anc_zero z⟩
  | succ k ih =>
    obtain ⟨y, hy, ha⟩ := ih
    exact ⟨p y, hl y hy, anc_step ha⟩

private theorem anc_cancel {M k w y : ℕ} (hM : 0 < M)
    (h : anc k (M*w) (M*y)) : anc k w y := by
  unfold anc at *
  rw [mul_left_comm (2^k) M] at h
  constructor
  · exact Nat.le_of_mul_le_mul_left h.1 hM
  · by_contra! hn
    have hh := Nat.mul_le_mul_left M hn
    have hk : 2^k ≤ M * 2^k := by
      simpa using Nat.mul_le_mul_right (2^k) (show 1 ≤ M by omega)
    rw [mul_add] at hh
    omega

-- Every term other than 1 originated at a multiplication. At the time of that
-- multiplication the prefix was closed under taking parents. In particular, if
-- a multiple of M was already visited, its quotient by M occurs in the tail.
private theorem invariant (M : ℕ) (hM : 1 < M) (n : ℕ) :
    (terms M n).Nodup ∧
    (∀ y ∈ terms M n, y = 1 ∨ ∃ k w, anc k (M*w) y ∧
      ∀ v, anc k w v → v ∈ (terms M n).tail) ∧
    (x M n = 1 ∨ ∃ k w, anc k (M*w) (x M n) ∧
      ∀ j v, anc j w v → v ∈ (terms M n).tail) := by
  induction n with
  | zero => simp [terms, x]
  | succ n ih =>
    obtain ⟨hn, hall, hx⟩ := ih
    have ht : ∀ v ∈ (terms M n).tail, v ∈ terms M n := List.tail_subset _
    have hxnot : x M n ∉ (terms M n).tail := by
      cases n with
      | zero => simp [terms]
      | succ n => rw [cons, List.nodup_cons] at hn; simpa [cons] using hn.1
    rw [cons]
    simp only [List.nodup_cons, List.tail_cons, List.mem_cons]
    suffices hh : x M (n+1) ∉ terms M n ∧
        (x M (n+1) = 1 ∨ ∃ k w, anc k (M*w) (x M (n+1)) ∧
         ∀ j v, anc j w v → v ∈ terms M n) by
      refine ⟨⟨hh.1, hn⟩, ?_, hh.2⟩
      intro y hy
      rcases hy with rfl | hy
      · rcases hh.2 with h | ⟨k,w,h,hv⟩
        · exact Or.inl h
        · exact Or.inr ⟨k,w,h,hv k⟩
      · rcases hall y hy with h | ⟨k,w,h,hv⟩
        · exact Or.inl h
        · exact Or.inr ⟨k,w,h,fun v hv' => ht v (hv v hv')⟩
    rw [step]
    split
    · rename_i hp
      have hpos := pos M hM n
      have hm : 0 < M := by omega
      refine ⟨?_, Or.inr ⟨0, x M n, anc_zero _, ?_⟩⟩
      · intro hy
        rcases hall _ hy with he | ⟨k,w,h,hv⟩
        · have := Nat.mul_le_mul_left M (show 1 ≤ x M n by omega)
          simp at this
          omega
        · exact hxnot (hv _ (anc_cancel hm h))
      · intro j v hv
        have hc : ∀ y ∈ terms M n, p y ∈ terms M n := by
          intro y hy
          rcases parent_mem M n hy with rfl | h
          · exact hp
          · exact h
        obtain ⟨u, hu, ha⟩ := anc_closed hc (mem M n) j
        simpa [anc_unique ha hv] using hu
    · rename_i hp
      refine ⟨hp, ?_⟩
      rcases hx with he | ⟨k,w,h,hv⟩
      · exact Or.inl (by rw [he]; decide)
      · exact Or.inr ⟨k+1,w,anc_step h,fun j v ha => ht v (hv j v ha)⟩

open Set Filter
open scoped Topology

private theorem mem_iff (M n y : ℕ) : y ∈ terms M n ↔ ∃ i ≤ n, x M i = y := by
  induction n with
  | zero => simp [terms, x, eq_comm]
  | succ n ih =>
    rw [cons, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨n+1, le_rfl, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases eq_or_lt_of_le hi with rfl | h
      · exact Or.inl rfl
      · exact Or.inr ⟨i, by omega, rfl⟩

private theorem inj (M : ℕ) (hM : 1 < M) : Function.Injective (x M) := by
  suffices ∀ i j, i < j → x M i ≠ x M j by
    intro i j h
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact (this i j hlt h).elim
    · exact he
    · exact (this j i hgt h.symm).elim
  intro i j hij h
  cases j with
  | zero => omega
  | succ j =>
    have hn := (invariant M hM (j+1)).1
    rw [cons, List.nodup_cons] at hn
    exact hn.1 ((mem_iff M j _).2 ⟨i, by omega, h⟩)

private theorem tends {u : ℕ → ℕ} (hu : Function.Injective u) :
    Tendsto u atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have hf : {n | u n < b}.Finite := (Set.finite_lt_nat b).preimage hu.injOn
  obtain ⟨c, hc⟩ := hf.bddAbove
  filter_upwards [eventually_ge_atTop (c+1)] with n hn
  have hnot : ¬ u n < b := fun h => (Nat.not_succ_le_self c) (hn.trans (hc h))
  exact Nat.le_of_not_gt hnot

private abbrev trigger (M n : ℕ) : Prop := p (x M n) ∈ terms M n

private theorem next_trigger (M : ℕ) (hM : 1 < M) (i : ℕ) :
    ∃ j, i ≤ j ∧ trigger M j ∧ ∀ t, i ≤ t → t < j → ¬ trigger M t := by
  classical
  suffices h : ∃ j, i ≤ j ∧ trigger M j by
    exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2,
      fun t ht hlt htr => Nat.find_min h hlt ⟨ht, htr⟩⟩
  by_contra! h
  have hh : ∀ d, x M (i+d) ≤ x M i := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, step, if_neg (h _ (by omega))]
      unfold p
      omega
  obtain ⟨b, hb⟩ := eventually_atTop.1 ((tendsto_atTop.1 (tends (inj M hM))) (x M i + 1))
  have := hb (i+b) (by omega)
  have := hh b
  omega

private theorem reach (M : ℕ) (hM : 1 < M) (i : ℕ) (hi : trigger M i) :
    ∃ j, i < j ∧ trigger M j ∧ ∃ k, anc k (M * x M i) (x M j) := by
  obtain ⟨j, hj, ht, hmin⟩ := next_trigger M hM (i+1)
  refine ⟨j, hj, ht, j-(i+1), ?_⟩
  suffices ∀ d, i+1+d ≤ j → anc d (M*x M i) (x M (i+1+d)) by
    have hh := this (j-(i+1)) (by omega)
    rwa [show i+1+(j-(i+1)) = j by omega] at hh
  intro d
  induction d with
  | zero =>
    intro _
    rw [Nat.add_zero, step, if_pos hi]
    exact anc_zero _
  | succ d ih =>
    intro hd
    rw [← Nat.add_assoc, step, if_neg (hmin _ (by omega) (by omega))]
    exact anc_step (ih (by omega))

private theorem orbit (M : ℕ) (hM : 1 < M) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ n, ∃ k, anc k (M*x M (u n)) (x M (u (n+1))) := by
  classical
  let T := {i // trigger M i}
  let f (i : T) := Classical.choose (reach M hM i i.2)
  have hf (i : T) := Classical.choose_spec (reach M hM i i.2)
  let v : ℕ → T := fun n => (fun i : T => (⟨f i, (hf i).2.1⟩ : T))^[n]
    ⟨0, by simp [trigger, p, x, terms]⟩
  let u (n : ℕ) := (v n).1
  have hs (n : ℕ) : u (n+1) = f (v n) := by
    simp [u, v, Function.iterate_succ_apply']
  refine ⟨u, strictMono_nat_of_lt_succ (fun n => ?_), fun n => ?_⟩
  · rw [hs]; exact (hf (v n)).1
  · rw [hs]; exact (hf (v n)).2.2

private theorem missing_anc (M : ℕ) {m : ℕ} (hm : ∀ n, x M n ≠ m) :
    ∀ k n, ¬anc k (x M n) m := by
  have hp (n : ℕ) : ∃ i, x M i = p (x M n) := by
    by_cases ht : trigger M n
    · obtain ⟨i, _, hi⟩ := (mem_iff M n _).1 ht
      exact ⟨i, hi⟩
    · exact ⟨n+1, by rw [step, if_neg ht]⟩
  have ha : ∀ k n, ∃ i, anc k (x M n) (x M i) := by
    intro k n
    induction k with
    | zero => exact ⟨n, anc_zero _⟩
    | succ k ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨j, hj⟩ := hp i
      exact ⟨j, hj ▸ anc_step hi⟩
  intro k n h
  obtain ⟨i, hi⟩ := ha k n
  exact hm i (anc_unique hi h)

private abbrev C := AddCircle (Real.log (2 : ℝ))

private local instance : Fact (0 < Real.log (2 : ℝ)) := ⟨Real.log_pos (by norm_num)⟩

private noncomputable def q (r : ℝ) : C := r

private theorem qcont : Continuous q := AddCircle.continuous_mk' _

private theorem rotation (M : ℕ) (hM : 1 < M) (hpow : ∀ N : ℕ, M ≠ 2^N) :
    DenseRange (fun n : ℕ => n • q (Real.log M)) := by
  apply denseRange_zsmul_iff_nsmul.mp
  apply AddCircle.denseRange_zsmul_iff.mpr
  rw [addOrderOf_eq_zero_iff']
  intro n hn he
  change n • (↑(Real.log (M : ℝ)) : C) = 0 at he
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at he
  obtain ⟨j, hj⟩ := he
  rw [zsmul_eq_mul, nsmul_eq_mul] at hj
  have hlog : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM)
  have htwo : 0 < Real.log (2 : ℝ) := Fact.out
  have hn' : 0 < (n : ℝ) := by positivity
  have hj' : 0 < (j : ℝ) := pos_of_mul_pos_left (hj ▸ mul_pos hn' hlog) htwo.le
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by exact_mod_cast hj'.le)
  simp only [Int.cast_natCast] at hj
  have hh := congrArg Real.exp hj
  rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
    Real.exp_log (by positivity)] at hh
  have heq : (2 : ℕ)^k = M^n := by exact_mod_cast hh
  obtain ⟨N, hN⟩ := Nat.exists_base_eq_prime_pow_of_prime_pow_eq_base_pow Nat.prime_two hn.ne' heq
  exact hpow N hN

-- Between multiplication steps, repeated rounded halving differs from exact
-- division by a power of two by less than one. The logarithmic error tends to zero.
private theorem orbit_log {M : ℕ} (hM : 1 < M) {v : ℕ → ℕ}
    (hv : Tendsto v atTop atTop) (hp : ∀ n, 0 < v n)
    (ha : ∀ n, ∃ k, anc k (M * v n) (v (n+1))) :
    ∃ e : ℕ → C, Tendsto e atTop (𝓝 0) ∧
      ∀ n, q (Real.log (v (n+1))) = q (Real.log (v n)) + q (Real.log M) - e n := by
  choose k hk using ha
  let b (n : ℕ) : ℝ := (M * (v n : ℝ) / 2^k n) / v (n+1)
  have bounds (n : ℕ) : 1 - 1 / (v (n+1) : ℝ) ≤ b n ∧ b n ≤ 1 := by
    have h := hk n
    unfold anc at h
    have h₁ : (M : ℝ) * v n ≤ 2^k n * v (n+1) := by exact_mod_cast h.1
    have h₂ : (2 : ℝ)^k n * v (n+1) < M * v n + 2^k n := by exact_mod_cast h.2
    have h₃ := (le_div_iff₀ (show 0 < (2 : ℝ)^k n by positivity)).2
      (show ((v (n+1) : ℝ) - 1) * 2^k n ≤ M * v n by linarith)
    constructor
    · dsimp [b]
      apply (le_div_iff₀ (show 0 < (v (n+1) : ℝ) by exact_mod_cast hp _)).2
      calc
        (1 - 1 / (v (n+1) : ℝ)) * v (n+1) = (v (n+1) : ℝ) - 1 := by
          rw [sub_mul, one_mul, div_mul_cancel₀ _ (by exact_mod_cast (hp (n+1)).ne')]
        _ ≤ _ := h₃
    · exact (div_le_one (by exact_mod_cast hp (n+1) : 0 < (v (n+1) : ℝ))).2
        ((div_le_iff₀ (by positivity)).2 (by simpa [mul_comm] using h₁))
  have ht : Tendsto (fun n : ℕ => 1 / (v (n+1) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (hv.comp (tendsto_add_atTop_nat 1))
  have hb : Tendsto b atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun n => (bounds n).1) (fun n => (bounds n).2)
    simpa using tendsto_const_nhds.sub ht (a := (1 : ℝ))
  refine ⟨fun n => q (Real.log (b n)), ?_, fun n => ?_⟩
  · have h := qcont.continuousAt.tendsto.comp ((Real.continuousAt_log one_ne_zero).tendsto.comp hb)
    simpa [q, Function.comp_def, AddCircle.coe_zero] using h
  · have hq (t : ℕ) : q (Real.log ((2 : ℝ)^t)) = 0 := by
      rw [Real.log_pow, ← nsmul_eq_mul]
      change (↑(t • Real.log (2 : ℝ)) : C) = 0
      rw [AddCircle.coe_nsmul, AddCircle.coe_period, nsmul_zero]
    have hM' : (M : ℝ) ≠ 0 := by positivity
    have hv' (n : ℕ) : (v n : ℝ) ≠ 0 := by exact_mod_cast (hp n).ne'
    have htwo : ((2 : ℝ)^k n) ≠ 0 := by positivity
    have hm : (M : ℝ) * v n ≠ 0 := mul_ne_zero hM' (hv' n)
    dsimp [b]
    rw [Real.log_div (div_ne_zero hm htwo) (hv' _), Real.log_div hm htwo,
      Real.log_mul hM' (hv' _)]
    simp only [show ∀ a b : ℝ, q (a+b) = q a + q b from fun _ _ => rfl,
      show ∀ a b : ℝ, q (a-b) = q a - q b from fun _ _ => rfl, hq, sub_zero]
    abel

-- If m is missing, all of its dyadic descendants are missing as well. Their
-- logarithms determine an open interval that the orbit on the circle must avoid.
private theorem avoid (M m : ℕ) (hm : 1 < m) (hmiss : ∀ n, x M n ≠ m) :
    ∃ U : Set C, IsOpen U ∧ U.Nonempty ∧
      ∀ n, m ≤ x M n → q (Real.log (x M n)) ∉ U := by
  let U := q '' Ioo (Real.log ((m : ℝ)-1)) (Real.log (m : ℝ))
  have hpos : 0 < (m : ℝ)-1 := by exact sub_pos.mpr (by exact_mod_cast hm)
  have hm' : 0 < (m : ℝ) := by positivity
  have hlt : Real.log ((m : ℝ)-1) < Real.log (m : ℝ) :=
    Real.strictMonoOn_log hpos hm' (by linarith)
  refine ⟨U, QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo,
    (nonempty_Ioo.mpr hlt).image q, ?_⟩
  intro n hn h
  obtain ⟨t, ⟨ht₁, ht₂⟩, ht⟩ := h
  have hqn : q (Real.log (x M n) - t) = 0 := by
    change q (Real.log (x M n)) - q t = 0
    rw [ht, sub_self]
  obtain ⟨j, hj⟩ := (AddCircle.coe_eq_zero_iff _).mp hqn
  have hnx : 0 < (x M n : ℝ) := by exact_mod_cast (show 0 < x M n by omega)
  have hmn : (m : ℝ) ≤ x M n := by exact_mod_cast hn
  have hnon : 0 ≤ j := by
    have hh : 0 < Real.log (x M n) - t :=
      sub_pos.mpr (ht₂.trans_le (Real.strictMonoOn_log.monotoneOn hm' hnx hmn))
    rw [zsmul_eq_mul] at hj
    have : 0 < (j : ℝ) := pos_of_mul_pos_left (hj ▸ hh) (show 0 < Real.log 2 from Fact.out).le
    exact_mod_cast this.le
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hnon
  have hj' : Real.log (x M n) - Real.log ((2 : ℝ)^k) = t := by
    rw [zsmul_eq_mul, Int.cast_natCast, ← Real.log_pow] at hj
    linarith
  have hpow : 0 < (2 : ℝ)^k := by positivity
  have h₁ : (m : ℝ)-1 < (x M n : ℝ)/2^k := by
    apply (Real.strictMonoOn_log.lt_iff_lt hpos (div_pos hnx hpow)).mp
    rwa [Real.log_div hnx.ne' hpow.ne', hj']
  have h₂ : (x M n : ℝ)/2^k < (m : ℝ) := by
    apply (Real.strictMonoOn_log.lt_iff_lt (div_pos hnx hpow) hm').mp
    rwa [Real.log_div hnx.ne' hpow.ne', hj']
  have ha₁ : x M n < 2^k * m := by
    have := (div_lt_iff₀ hpow).mp h₂
    rw [mul_comm] at this
    exact_mod_cast this
  have ha₂ : 2^k * m < x M n + 2^k := by
    have hreal := (lt_div_iff₀ hpow).mp h₁
    have : (2 : ℝ)^k * m < x M n + 2^k := by linarith
    exact_mod_cast this
  exact missing_anc M hmiss k n ⟨ha₁.le, ha₂⟩

-- Starting at a subsequential limit, every fixed forward shift converges to
-- the corresponding iterate of the exact rotation.
private theorem closed_orbit {z e : ℕ → C} {a : C} {S : Set C}
    (hS : IsClosed S) (hz : ∀ᶠ n in atTop, z n ∈ S) (he : Tendsto e atTop (𝓝 0))
    (hstep : ∀ n, z (n+1) = z n + a - e n)
    (hd : DenseRange fun n : ℕ => n • a) : S = univ := by
  obtain ⟨c, f, hf, hlim⟩ := CompactSpace.tendsto_subseq z
  have hshift (k : ℕ) : Tendsto (fun n => f n + k) atTop atTop :=
    (tendsto_add_atTop_nat k).comp hf.tendsto_atTop
  have hlim' (k : ℕ) : Tendsto (fun n => z (f n + k)) atTop (𝓝 (c + k • a)) := by
    induction k with
    | zero => simpa [Function.comp_def] using hlim
    | succ k ih =>
      have h := (ih.add_const a).sub (he.comp (hshift k))
      rw [succ_nsmul, ← add_assoc]
      simpa only [Function.comp_def, sub_zero, ← Nat.add_assoc, hstep] using h
  have hmem (k : ℕ) : c + k • a ∈ S :=
    hS.mem_of_tendsto (hlim' k) ((hshift k).eventually hz)
  have hclosed : IsClosed ((fun y : C => c + y) ⁻¹' S) :=
    hS.preimage (continuous_const.add continuous_id)
  have hsub : range (fun n : ℕ => n • a) ⊆ (fun y : C => c + y) ⁻¹' S := by
    rintro _ ⟨n, rfl⟩
    exact hmem n
  have hfull := closure_minimal hsub hclosed
  rw [hd.closure_range] at hfull
  apply eq_univ_of_forall
  intro y
  have hh : c + (-c + y) ∈ S := hfull (mem_univ (-c+y))
  simpa [← add_assoc] using hh

private theorem surj (M : ℕ) (hM : 1 < M) (hpow : ∀ N : ℕ, M ≠ 2^N)
    (m : ℕ) (hm : 1 ≤ m) : ∃ n, x M n = m := by
  by_contra! hmiss
  have hm' : 1 < m := by
    have h := hmiss 0
    change 1 ≠ m at h
    omega
  obtain ⟨u, hu, ha⟩ := orbit M hM
  let v := x M ∘ u
  have hv : Tendsto v atTop atTop := (tends (inj M hM)).comp hu.tendsto_atTop
  obtain ⟨e, he, hstep⟩ := orbit_log hM hv (fun n => pos M hM (u n)) ha
  obtain ⟨U, hU, ⟨y, hy⟩, havoid⟩ := avoid M m hm' hmiss
  have hh : ∀ᶠ n in atTop, q (Real.log (v n)) ∈ Uᶜ := by
    filter_upwards [tendsto_atTop.1 hv m] with n hn
    exact havoid (u n) hn
  have hfull := closed_orbit hU.isClosed_compl hh he hstep (rotation M hM hpow)
  exact (show y ∈ Uᶜ from hfull ▸ mem_univ y) hy

private theorem bij (M : ℕ) (hM : 1 < M) (hpow : ∀ N : ℕ, M ≠ 2^N) :
    BijOn (seq M) {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    exact pos M hM (n-1)
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    have h := inj M hM (show x M (i-1) = x M (j-1) from he)
    omega
  · intro m hm
    obtain ⟨n, hn⟩ := surj M hM hpow m hm
    exact ⟨n+1, by simp, by simpa [OMA.S_oeis_a268642.seq, x] using hn⟩

end OMA.A268642

theorem OMA.solution : type_of% @OMA.S_oeis_a268642.main := by
  have h := OMA.A268642.bij 3 (by norm_num) (fun N => by
    cases N with
    | zero => norm_num
    | succ N =>
      rw [pow_succ]
      omega)
  exact ⟨h, OMA.A268642.bij⟩
