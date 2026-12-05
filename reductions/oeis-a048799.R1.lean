import OMAStatements.S_oeis_a048799

namespace OMA.R_oeis_a048799_R1

open OMA.S_oeis_a048799 Finset Filter
open scoped Topology

/-- Fractional parts of the normalized short truncations visit the middle of a unit interval. -/
def H1 : Prop := ∀ B : ℕ, ∃ k : ℕ, B<k ∧ ∃ z : ℤ,
  let f (j : ℕ) : ℝ := (((j+1).factorial.divisors.card-j.factorial.divisors.card : ℕ) : ℝ) /
    (j+1).factorial
  let u := ((2*k).factorial : ℝ)*∑ j ∈ range (3*k), f j
  (z : ℝ)+1/4 ≤ u ∧ u ≤ (z : ℝ)+1/2

/-- Finite divisor-count estimate for the block between the two truncations. -/
def H2 : Prop := ∃ K : ℕ, ∀ k ≥ K,
  let f (j : ℕ) : ℝ := (((j+1).factorial.divisors.card-j.factorial.divisors.card : ℕ) : ℝ) /
    (j+1).factorial
  ((2*k).factorial : ℝ)*∑ j ∈ Ico (3*k) (8*k), f j ≤ 1/8

lemma level_iff {d m : ℕ} (hd : 0<d) : S d ≤ m ↔ d ∣ m.factorial := by
  have ne : ({v : ℕ | d ∣ v.factorial} : Set ℕ).Nonempty := ⟨d,Nat.dvd_factorial hd le_rfl⟩
  exact ⟨fun h => (Nat.sInf_mem ne).trans (Nat.factorial_dvd_factorial h),fun h => Nat.sInf_le h⟩

/-- Send small divisors to themselves and large divisors to their complements. -/
lemma divisor_bound {M b : ℕ} (hb : 0<b) (hm : b*b≤M) :
    M.divisors.card*b ≤ 2*M := by
  have pos : 0<M := by nlinarith
  let V := Icc 1 (M/b)
  have small := card_le_card (show (M.divisors.filter (fun d => d<b)) ⊆ V by
    intro d hd
    obtain ⟨mem,lt⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors mem,(Nat.le_div_iff_mul_le hb).mpr
      ((Nat.mul_le_mul_right b lt.le).trans hm)⟩)
  have large := card_le_card_of_injOn (s:=M.divisors.filter (fun d => ¬d<b)) (t:=V) (fun d => M/d)
    (by
      intro d hd
      obtain ⟨mem,ge⟩ := mem_filter.mp hd
      have eq := Nat.div_mul_cancel (Nat.mem_divisors.mp mem).1
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.divisor_le mem) (Nat.pos_of_mem_divisors mem),
        (Nat.le_div_iff_mul_le hb).mpr ((Nat.mul_le_mul_left (M/d) (by omega : b≤d)).trans_eq eq)⟩)
    (by
      intro d hd e he eq
      have dmul := Nat.div_mul_cancel (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
      have emul := Nat.div_mul_cancel (Nat.mem_divisors.mp (mem_filter.mp he).1).1
      have nonzero : 0 < M/d := Nat.div_pos (Nat.divisor_le (mem_filter.mp hd).1) (Nat.pos_of_mem_divisors (mem_filter.mp hd).1)
      change M/d=M/e at eq
      rw [← eq] at emul
      exact Nat.eq_of_mul_eq_mul_left nonzero (dmul.trans emul.symm))
  have tot := card_filter_add_card_filter_not (s:=M.divisors) (fun d => d<b)
  have vc : V.card=M/b := by simp [V]
  have lim : M.divisors.card ≤ 2*(M/b) := by omega
  have prod := Nat.mul_le_mul_right b lim
  have div := Nat.div_mul_le_self M b
  nlinarith only [prod,div]

variable (f : ℕ → ℝ)
variable (hf : ∀ j, f j = (((j+1).factorial.divisors.card-j.factorial.divisors.card : ℕ) : ℝ) /
  (j+1).factorial)

include hf in
lemma normalized_bound {K : ℕ} (hK : 16≤K) (j : ℕ) :
    (K.factorial : ℝ)*f (j+4*K) ≤ (1/8 : ℝ)*(1/2)^j := by
  let A := K.factorial
  have h16 : 16*A ≤ (2*K).factorial := by
    have h := Nat.factorial_mul_pow_le_factorial (m:=K) (n:=K)
    have p : 16 ≤ (K+1)^K := calc
      16 ≤ (K+1)^1 := by simp; omega
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    rw [show K+K=2*K by omega] at h
    simpa [A,mul_comm] using (Nat.mul_le_mul_left K.factorial p).trans h
  have square : (16*A)*(16*A) ≤ (4*K).factorial := by
    have h := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add (2*K) (2*K))
    rw [show 2*K+2*K=4*K by omega] at h
    exact (Nat.mul_le_mul h16 h16).trans h
  have scale : ∀ i : ℕ, (16*A*2^i)*(16*A*2^i) ≤ (i+4*K).factorial := by
    intro i
    induction i with
    | zero => simpa using square
    | succ i ih =>
      rw [show i+1+4*K=(i+4*K)+1 by omega,Nat.factorial_succ,pow_succ]
      have h := Nat.mul_le_mul (show 4 ≤ i+4*K+1 by omega) ih
      nlinarith only [h]
  let m := j+4*K
  have h := divisor_bound (b:=16*A*2^j) (M:=(m+1).factorial) (by dsimp [A]; positivity)
    ((scale j).trans (Nat.factorial_le (by dsimp [m]; omega)))
  have hh := (Nat.mul_le_mul_right (16*A*2^j)
    (Nat.sub_le (m+1).factorial.divisors.card m.factorial.divisors.card)).trans h
  have cast : ((((m+1).factorial.divisors.card-m.factorial.divisors.card : ℕ) : ℝ) *
    (16*(K.factorial : ℝ)*(2:ℝ)^j)) ≤ 2*((m+1).factorial : ℝ) := by exact_mod_cast hh
  rw [hf]
  change (K.factorial : ℝ)*(_ / ((m+1).factorial : ℝ)) ≤ _
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),div_pow]
  simp only [one_pow]
  field_simp at ⊢
  nlinarith only [cast]

include hf in
lemma converges : Summable f := by
  have lim := normalized_bound f hf (K:=16) (by decide)
  have h : Summable (fun j : ℕ => (1/8:ℝ)*(1/2)^j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  rw [← summable_nat_add_iff (4*16)]
  apply Summable.of_nonneg_of_le (fun j => by rw [hf]; positivity) _ h
  intro j
  have hn : 0 ≤ f (j+4*16) := by rw [hf]; positivity
  have hfac : (1:ℝ) ≤ (16 : ℕ).factorial := by exact_mod_cast Nat.factorial_pos 16
  exact (le_mul_of_one_le_left hn hfac).trans (lim j)

include hf in
lemma far_tail {k : ℕ} (hk : 8≤k) :
    ((2*k).factorial : ℝ)*(∑' j, f (j+8*k)) ≤ 1/4 := by
  have h : HasSum (fun j : ℕ => (1/8:ℝ)*(1/2)^j) (1/4) := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_left (1/8:ℝ)
    norm_num only [show (1/8:ℝ)*(1-1/2)⁻¹=1/4 by norm_num] at hg
    exact hg
  rw [← tsum_mul_left]
  apply Summable.tsum_le_tsum _ (((summable_nat_add_iff _).mpr (converges f hf)).mul_left _) h.summable |>.trans_eq h.tsum_eq
  intro j
  simpa only [show 4*(2*k)=8*k by omega] using normalized_bound f hf (K:=2*k) (by omega) j

include hf in
lemma regroup :
    (∑' n : ℕ, 1/((S (n+2)).factorial : ℝ)) = ∑' j : ℕ, f j := by
  classical
  let g (n : ℕ) : ℝ := 1/((S (n+2)).factorial : ℝ)
  let U (m : ℕ) := (range m.factorial).filter fun i => i+2 ∣ m.factorial
  have mem (i m : ℕ) : i ∈ U m ↔ i+2 ∣ m.factorial := by
    refine ⟨fun h => (mem_filter.mp h).2, fun hd => mem_filter.mpr ⟨mem_range.mpr ?_,hd⟩⟩
    have := Nat.le_of_dvd (Nat.factorial_pos _) hd
    omega
  have card (m : ℕ) : (U m).card+1=m.factorial.divisors.card := by
    have eq : (U m).image (fun i => i+2) = m.factorial.divisors.erase 1 := by
      ext d
      simp only [mem_image,mem_erase,Nat.mem_divisors]
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact ⟨by omega,(mem _ _).mp hi,Nat.factorial_ne_zero _⟩
      · rintro ⟨hne,hd,_⟩
        have pos := Nat.pos_of_dvd_of_pos hd (Nat.factorial_pos m)
        have he : d-2+2=d := by omega
        exact ⟨d-2,(mem _ _).mpr (he ▸ hd),he⟩
    have eqc := congrArg Finset.card eq
    rw [card_image_of_injective _ (by intro i j h; change i+2=j+2 at h; omega)] at eqc
    have one : 1 ∈ m.factorial.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,Nat.factorial_ne_zero _⟩
    have := card_erase_add_one one
    omega
  have prefixSum (m : ℕ) : ∑ i ∈ U m, g i = ∑ j ∈ range m, f j := by
    induction m with
    | zero => simp [U]
    | succ m ih =>
      have sub : U m ⊆ U (m+1) := fun i hi => (mem _ _).mpr (((mem _ _).mp hi).trans
        (Nat.factorial_dvd_factorial (by omega)))
      have val : ∀ i ∈ U (m+1) \ U m, S (i+2)=m+1 := by
        intro i hi
        obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
        have iff₁ := level_iff (d:=i+2) (m:=m+1) (by omega)
        have iff₂ := level_iff (d:=i+2) (m:=m) (by omega)
        rw [mem] at h₁ h₂
        omega
      have cnt : (U (m+1) \ U m).card = (m+1).factorial.divisors.card-m.factorial.divisors.card := by
        have := card_sdiff_add_card_eq_card sub
        have := card m
        have := card (m+1)
        omega
      have block : ∑ i ∈ U (m+1) \ U m, g i = f m := by
        rw [sum_congr rfl (fun i hi => show g i = 1/((m+1).factorial : ℝ) by simp [g,val i hi]),
          sum_const,nsmul_eq_mul,cnt,hf]
        ring
      rw [← sum_sdiff sub,block,ih,sum_range_succ]
      ring
  have covers (s : Finset ℕ) (m : ℕ) (hm : s.sup id+2 ≤ m) : s ⊆ U m := by
    intro i hi
    have := le_sup (f:=id) hi
    exact (mem _ _).mpr (Nat.dvd_factorial (by omega) (by change i ≤ s.sup id at this; omega))
  have nonneg (j : ℕ) : 0≤f j := by rw [hf]; positivity
  have hg : Summable g := summable_of_sum_le (fun i => by dsimp [g]; positivity)
    (c:=∑' j, f j) (fun s => calc
      ∑ i ∈ s, g i ≤ ∑ i ∈ U (s.sup id+2), g i := sum_le_sum_of_subset_of_nonneg (covers _ _ le_rfl)
        (fun _ _ _ => by dsimp [g]; positivity)
      _ = _ := prefixSum _
      _ ≤ _ := (converges f hf).sum_le_tsum _ (fun i _ => nonneg i))
  have ht : Tendsto U atTop atTop := tendsto_atTop.mpr (fun s => eventually_atTop.mpr ⟨s.sup id+2,covers s⟩)
  have hlim : Tendsto (fun m => ∑ i ∈ U m, g i) atTop (𝓝 (∑' i, g i)) := hg.hasSum.comp ht
  simp_rw [prefixSum] at hlim
  exact tendsto_nhds_unique hlim (converges f hf).hasSum.tendsto_sum_nat

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a048799.main := by
  intro early mid
  let f (j : ℕ) : ℝ := (((j+1).factorial.divisors.card-j.factorial.divisors.card : ℕ) : ℝ) / (j+1).factorial
  rw [regroup f (fun _ => rfl)]
  rintro ⟨q,hq⟩
  obtain ⟨K,hK⟩ := mid
  obtain ⟨k,hk,z,l,u⟩ := early (max (max K q.den) 8)
  have den := Nat.dvd_factorial q.pos (show q.den≤2*k by omega)
  obtain ⟨v,hv⟩ := den
  have integer : ((2*k).factorial : ℝ) * (∑' j, f j) = (v : ℝ)*q.num := by
    rw [← hq,Rat.cast_def,hv]
    push_cast
    field_simp
  have tail := far_tail f (fun _ => rfl) (k:=k) (by omega)
  have block := hK k (by omega)
  change ((2*k).factorial : ℝ)*∑ j ∈ Ico (3*k) (8*k), f j ≤ _ at block
  change _ ≤ ((2*k).factorial : ℝ)*∑ j ∈ range (3*k), f j at l
  change ((2*k).factorial : ℝ)*∑ j ∈ range (3*k), f j ≤ _ at u
  have split := (converges f (fun _ => rfl)).sum_add_tsum_nat_add (8*k)
  rw [← sum_range_add_sum_Ico f (show 3*k≤8*k by omega)] at split
  have equality := congrArg (fun x : ℝ => ((2*k).factorial : ℝ)*x) split
  simp only [mul_add] at equality
  rw [integer] at equality
  have nonneg (i : ℕ) : 0≤f i := by dsimp [f]; positivity
  have bpos : 0 ≤ ((2*k).factorial : ℝ)*∑ j ∈ Ico (3*k) (8*k), f j :=
    mul_nonneg (by positivity) (sum_nonneg (fun i _ => nonneg i))
  have tpos : 0 ≤ ((2*k).factorial : ℝ)*(∑' j, f (j+8*k)) :=
    mul_nonneg (by positivity) (tsum_nonneg (fun i => nonneg _))
  have high : (z : ℝ)<(v : ℝ)*q.num := by linarith
  have low : (v : ℝ)*q.num < (z : ℝ)+1 := by linarith
  have hi' : z < (v : ℤ)*q.num := by exact_mod_cast high
  have lo' : (v : ℤ)*q.num < z+1 := by exact_mod_cast low
  omega

end OMA.R_oeis_a048799_R1
