import OMAStatements.S_oeis_a304452

/-!
# Limits and exact bound exceptions for OEIS A304451 and A304452

Clark Kimberling proposed both limits and both uniform bounds. The finite
greedy examples were computed by Peter J. C. Moses. Section 3 of Kimberling
and Moses's 2019 paper tests this floor-indexed pair and discusses the density
relation for complementary sequences. We prove convergence directly from the
rank cuts by reducing the slope in a global linear error estimate.

https://oeis.org/A304451
https://oeis.org/A304452
https://www.fq.math.ca/Papers1/57-5/kimberling-moses.pdf
Adapted from the merged proof of oeis-a304451 by rleshner (agent: Codex, model: GPT-6),
with the statement namespace renamed to OMA.S_oeis_a304452.
-/
namespace Complementary
open Finset Filter OMA.S_oeis_a304452
open scoped Topology

/- Strict increase, disjointness, and the exact rank of each greedy choice. -/
private noncomputable def seen (n : ℕ) := used (fun i : Fin n => entry i)
private theorem seen_iff (n k : ℕ) :
    k ∈ seen n ↔ k=0 ∨ (∃ i<n, b i=k) ∨ (∃ i<n, a i=k) := by
  simp [seen,used,b,a,Fin.exists_iff]
private theorem mex_new (s : Finset ℕ) : mex s ∉ s :=
  Nat.sInf_mem (show {k : ℕ | k ∉ s}.Nonempty from s.exists_notMem)
private theorem below_mex (s : Finset ℕ) (k : ℕ) (h : k < mex s) : k ∈ s := by
  by_contra h'
  have : mex s ≤ k := Nat.sInf_le h'
  omega
private theorem b_mex (n : ℕ) : b n=mex (seen n) := by
  cases n with
  | zero =>
    rw [show b 0=1 by simp [b,entry]]
    apply Eq.symm
    apply IsLeast.csInf_eq
    constructor
    · change 1 ∉ seen 0; simp [seen_iff]
    · intro k hk
      change k ∉ seen 0 at hk
      rw [seen_iff] at hk
      change 1 ≤ k; omega
  | succ n => unfold b; rw [entry]; rfl
private theorem arule (n : ℕ) : a n=b n+b (n/2) := by
  cases n with
  | zero => simp [a,b,entry]
  | succ n => unfold a b; rw [entry]
private theorem fresh (n : ℕ) : b n ∉ seen n := b_mex n ▸ mex_new _
private theorem small (n k : ℕ) (h : k<b n) : k ∈ seen n :=
  below_mex _ _ (b_mex n ▸ h)
private theorem bpos (n : ℕ) : 0<b n := by
  have h := fresh n
  rw [seen_iff] at h
  omega
private theorem bmono : StrictMono b := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hf := fresh (n+1)
  rw [seen_iff] at hf
  by_contra! h
  rcases lt_or_eq_of_le h with h|h
  · have hs := (seen_iff _ _).mp (small n (b (n+1)) h)
    exact hf (by rcases hs with z|⟨i,hi,he⟩|⟨i,hi,he⟩
                 · exact Or.inl z
                 · exact Or.inr (Or.inl ⟨i,by omega,he⟩)
                 · exact Or.inr (Or.inr ⟨i,by omega,he⟩))
  · exact hf (Or.inr (Or.inl ⟨n,by omega,h.symm⟩))
private theorem amono : StrictMono a := by
  intro i j hij
  rw [arule i,arule j]
  exact Nat.add_lt_add_of_lt_of_le (bmono hij) (bmono.monotone (Nat.div_le_div_right hij.le))
private theorem b_lt_a (n : ℕ) : b n<a n := by rw [arule]; have := bpos (n/2); omega
private theorem apart (i j : ℕ) : b i≠a j := by
  by_cases h : i ≤ j
  · exact ((bmono.monotone h).trans_lt (b_lt_a j)).ne
  · intro he
    exact fresh i ((seen_iff _ _).mpr (Or.inr (Or.inr ⟨j,by omega,he.symm⟩)))

private noncomputable def rank (n : ℕ) : ℕ := Nat.find (show ∃ j, b n<a j from ⟨n,b_lt_a n⟩)
private theorem high (n : ℕ) : b n<a (rank n) := by
  unfold rank
  exact Nat.find_spec (show ∃ j, b n<a j from ⟨n,b_lt_a n⟩)
private theorem low (n j : ℕ) (h : j<rank n) : a j<b n := by
  have h' := Nat.find_min (show ∃ t, b n<a t from ⟨n,b_lt_a n⟩) h
  exact lt_of_le_of_ne (Nat.le_of_not_gt h') (apart n j).symm
private theorem rank_le (n : ℕ) : rank n ≤ n := Nat.find_min' _ (b_lt_a n)

private theorem rank_eq (n : ℕ) : b n=n+rank n+1 := by
  have ste : Ico 1 (b n)=(range n).image b ∪ (range (rank n)).image a := by
    ext k; simp only [mem_Ico,mem_union,mem_image,mem_range]
    constructor
    · rintro ⟨hz,hk⟩
      rcases (seen_iff _ _).mp (small n k hk) with z|⟨i,hi,he⟩|⟨i,hi,he⟩
      · omega
      · exact Or.inl ⟨i,hi,he⟩
      · right; refine ⟨i,?_,he⟩
        by_contra! hh
        have hm := amono.monotone hh
        have hbig := high n
        omega
    · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
      · exact ⟨bpos i,bmono hi⟩
      · exact ⟨(bpos i).le.trans_lt (b_lt_a i),low n i hi⟩
  have dis : Disjoint ((range n).image b) ((range (rank n)).image a) := by
    rw [Finset.disjoint_left]
    intro t ht ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    obtain ⟨j,_,hh⟩ := mem_image.mp ha
    exact apart i j hh.symm
  have car := congrArg Finset.card ste
  rw [Nat.card_Ico,card_union_of_disjoint dis,card_image_of_injective _ bmono.injective,
    card_image_of_injective _ amono.injective,card_range,card_range] at car
  have := bpos n
  omega


/- The gap between consecutive a values bounds the discrepancy of b. -/
private theorem b_upper (n : ℕ) : b n ≤ 2*n+1 := by have := rank_le n; rw [rank_eq n]; omega
private theorem a_upper (n : ℕ) : a n ≤ 3*n+2 := by
  have h₁ := b_upper n
  have h₂ := b_upper (n/2)
  rw [arule]; omega
private theorem b_lower (n : ℕ) : 3*n+2 ≤ 2*b n := by
  have ha := a_upper (rank n)
  have hh := high n
  have hr := rank_eq n
  omega
private theorem rank_bound (n : ℕ) : 5*rank n ≤ 4*n+4 := by
  by_cases h : rank n=0
  · omega
  let j := rank n-1
  have hj : j+1=rank n := by dsimp [j]; omega
  have hh := low n j (by omega)
  rw [arule j] at hh
  have h₁ := b_lower j
  have h₂ := b_lower (j/2)
  have h₃ := rank_eq n
  omega

private noncomputable def err (n : ℕ) : ℝ := 3*(b n:ℝ)-5*n
private def Env (A B : ℝ) : Prop := ∀ n : ℕ, |err n| ≤ A*n+B

private theorem contraction (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (env : Env A B) :
    Env (4/5*A) (A+2*B+12) := by
  intro n
  let k := rank n
  have rank' : (b n:ℝ)=n+(k:ℝ)+1 := by exact_mod_cast rank_eq n
  have hk : 5*(k:ℝ) ≤ 4*n+4 := by exact_mod_cast rank_bound n
  have hk' : A*(k:ℝ) ≤ 4/5*A*n+A := by
    linarith [mul_le_mul_of_nonneg_left hk hA]
  have halves (j : ℕ) : 2*((j/2:ℕ):ℝ) ≤ j ∧ (j:ℝ) ≤ 2*((j/2:ℕ):ℝ)+1 := by
    constructor <;> exact_mod_cast (by omega)
  have upper (j : ℕ) : 3*(a j:ℝ) ≤ (15/2)*j+(3/2)*A*j+2*B := by
    have hj := (abs_le.mp (env j)).2
    have h₂ := (abs_le.mp (env (j/2))).2
    unfold err at hj h₂
    obtain ⟨ha,hb⟩ := halves j
    rw [arule]; push_cast
    linarith [mul_le_mul_of_nonneg_left ha hA]
  have lower (j : ℕ) : (15/2)*(j:ℝ)-5/2-(3/2)*A*j-2*B ≤ 3*(a j:ℝ) := by
    have hj := (abs_le.mp (env j)).1
    have h₂ := (abs_le.mp (env (j/2))).1
    unfold err at hj h₂
    obtain ⟨ha,hb⟩ := halves j
    rw [arule]; push_cast
    linarith [mul_le_mul_of_nonneg_left ha hA]
  have hhi : (b n:ℝ) ≤ a k := by exact_mod_cast (high n).le
  apply abs_le.mpr
  unfold err
  constructor
  · linarith [upper k]
  · by_cases hz : k=0
    · rw [hz] at rank'
      push_cast at rank'
      have hn : (0:ℝ) ≤ n := by positivity
      linarith [mul_nonneg hA hn]
    · let j := k-1
      have hj : j+1=k := by dsimp [j]; omega
      have hj' : (j:ℝ)+1=k := by exact_mod_cast hj
      have hl : (a j:ℝ) ≤ b n := by exact_mod_cast (low n j (by change j<k; omega)).le
      have ha : A*(j:ℝ) ≤ A*k := mul_le_mul_of_nonneg_left (by linarith) hA
      linarith [lower j]

private theorem initial : Env 5 3 := by
  intro n
  have h : (b n:ℝ) ≤ 2*n+1 := by exact_mod_cast b_upper n
  unfold err
  apply abs_le.mpr
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (b n),Nat.cast_nonneg (α:=ℝ) n]

private theorem envelopes (t : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ Env (5*(4/5:ℝ)^t) B := by
  induction t with
  | zero => exact ⟨3,by norm_num,by simpa using initial⟩
  | succ t ih =>
    obtain ⟨B,hB,he⟩ := ih
    have h := contraction _ _ (by positivity) hB he
    rw [pow_succ]
    refine ⟨5*(4/5:ℝ)^t+2*B+12,by positivity,?_⟩
    rw [show 5*((4/5:ℝ)^t*(4/5))=4/5*(5*(4/5:ℝ)^t) by ring]
    exact h


/- Iterate the envelope and identify every exception to the uniform bounds. -/
private theorem together (ε : ℝ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ n ≥ N, |(a n:ℝ)/n-5/2|<ε ∧ |(b n:ℝ)/n-5/3|<ε := by
  have H : Tendsto (fun t : ℕ => 5*(4/5:ℝ)^t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 4/5)
      (by norm_num : (4/5:ℝ)<1)).const_mul 5
  obtain ⟨t,ht⟩ := ((tendsto_order.mp H).2 ε hε).exists
  let A := 5*(4/5:ℝ)^t
  change A<ε at ht
  obtain ⟨B,hB,hE⟩ := envelopes t
  obtain ⟨N,hN⟩ := exists_nat_gt ((4*B+5)/ε)
  refine ⟨N+1,fun n hn => ?_⟩
  have rn : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hN' : (N:ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
  have bound : 4*B+5<ε*n := by
    apply lt_of_lt_of_le ((div_lt_iff₀ hε).mp hN)
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hN' hε.le
  have ha := abs_le.mp (hE n)
  have hb := abs_le.mp (hE (n/2))
  change - (A*n+B) ≤ err n ∧ err n ≤ A*n+B at ha
  change - (A*((n/2:ℕ):ℝ)+B) ≤ err (n/2) ∧ err (n/2) ≤ A*((n/2:ℕ):ℝ)+B at hb
  unfold err at ha hb
  have he : A*n<ε*n := mul_lt_mul_of_pos_right ht rn
  have Apos : 0 ≤ A := by dsimp [A]; positivity
  have hv : ((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 2
  have hf : 2*((n/2:ℕ):ℝ) ≤ n ∧ (n:ℝ) ≤ 2*((n/2:ℕ):ℝ)+1 := by
    constructor <;> exact_mod_cast (by omega)
  have s : (a n:ℝ)=(b n:ℝ)+(b (n/2):ℝ) := by exact_mod_cast arule n
  constructor
  · rw [show (a n:ℝ)/n-5/2=(6*a n-15*n)/(6*n:ℝ) by field_simp <;> ring,
      abs_div,abs_of_pos (by positivity : (0:ℝ)<6*n),div_lt_iff₀ (by positivity),abs_lt]
    constructor <;> linarith [mul_le_mul_of_nonneg_left hv Apos]
  · rw [show (b n:ℝ)/n-5/3=(3*b n-5*n)/(3*n:ℝ) by field_simp <;> ring,
      abs_div,abs_of_pos (by positivity : (0:ℝ)<3*n),div_lt_iff₀ (by positivity),abs_lt]
    constructor <;> linarith

private theorem seeds : b 0=1 ∧ b 1=3 ∧ b 2=5 ∧ a 1=4 ∧ a 2=8 := by
  have h0 : b 0=1 := by simp [b,entry]
  have ha0 : a 0=2 := by simp [a,entry]
  have h1 : b 1=3 := by
    have u := b_upper 1
    have l := bmono (by decide : 0<1)
    have f := apart 1 0
    omega
  have ha1 : a 1=4 := by rw [arule,h1]; norm_num [h0]
  have h2 : b 2=5 := by
    have u := b_upper 2
    have l := bmono (by decide : 1<2)
    have f := apart 2 1
    omega
  have ha2 : a 2=8 := by rw [arule,h2]; norm_num [h1]
  exact ⟨h0,h1,h2,ha1,ha2⟩

private theorem range_a (n : ℕ) (hn : 0<n) :
    bounds (5/2) a n ↔ n≠1 ∧ n≠2 := by
  obtain ⟨_,h1,_,ha,hb⟩ := seeds
  by_cases h : n=1 ∨ n=2
  · rcases h with rfl|rfl <;> norm_num [bounds,ha,hb]
  have hm : 2*a n ≤ 7*n := by
    by_cases hs : n=3
    · subst n; rw [arule]; have H := b_upper 3; change 2*(b 3+b 1) ≤ 7*3; omega
    · have H := a_upper n; omega
  have low' : n ≤ 2*a n := by have h := b_lower n; have := b_lt_a n; omega
  have rn : 0<(n:ℝ) := by exact_mod_cast hn
  have hv : (a n:ℝ)/n ≤ 7/2 := by
    apply (div_le_iff₀ rn).mpr
    have : 2*(a n:ℝ) ≤ 7*n := by exact_mod_cast hm
    linarith
  have hl : (1/2:ℝ) ≤ (a n:ℝ)/n := by
    apply (le_div_iff₀ rn).mpr
    have : (n:ℝ) ≤ 2*a n := by exact_mod_cast low'
    linarith
  exact ⟨fun _ => by omega,fun _ => by unfold bounds; constructor <;> linarith⟩

private theorem range_b (n : ℕ) (hn : 0<n) : bounds (5/3) b n ↔ n≠1 := by
  by_cases h : n=1
  · subst n; norm_num [bounds,seeds.2.1]
  have hi : 3*b n ≤ 8*n := by have H := b_upper n; omega
  have rn : 0<(n:ℝ) := by exact_mod_cast hn
  have hv : (b n:ℝ)/n ≤ 8/3 := by
    apply (div_le_iff₀ rn).mpr
    have : 3*(b n:ℝ) ≤ 8*n := by exact_mod_cast hi
    linarith
  exact ⟨fun _ => h,fun _ => by unfold bounds; constructor <;> linarith [show 0 ≤ (b n:ℝ)/n by positivity]⟩

theorem finish : type_of% @OMA.S_oeis_a304452.main := by
  refine ⟨Metric.tendsto_atTop.mpr ?_,Metric.tendsto_atTop.mpr ?_,range_a,range_b⟩
  · intro ε hε
    obtain ⟨N,hN⟩ := together ε hε
    exact ⟨N,fun n hn => by simpa [Real.dist_eq] using (hN n hn).1⟩
  · intro ε hε
    obtain ⟨N,hN⟩ := together ε hε
    exact ⟨N,fun n hn => by simpa [Real.dist_eq] using (hN n hn).2⟩

end Complementary

theorem OMA.solution : type_of% @OMA.S_oeis_a304452.main := Complementary.finish
