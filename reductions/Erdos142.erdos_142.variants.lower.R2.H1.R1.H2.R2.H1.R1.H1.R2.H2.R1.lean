import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2

/-!
# Localizing the dense triple-rich covering problem

Split (2u,4u] at 3u for dyadic u and reuse three palettes cyclically.
The gluing statement H1 is unconditional. Its factor three is attained
for one local color even on a four-progression-free nine-point set.
The theorem three_palettes proves H1 below.
Only shells above the parent alteration bound need a new estimate in H2.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2_H2_R1

open Finset Filter
open scoped Classical

/-- A uniform c-color cover on each dyadic shell glues with three palettes. -/
def H1 : Prop :=
  ∀ (N c : ℕ) (S : Finset ℕ), 0 < c → S ⊆ Icc 1 N →
    (∀ j : ℕ, ∃ B : Fin c → Finset ℕ,
      S ∩ Ioc (2*2^j) (4*2^j) ⊆ univ.biUnion B ∧
      ∀ i, (B i : Set ℕ).IsAPOfLengthFree 3) →
    ∃ C : Fin (3*c) → Finset ℕ, S ⊆ univ.biUnion C ∧
      ∀ i, C i ⊆ S ∧ (C i : Set ℕ).IsAPOfLengthFree 3

/-- The remaining cover estimate concerns a single shell with too many triples
for the alteration theorem. The color budget uses the density of the whole set. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ,
    S ⊆ Icc 1 N → (S : Set ℕ).IsAPOfLengthFree 4 → N < S.card^2 →
    N^2 < ((S.powersetCard 3).filter (fun A => ∃ a d : ℕ, 0 < d ∧ A = {a,a+d,a+2*d})).card*S.card^2 →
    let k := (N/S.card).sqrt + 1
    ∀ j : ℕ, let T := S ∩ Ioc (2*2^j) (4*2^j)
      k^3*(k+1) < 2*((T.powersetCard 3).filter (fun A => ∃ a d : ℕ, 0 < d ∧ A = {a,a+d,a+2*d})).card →
      ∃ B : Fin ((K+2)*k) → Finset ℕ, T ⊆ univ.biUnion B ∧
        ∀ i, (B i : Set ℕ).IsAPOfLengthFree 3

theorem pad {m c : ℕ} {T : Finset ℕ} (h : m ≤ c) (pos : 0 < m)
    (C : Fin m → Finset ℕ) (cover : T ⊆ univ.biUnion C)
    (free : ∀ i, (C i : Set ℕ).IsAPOfLengthFree 3) :
    ∃ B : Fin c → Finset ℕ, T ⊆ univ.biUnion B ∧ ∀ i, (B i : Set ℕ).IsAPOfLengthFree 3 := by
  let f (i : Fin c) : Fin m := ⟨i.val % m, Nat.mod_lt _ pos⟩
  refine ⟨fun i => C (f i), ?_, fun i => free _⟩
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp (cover hx)
  let j : Fin c := ⟨i.val,lt_of_lt_of_le i.isLt h⟩
  have e : f j = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  exact mem_biUnion.mpr ⟨j,mem_univ _,by rwa [e]⟩

/-- For three points x,y,z in increasing order, the top interval must
contain y since z ≤ 2y. If x lay below that interval, then x+z < 2y. -/
private theorem triple_confinement (L U : ℕ → ℕ)
    (gaps : ∀ i j, i < j → 2*U i ≤ L j ∧ U j+U i ≤ 2*L j)
    (x d : ℕ) (a : ℕ → ℕ)
    (mem : ∀ i < 3, L (a i) < x+i*d ∧ x+i*d ≤ U (a i)) :
    ∀ i < 3, a i = a 0 := by
  have h0 := mem 0 (by decide)
  have h1 := mem 1 (by decide)
  have h2 := mem 2 (by decide)
  simp only [zero_mul,add_zero,one_mul] at h0 h1 h2
  have o01 : a 0 ≤ a 1 := by
    by_contra! h
    have := (gaps _ _ h).1
    omega
  have top : a 2 = a 1 := by
    rcases lt_trichotomy (a 2) (a 1) with h | h | h
    · have := (gaps _ _ h).1
      omega
    · exact h
    · have := (gaps _ _ h).1
      omega
  rw [top] at h2
  have base : a 1 = a 0 := by
    rcases o01.eq_or_lt with eq | lt
    · exact eq.symm
    · have := (gaps _ _ lt).2
      omega
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl | rfl | rfl
  · rfl
  · exact base
  · exact top.trans base

private theorem cut_exists : ∃ f : ℕ → ℕ, f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 2 ∧
    (∀ j, f (2*j+2) = 2*2^j) ∧ (∀ j, f (2*j+3) = 3*2^j) ∧
    (∀ i j, i+3 ≤ j → 2*f (i+1) ≤ f j ∧ f (j+1)+f (i+1) ≤ 2*f j) := by
  let f (n : ℕ) : ℕ := if n < 2 then n else (2+(n-2)%2)*2^((n-2)/2)
  have evenC (j : ℕ) : f (2*j+2) = 2*2^j := by
    simp only [f,if_neg (show ¬2*j+2<2 by omega),show (2*j+2-2)%2=0 by omega,
      show (2*j+2-2)/2=j by omega,add_zero]
  have oddC (j : ℕ) : f (2*j+3) = 3*2^j := by
    simp only [f,if_neg (show ¬2*j+3<2 by omega),show (2*j+3-2)%2=1 by omega,
      show (2*j+3-2)/2=j by omega]
  have step (n : ℕ) : f n < f (n+1) ∧ (2 ≤ n → 2*f (n+1) ≤ 3*f n) := by
    match n with
    | 0 | 1 => decide
    | m+2 =>
      let j := m/2
      rcases (show m=2*j ∨ m=2*j+1 by dsimp [j]; omega) with h | h
      · rw [h,evenC,show 2*j+2+1=2*j+3 by omega,oddC]
        have := Nat.two_pow_pos j
        omega
      · rw [h,show 2*j+1+2=2*j+3 by omega,oddC,show 2*j+3+1=2*(j+1)+2 by omega,evenC,pow_succ]
        have := Nat.two_pow_pos j
        omega
  have twice (n : ℕ) : 2*f (n+1) ≤ f (n+3) := by
    match n with
    | 0 => decide
    | m+1 =>
      let j := m/2
      rcases (show m=2*j ∨ m=2*j+1 by dsimp [j]; omega) with h | h
      · rw [h,show 2*j+1+1=2*j+2 by omega,evenC,show 2*j+1+3=2*(j+1)+2 by omega,evenC,pow_succ]
        omega
      · rw [h,show 2*j+1+1+1=2*j+3 by omega,oddC,show 2*j+1+1+3=2*(j+1)+3 by omega,oddC,pow_succ]
        omega
  refine ⟨f,rfl,rfl,rfl,evenC,oddC,?_⟩
  intro i j gap
  have mono := (strictMono_nat_of_lt_succ (fun n => (step n).1)).monotone
  have far := (twice i).trans (mono gap)
  have ratio := (step j).2 (by omega)
  exact ⟨far,by omega⟩

/-- If three successive half-shells separate two uses of a color, a
three-term progression of that color lies wholly in a single half-shell. -/
private theorem every_third_half_free (halfCut : ℕ → ℕ)
    (gapBounds : ∀ i j, i+3 ≤ j → 2*halfCut (i+1) ≤ halfCut j ∧
      halfCut (j+1)+halfCut (i+1) ≤ 2*halfCut j) (p : ℕ) (V : ℕ → Set ℕ)
    (inside : ∀ j x, x ∈ V j → halfCut (3*j+p) < x ∧ x ≤ halfCut (3*j+p+1))
    (free : ∀ j, (V j).IsAPOfLengthFree 3) : (⋃ j, V j).IsAPOfLengthFree 3 := by
  intro T hT prog
  obtain ⟨x,d,card,desc⟩ := prog
  have mem (i : ℕ) (hi : i < 3) : x+i*d ∈ T := by
    rw [desc]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  have existsLabel (i : ℕ) (hi : i < 3) : ∃ j, x+i*d ∈ V j := Set.mem_iUnion.mp (hT (mem i hi))
  choose! label hl using existsLabel
  have same := triple_confinement (fun j : ℕ => halfCut (3*j+p))
    (fun j => halfCut (3*j+p+1)) (fun i j h => gapBounds _ _ (by omega))
    x d label (fun i hi => inside _ _ (hl i hi))
  apply free (label 0) T _ ⟨x,d,card,desc⟩
  intro y hy
  rw [desc] at hy
  obtain ⟨i,hi,rfl⟩ := hy
  have lt : i < 3 := by exact_mod_cast hi
  simpa [same i lt] using hl i lt

/-- Three palettes suffice on an arbitrary finite positive set. The first
two points join the same cycle of half-shells. -/
theorem three_palettes : H1 := by
  classical
  intro N c A hc hA shells
  choose B cov free using shells
  have localCover (j x : ℕ) (hx : x ∈ A) (h : 2*2^j < x ∧ x ≤ 4*2^j) :
      ∃ i, x ∈ B j i := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (cov j (Finset.mem_inter.mpr ⟨hx,Finset.mem_Ioc.mpr h⟩))
    exact ⟨i,hi⟩
  obtain ⟨halfCut,cut0,cut1,cut2,evenCut,oddCut,gapBounds⟩ := cut_exists
  let band (n : ℕ) : Set ℕ := Set.Ioc (halfCut n) (halfCut (n+1))
  let slice (n : ℕ) (i : Fin c) : Set ℕ :=
    if n < 2 then {n+1} else band n ∩ B ((n-2)/2) i
  have valid (n : ℕ) (i : Fin c) : (slice n i).IsAPOfLengthFree 3 := by
    dsimp only [slice]
    split_ifs with h
    · intro T sub prog
      have he := Set.encard_mono sub
      change ENat.card T ≤ _ at he
      rw [prog.card,Set.encard_singleton] at he
      exact he
    · exact fun T sub => free _ i T (fun _ hz => (sub hz).2)
  have loc (n : ℕ) (i : Fin c) {x : ℕ} (hx : x ∈ slice n i) : x ∈ band n := by
    by_cases h : n < 2
    · have eq : x = n+1 := by simpa only [slice,if_pos h,Set.mem_singleton_iff] using hx
      subst x
      rcases (by omega : n=0 ∨ n=1) with rfl | rfl <;> norm_num [band,cut0,cut1,cut2]
    · exact ((show x ∈ band n ∩ B ((n-2)/2) i from by simpa only [slice,if_neg h] using hx)).1
  have covered (x : ℕ) (hx : x ∈ A) : ∃ n i, x ∈ slice n i := by
    have pos := (Finset.mem_Icc.mp (hA hx)).1
    by_cases sm : x ≤ 2
    · refine ⟨x-1,⟨0,hc⟩,?_⟩
      simp only [slice,if_pos (show x-1 < 2 by omega),Set.mem_singleton_iff]; omega
    have upper : ∃ j : ℕ, x ≤ 4*2^j := ⟨x, by have := Nat.lt_two_pow_self (n:=x); omega⟩
    let j := Nat.find upper
    have hi : x ≤ 4*2^j := Nat.find_spec upper
    have lo : 2*2^j < x := by
      cases h : j with
      | zero => simpa using (show 2 < x by omega)
      | succ i =>
        have prev := Nat.find_min upper (show i < j by omega)
        rw [pow_succ]; omega
    obtain ⟨i,hB⟩ := localCover j x hx ⟨lo,hi⟩
    by_cases low : x ≤ 3*2^j
    · refine ⟨2*j+2,i,?_⟩
      simp only [slice,show ¬ 2*j+2<2 by omega,if_false,show (2*j+2-2)/2=j by omega,
        Set.mem_inter_iff,band,Set.mem_Ioc,evenCut,show 2*j+2+1=2*j+3 by omega,oddCut]
      exact ⟨⟨lo,low⟩,hB⟩
    · refine ⟨2*j+3,i,?_⟩
      simp only [slice,show ¬ 2*j+3<2 by omega,if_false,show (2*j+3-2)/2=j by omega,
        Set.mem_inter_iff,band,Set.mem_Ioc,oddCut,show 2*j+3+1=2*(j+1)+2 by omega,evenCut,pow_succ]
      exact ⟨⟨by omega,by omega⟩,hB⟩
  let piece (p : Fin 3 × Fin c) : Set ℕ := ⋃ j, slice (3*j+p.1.val) p.2
  let C (i : Fin (3*c)) := A.filter (fun x => x ∈ piece (finProdFinEquiv.symm i))
  refine ⟨C,?_,?_⟩
  · intro x hx
    obtain ⟨n,i,hi⟩ := covered x hx
    let p : Fin 3 × Fin c := (⟨n%3,Nat.mod_lt _ (by decide)⟩,i)
    refine Finset.mem_biUnion.mpr ⟨finProdFinEquiv p,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,?_⟩⟩
    rw [Equiv.symm_apply_apply]
    exact Set.mem_iUnion.mpr ⟨n/3,by change x ∈ slice (3*(n/3)+n%3) i; rwa [Nat.div_add_mod]⟩
  · intro i
    let p := finProdFinEquiv.symm i
    have ok : (piece p).IsAPOfLengthFree 3 :=
      every_third_half_free halfCut gapBounds _ _ (fun j x h => loc _ _ h) (fun j => valid _ _)
    exact ⟨Finset.filter_subset _ _,fun T sub => ok T (fun _ hz => (Finset.mem_filter.mp (sub hz)).2)⟩


theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2.H2 := by
  rintro glue ⟨K,eventual⟩
  let M := 6*(K+2)
  refine ⟨(M:ℝ)+2,by linarith [Nat.cast_nonneg (α:=ℝ) M],?_⟩
  filter_upwards [eventual] with N localEstimate
  intro S hS four dense many
  have hm : 0 < S.card := by
    by_contra! hn
    have hz : S.card = 0 := by omega
    simp [hz] at dense
  have leN : S.card ≤ N := by simpa using Finset.card_le_card hS
  let t := (N/S.card).sqrt
  let k := t+1
  have posT : 0 < t := Nat.sqrt_pos.mpr ((Nat.le_div_iff_mul_le hm).mpr (by simpa using leN))
  have lo : t^2*S.card ≤ N := (Nat.le_div_iff_mul_le hm).mp (Nat.sqrt_le' _)
  have hk : 0 < k := Nat.succ_pos _
  let c := (K+2)*k
  have hpad : k+k ≤ c := by dsimp [c]; rw [Nat.add_mul]; omega
  have all (j : ℕ) : ∃ B : Fin c → Finset ℕ,
      S ∩ Ioc (2*2^j) (4*2^j) ⊆ univ.biUnion B ∧
      ∀ i, (B i : Set ℕ).IsAPOfLengthFree 3 := by
    let T := S ∩ Ioc (2*2^j) (4*2^j)
    let P := (T.powersetCard 3).filter (fun A => ∃ a d : ℕ, 0 < d ∧ A = {a,a+d,a+2*d})
    by_cases sparse : 2*P.card ≤ k^3*(k+1)
    · obtain ⟨B,cov,good⟩ :=
        OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2.progression_cover T k hk sparse
      exact pad hpad (by omega) B cov (fun i => (good i).2)
    · exact localEstimate S hS four dense many j (Nat.lt_of_not_ge sparse)
  obtain ⟨C,cov,good⟩ := glue N c S (by omega) hS all
  have price : (3*c)^2*S.card ≤ M^2*N := by
    have size : k ≤ 2*t := by dsimp [k]; omega
    calc
      _ = (3*(K+2))^2*(k^2*S.card) := by dsimp [c]; ring
      _ ≤ (3*(K+2))^2*((2*t)^2*S.card) := by gcongr
      _ = M^2*(t^2*S.card) := by dsimp [M]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ lo
  refine ⟨3*c,C,cov,fun i => ⟨(good i).1.trans hS,(good i).2⟩,?_⟩
  have realPrice : ((3*c : ℕ):ℝ)^2*S.card ≤ (M:ℝ)^2*N := by exact_mod_cast price
  have const : (M:ℝ)^2 ≤ ((M:ℝ)+2)^3 := by
    nlinarith [sq_nonneg (M:ℝ), mul_nonneg (sq_nonneg (M:ℝ)) (Nat.cast_nonneg (α:=ℝ) M)]
  exact realPrice.trans (mul_le_mul_of_nonneg_right const (Nat.cast_nonneg N))

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2_H2_R1
