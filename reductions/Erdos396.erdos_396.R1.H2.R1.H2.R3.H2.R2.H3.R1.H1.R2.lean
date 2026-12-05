import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1
import Mathlib

/-!
# Power-scale stability of square-root smoothness in 18 consecutive factors

This addresses @sobrien032's PR #53419, including its attribution of the
earlier aligned-window obstruction and divisor-offset lemmas to Jiho Lee.
The proof reuses the parent's finite band_card estimate and Mathlib's
Chebyshev prime-counting bound. @neebs12's #70698 treats the fixed
square-root cutoff by inclusion-exclusion.

Put J = floor(log_2 N), w = floor(J/(8192 C)). If more than N/C endpoints
in [18,N) have all prime factors of their 18-term product at most 2^(J/2+w),
then for all sufficiently large N more than N/(2C) already have every prime
at most 2^(J/2-w). More than N/(2C) also satisfy the original moving cutoff
p^2 ≤ n. The exponent gap is a fixed positive number once C is fixed.

H1 is the uniform dyadic blocking estimate, proved below as dyadic_sieve.
H2 is the sole remaining window-density input at the *relaxed* cutoff.
Its equivalence to the parent is proved in relaxed_iff_original. The
existence of that density, and the original Erdős conjecture, remain open.
Mathematical derivation and Lean formalization: GPT-6.2 Astra via Codex.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R2
open Filter Finset
open scoped Classical

private def bad (N k j : ℕ) := (range N).filter (fun n => k≤n ∧
  ∃ p ∈ (2*2^j).primesLE, 2^j≤p ∧ p∣n.descFactorial k)

private abbrev ParentBand := ∀ N k A C : ℕ, 0<A →
    ((range N).filter (fun n => k≤n ∧ ∃ p ∈ (C*A).primesLE,
        A≤p ∧ p ∣ n.descFactorial k)).card ≤ k*(C*A).primeCounting*(N/A)

private lemma dyadic_counting :
    ∃ j₀ : ℕ, ∀ j≥j₀, j*(2^j).primeCounting ≤ 6*2^j := by
  have hπ := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<2)).eventually (Chebyshev.eventually_primeCounting_le (ε:=1) zero_lt_one)
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp hπ
  refine ⟨max j₀ 1,?_⟩
  intro j hj
  have jpos : 0<j := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right ..).trans hj)
  have hbase : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have lg : 0 < Real.log ((2:ℝ)^j) := by rw [Real.log_pow]; positivity
  have h := (le_div_iff₀ lg).mp (hj₀ j ((le_max_left ..).trans hj))
  have h4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num
  have c : Real.log 4 + 1 ≤ 6*Real.log 2 := by
    rw [h4]
    have := Real.log_two_gt_d9
    linarith
  have floor : ⌊(2:ℝ)^j⌋₊=(2:ℕ)^j := by
    rw [show (2:ℝ)^j = ((2^j:ℕ):ℝ) by norm_cast,Nat.floor_natCast]
  rw [floor,Real.log_pow] at h
  have goal : ((j:ℝ)*(Nat.primeCounting (2^j):ℝ))*Real.log 2 ≤ (6*(2:ℝ)^j)*Real.log 2 := by
    calc _ = (Nat.primeCounting (2^j):ℝ) * ((j:ℝ)*Real.log 2) := by ring
         _ ≤ (Real.log 4+1)*(2:ℝ)^j := h
         _ ≤ (6*Real.log 2)*(2:ℝ)^j := by gcongr
         _ = _ := by ring
  exact_mod_cast (le_of_mul_le_mul_right goal hbase)

/-- A dyadic block of large prime factors costs O(kN/j) uniformly in the
length N of the sample. Prime counting is applied at 2^(j+1). -/
private def Shell : Prop := ∃ j₀ : ℕ, ∀ N k j : ℕ, j₀≤j →
    (j+1)*((range N).filter (fun n => k≤n ∧
      ∃ p ∈ (2*2^j).primesLE, 2^j≤p ∧ p∣n.descFactorial k)).card ≤ 12*k*N

private theorem shell_bound (base : ParentBand) : Shell := by
  obtain ⟨j₀,hπ⟩ := dyadic_counting
  refine ⟨j₀,?_⟩
  intro N k j hj
  have hpc := hπ (j+1) (by omega)
  rw [pow_succ'] at hpc
  have cnt := base N k (2^j) 2 (by positivity)
  calc _ ≤ (j+1)*(k*(2*2^j).primeCounting*(N/2^j)) := Nat.mul_le_mul_left _ cnt
       _ = k*((j+1)*(2*2^j).primeCounting)*(N/2^j) := by ring
       _ ≤ k*(6*(2*2^j))*(N/2^j) := by gcongr
       _ = (12*k)*(2^j*(N/2^j)) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

private noncomputable def smooth (N j : ℕ) := (range N).filter fun n => 18≤n ∧
  ∀ p : ℕ, p.Prime → p∣n.descFactorial 18 → p ≤ 2^j

private noncomputable def actual (N : ℕ) := (range N).filter fun n => 18≤n ∧
  ∀ p : ℕ, p.Prime → p∣n.descFactorial 18 → p^2≤n



private lemma bands_cover (N a b : ℕ) :
    smooth N b ⊆ smooth N a ∪ (Icc a b).biUnion (bad N 18) := by
  intro n hn
  obtain ⟨hr,h18,hall⟩ := mem_filter.mp hn
  by_cases small : ∀ p : ℕ, p.Prime → p∣n.descFactorial 18 → p ≤ 2^a
  · exact mem_union_left _ (mem_filter.mpr ⟨hr,h18,small⟩)
  · push Not at small
    obtain ⟨p,hp,hd,ha⟩ := small
    let j := Nat.log 2 p
    have ja : a≤j := Nat.le_log_of_pow_le (by decide) ha.le
    have jb : j≤b := by
      have := Nat.log_mono_right (b:=2) (hall p hp hd)
      simpa [j] using this
    have hlow : 2^j ≤ p := Nat.pow_log_le_self 2 hp.ne_zero
    have hhigh : p ≤ 2*2^j := by simpa [j,pow_succ'] using (Nat.lt_pow_succ_log_self (by decide : 1<2) p).le
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨ja,jb⟩,
      mem_filter.mpr ⟨hr,h18,p,Nat.mem_primesLE.mpr ⟨hhigh,hp⟩,hlow,hd⟩⟩)

private lemma band_loss (shell : Shell) :
    ∃ j₀ : ℕ, ∀ N a b C : ℕ, j₀≤a → 0<a →
      4*C*216*(Icc a b).card ≤ a →
      4*C*((Icc a b).biUnion (bad N 18)).card ≤ N := by
  obtain ⟨j₀,hh⟩ := shell
  refine ⟨j₀,?_⟩
  intro N a b C ha apos room
  let I := Icc a b
  have per (j) (hj : j∈I) : a*(bad N 18 j).card ≤ 216*N := by
    have hja := (mem_Icc.mp hj).1
    have h := hh N 18 j (ha.trans hja)
    change (j+1)*(bad N 18 j).card ≤ 12*18*N at h
    exact le_trans (Nat.mul_le_mul_right _ (by omega)) h
  have total : a*(I.biUnion (bad N 18)).card ≤ I.card*(216*N) := calc
    _ ≤ a*(∑ j ∈ I, (bad N 18 j).card) := Nat.mul_le_mul_left a card_biUnion_le
    _ = ∑ j ∈ I, a*(bad N 18 j).card := Finset.mul_sum ..
    _ ≤ ∑ _ ∈ I, 216*N := sum_le_sum per
    _ = _ := by simp
  apply Nat.le_of_mul_le_mul_left (a:=4*C*(I.biUnion (bad N 18)).card) (b:=N) (c:=a) _ apos
  calc _ = (4*C)*(a*(I.biUnion (bad N 18)).card) := by ring
       _ ≤ (4*C)*(I.card*(216*N)) := Nat.mul_le_mul_left _ total
       _ = (4*C*216*I.card)*N := by ring
       _ ≤ _ := Nat.mul_le_mul_right _ room


private lemma lower_inside (N a : ℕ) : smooth N a ⊆ actual N ∪ range (2^(2*a)) := by
  intro n hn
  obtain ⟨hr,hn18,hp⟩ := mem_filter.mp hn
  by_cases low : n < 2^(2*a)
  · exact mem_union_right _ (mem_range.mpr low)
  · apply mem_union_left
    refine mem_filter.mpr ⟨hr,hn18,fun p hpr hd => ?_⟩
    calc p^2 ≤ (2^a)^2 := Nat.pow_le_pow_left (hp p hpr hd) 2
         _ = 2^(2*a) := by rw [←pow_mul,Nat.mul_comm a 2]
         _ ≤ n := by omega

private abbrev level (N : ℕ) := Nat.log 2 N
private abbrev width (N C : ℕ) := level N / (8192*C)

/-- The relaxed cutoff lies a fixed positive distance above the square-root
exponent. The inverse density C determines that distance. -/
private def Relaxed : Prop :=
  ∃ C : ℕ, 0<C ∧ ∀ L : ℕ, ∃ N≥L,
    let J := Nat.log 2 N
    N < C*((range N).filter fun n => 18≤n ∧ ∀ p : ℕ, p.Prime → p∣n.descFactorial 18 →
      p ≤ 2^(J/2+J/(8192*C))).card

private def Parent : Prop := ∃ D : ℕ, 0<D ∧ ∀ L : ℕ, ∃ N≥L, N<D*(actual N).card

private lemma power_margin (shell : Shell) {C : ℕ} (cpos : 0<C) :
    ∃ bound : ℕ, ∀ N≥bound,
      let j := level N
      let w := width N C
      let a := j/2-w
      let b := j/2+w
      4*C*((Icc a b).biUnion (bad N 18)).card ≤ N ∧
      4*C*2^(2*a) ≤ N := by
  obtain ⟨j₀,loss⟩ := band_loss shell
  let K := 8192*C
  have kpos : 0<K := by dsimp [K]; positivity
  refine ⟨2^(K*(j₀+4*C+2)),?_⟩
  intro N hN
  let j := level N
  let w := width N C
  let a := j/2-w
  let b := j/2+w
  have lj : K*(j₀+4*C+2)≤j := Nat.le_log_of_pow_le (by decide) hN
  have lw : j₀+4*C+2 ≤ w := by
    apply (Nat.le_div_iff_mul_le kpos).2
    rwa [Nat.mul_comm]
  have kw : K*w ≤ j := Nat.mul_div_le _ _
  have half : 4096*C*w ≤ j/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).2
    dsimp [K] at kw
    nlinarith
  have cw : w ≤ C*w := Nat.le_mul_of_pos_left _ cpos
  have lehalf : w ≤ j/2 := by nlinarith
  have eq : a+w=j/2 := Nat.sub_add_cancel lehalf
  have size : (Icc a b).card ≤ 3*w := by
    rw [Nat.card_Icc]; dsimp [b]; omega
  have room : 4*C*216*(Icc a b).card ≤ a := calc
    _ ≤ 4*C*216*(3*w) := Nat.mul_le_mul_left _ size
    _ ≤ a := by nlinarith
  have ja : j₀ ≤ a := by nlinarith
  have apos : 0<a := by nlinarith
  refine ⟨loss N a b C ja apos room,?_⟩
  have low : 4*C ≤ 2^w := by
    have h := Nat.lt_two_pow_self (n:=w)
    omega
  have jpos : 0<N := lt_of_lt_of_le (by positivity) hN
  calc 4*C*2^(2*a) ≤ 2^w*2^(2*a) := Nat.mul_le_mul_right _ low
       _ = 2^(w+2*a) := (pow_add ..).symm
       _ ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
       _ ≤ N := Nat.pow_log_le_self 2 jpos.ne'

private lemma cardinal_transfer (shell : Shell) {C : ℕ} (cpos : 0<C) :
    ∃ bound : ℕ, ∀ N≥bound,
      let j := level N
      let w := width N C
      N < C*(smooth N (j/2+w)).card →
        N < 2*C*(smooth N (j/2-w)).card ∧ N < 2*C*(actual N).card := by
  obtain ⟨bound,h⟩ := power_margin shell cpos
  refine ⟨bound,?_⟩
  intro N hN j w dense
  let a := j/2-w
  let b := j/2+w
  let E := (Icc a b).biUnion (bad N 18)
  have cap := (card_le_card (bands_cover N a b)).trans (card_union_le ..)
  change (smooth N b).card ≤ (smooth N a).card+E.card at cap
  have cap' := (card_le_card (lower_inside N a)).trans (card_union_le ..)
  rw [card_range] at cap'
  have hcap := Nat.mul_le_mul_left C cap
  have hcap' := Nat.mul_le_mul_left C cap'
  obtain ⟨loss,small⟩ := h N hN
  change 4*C*E.card ≤ N at loss
  change 4*C*2^(2*a) ≤ N at small
  change N<C*(smooth N b).card at dense
  change N<2*C*(smooth N a).card ∧ _
  constructor <;> nlinarith

/-- In fact, the surviving endpoints satisfy a fixed power *saving* below
the square-root scale, with the same choice of exponent width. -/
private theorem lower_density_aux (h1 : Shell) (h2 : Relaxed) :
    ∃ C : ℕ, 0<C ∧ ∀ L : ℕ, ∃ N≥L,
      N < 2*C*(smooth N (level N/2-width N C)).card := by
  obtain ⟨C,cpos,dense⟩ := h2
  obtain ⟨bound,transfer⟩ := cardinal_transfer h1 cpos
  refine ⟨C,cpos,?_⟩
  intro L
  obtain ⟨N,hN,good⟩ := dense (max L bound)
  exact ⟨N,(le_max_left ..).trans hN,(transfer N ((le_max_right ..).trans hN) good).1⟩

private theorem finish : Shell → Relaxed → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1.H1 := by
  intro h1 h2
  obtain ⟨C,cpos,dense⟩ := h2
  obtain ⟨bound,transfer⟩ := cardinal_transfer h1 cpos
  refine ⟨2*C,by omega,?_⟩
  intro L
  obtain ⟨N,hN,good⟩ := dense (max L bound)
  exact ⟨N,(le_max_left ..).trans hN,(transfer N ((le_max_right ..).trans hN) good).2⟩

private lemma actual_subset_relaxed (N C : ℕ) (wide : 1 ≤ width N C) :
    actual N ⊆ smooth N (level N/2+width N C) := by
  intro n hn
  obtain ⟨hr,hn18,ha⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hr,hn18,?_⟩
  intro p hp hd
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  have nN := mem_range.mp hr
  have h := Nat.lt_pow_succ_log_self (by decide : 1<2) N
  calc p^2 ≤ n := ha p hp hd
       _ ≤ 2^(level N+1) := (nN.trans h).le
       _ ≤ (2^(level N/2+width N C))^2 := by
         rw [←pow_mul]
         apply Nat.pow_le_pow_right (by decide)
         omega

private lemma relaxed_of_parent (parent : Parent) : Relaxed := by
  obtain ⟨C,cpos,dense⟩ := parent
  refine ⟨C,cpos,?_⟩
  intro L
  obtain ⟨N,hN,stock⟩ := dense (max L (2^(8192*C)))
  have jlarge : 8192*C ≤ level N :=
    Nat.le_log_of_pow_le (by decide) ((le_max_right ..).trans hN)
  have wide : 1 ≤ width N C := Nat.div_pos jlarge (by positivity)
  refine ⟨N,(le_max_left ..).trans hN,?_⟩
  exact stock.trans_le (Nat.mul_le_mul_left C (card_le_card (actual_subset_relaxed N C wide)))

def H1 : Prop := ∃ j₀ : ℕ, ∀ N k j : ℕ, j₀≤j →
    (j+1)*((range N).filter (fun n => k≤n ∧
      ∃ p ∈ (2*2^j).primesLE, 2^j≤p ∧ p∣n.descFactorial k)).card ≤ 12*k*N

def H2 : Prop :=
  ∃ C : ℕ, 0<C ∧ ∀ L : ℕ, ∃ N≥L,
    let J := Nat.log 2 N
    N < C*((range N).filter fun n => 18≤n ∧ ∀ p : ℕ, p.Prime → p∣n.descFactorial 18 →
      p ≤ 2^(J/2+J/(8192*C))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1.H1 := finish

theorem dyadic_sieve : H1 := shell_bound OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1.DensityLargeBand.band_card

/-- Only the relaxed density assumption is needed. At the same cofinal
horizons a positive density survives even below the square-root exponent. -/
theorem density_below_half (h : H2) :
    ∃ C : ℕ, 0<C ∧ ∀ L : ℕ, ∃ N≥L,
      let J := Nat.log 2 N
      N < 2*C*((range N).filter fun n => 18≤n ∧ ∀ p : ℕ, p.Prime → p∣n.descFactorial 18 →
        p ≤ 2^(J/2-J/(8192*C))).card :=
  lower_density_aux dyadic_sieve h

theorem relaxed_iff_original : H2 ↔ OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1.H1 :=
  ⟨main dyadic_sieve,relaxed_of_parent⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R2