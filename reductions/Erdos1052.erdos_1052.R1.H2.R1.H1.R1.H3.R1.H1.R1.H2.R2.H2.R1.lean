import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2
/-!
# The case of nine simple prime factors at least five

For a large 2-adic exponent, if exactly nine prime factors at least five
occur once, their set is forced and the exponent of three equals five.
Furthermore, 61 occurs at least twice and the exponent of two is divisible
by four. The other remaining branch has at least ten simple primes.

The abundance identity and head majorization are from the parent reduction.
We sharpen the universal product over squared primes by checking sixteen
short intervals below 512 and bounding the infinite tail. A donor
collision at five additionally improves the baseline at three primes.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1

open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2.SimpleSupport

/-- Bound the one surviving nine-prime configuration. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 24 ≤ padicValNat 2 n →
    n.factorization 3 = 5 → 61^2 ∣ n → 4 ∣ padicValNat 2 n →
    (∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) ↔
      p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) →
    padicValNat 2 n ≤ A

/-- Bound the branch with at least ten simple primes at least five. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    3 ≤ n.factorization 3 → 10 ≤ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card →
    (n.factorization 3 = 3 → n.factorization 5 = 1 → n.factorization 11 = 1 →
      n.factorization 17 ≠ 1) →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    24 ≤ padicValNat 2 n → padicValNat 2 n ≤ A

/-- The factor at 2k+1 is absorbed by two consecutive rational tail bounds. -/
theorem odd_tail_step (x : ℚ) (hx : 1 ≤ x) :
    (1+((2*x+1)^2)⁻¹) * (4*(x+1)/(4*(x+1)-1)) ≤ 4*x/(4*x-1) := by
  have h₁ : 0 < 4*x-1 := by linarith
  have h₂ : 0 < 4*(x+1)-1 := by linarith
  have h₃ : 0 < (2*x+1)^2 := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ h₂ h₁]
  field_simp
  nlinarith [sq_nonneg x]

theorem odd_tail_interval (k m : ℕ) (hk : 1 ≤ k) :
    (∏ i ∈ Finset.range m, (1+((2*((k:ℚ)+i)+1)^2)⁻¹)) *
      (4*((k:ℚ)+m)/(4*((k:ℚ)+m)-1)) ≤ (4*(k:ℚ)/(4*k-1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ,mul_assoc,Nat.cast_succ,← add_assoc]
    exact (mul_le_mul_of_nonneg_left (odd_tail_step _ (by
      have : (1:ℚ) ≤ k := by exact_mod_cast hk
      linarith [Nat.cast_nonneg (α:=ℚ) m])) (Finset.prod_nonneg fun _ _ => by positivity)).trans ih

/-- The tail over odd integers only, from 513 onward. -/
theorem odd_tail_finset (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 512 ≤ p) :
    (∏ p ∈ P, (1+((p:ℚ)^2)⁻¹)) ≤ 1024/1023 := by
  classical
  let m := P.sup id + 1
  let f := fun i : ℕ => 2*(256+i)+1
  let Q := (Finset.range m).image f
  have sub : P ⊆ Q := by
    intro p pm
    obtain ⟨pr,lo⟩ := hp p pm
    have top : p ≤ P.sup id := Finset.le_sup (f:=id) pm
    have odd := pr.eq_two_or_odd
    exact Finset.mem_image.mpr ⟨p/2-256,Finset.mem_range.mpr (by dsimp [m]; omega),by dsimp [f]; omega⟩
  have cmp := Finset.prod_le_prod_of_subset_of_one_le (f:=fun p : ℕ => 1+((p:ℚ)^2)⁻¹)
    sub (fun p _ => zero_le_one.trans (baseline_one_le_explicit p)) (fun p _ _ => baseline_one_le_explicit p)
  apply cmp.trans
  dsimp only [Q]
  rw [Finset.prod_image (by intro i hi j hj h; dsimp [f] at h; omega : Set.InjOn f (Finset.range m))]
  have endcap : (1:ℚ) ≤ 4*(256+(m:ℚ))/(4*(256+m)-1) := by
    apply (le_div_iff₀ (by linarith [Nat.cast_nonneg (α:=ℚ) m])).mpr
    linarith
  have h := odd_tail_interval 256 m (by decide)
  norm_num only [Nat.cast_ofNat, Nat.reduceMul] at h
  calc
    _ = ∏ i ∈ Finset.range m, (1+((2*(256+(i:ℚ))+1)^2)⁻¹) := by simp [f]
    _ ≤ _ := (le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ => by positivity) endcap).trans
      (h.trans_eq (by norm_num))



/-- Concatenate independent upper bounds on two consecutive intervals. -/
theorem prefix_extend (f : ℕ → ℚ) (pos : ∀ p, 0 ≤ f p) (a w : ℕ) {A B C : ℚ}
    (low : (∏ i ∈ Finset.range a, f i) ≤ A)
    (chunk : (∏ i ∈ Finset.range w, f (a+i)) ≤ B) (ab : A*B ≤ C) :
    (∏ i ∈ Finset.range (a+w), f i) ≤ C := by
  rw [Finset.prod_range_add]
  exact (mul_le_mul low chunk (Finset.prod_nonneg fun _ _ => pos _) 
    ((Finset.prod_nonneg fun _ _ => pos _).trans low)).trans ab


private theorem block_0 :
    (∏ i ∈ Finset.range 32, (fun p : ℕ => if 5 ≤ p ∧ p.Prime then (1 + ((p:ℚ)^2)⁻¹) else 1) (0+i)) ≤ (1087510459/1000000000 : ℚ) := by
  decide +kernel

private theorem block_32 :
    (∏ i ∈ Finset.range 32, (fun p : ℕ => if 5 ≤ p ∧ p.Prime then (1 + ((p:ℚ)^2)⁻¹) else 1) (32+i)) ≤ (501617639/500000000 : ℚ) := by
  decide +kernel

private theorem block_64 :
    (∏ i ∈ Finset.range 32, (fun p : ℕ => if 5 ≤ p ∧ p.Prime then (1 + ((p:ℚ)^2)⁻¹) else 1) (64+i)) ≤ (1001040877/1000000000 : ℚ) := by
  decide +kernel

private theorem block_96 :
    (∏ i ∈ Finset.range 32, (fun p : ℕ => if 5 ≤ p ∧ p.Prime then (1 + ((p:ℚ)^2)⁻¹) else 1) (96+i)) ≤ (1000610557/1000000000 : ℚ) := by
  decide +kernel

private theorem block_128 :
    (∏ i ∈ Finset.range 32, (fun p : ℕ => if 5 ≤ p ∧ p.Prime then (1 + ((p:ℚ)^2)⁻¹) else 1) (128+i)) ≤ (200058563/200000000 : ℚ) := by
  decide +kernel

private theorem block_160 :
    (∏ i ∈ Finset.range 32, (fun p : ℕ => if 5 ≤ p ∧ p.Prime then (1 + ((p:ℚ)^2)⁻¹) else 1) (160+i)) ≤ (1000196069/1000000000 : ℚ) := by
  decide +kernel

private theorem block_192 :
    (∏ i ∈ Finset.range 32, (fun p : ℕ => if 5 ≤ p ∧ p.Prime then (1 + ((p:ℚ)^2)⁻¹) else 1) (192+i)) ≤ (500060221/500000000 : ℚ) := by
  decide +kernel

private theorem block_224 :
    (∏ i ∈ Finset.range 32, (fun p : ℕ => if 5 ≤ p ∧ p.Prime then (1 + ((p:ℚ)^2)⁻¹) else 1) (224+i)) ≤ (500053749/500000000 : ℚ) := by
  decide +kernel

private theorem block_256 :
    (∏ i ∈ Finset.range 32, (fun p : ℕ => if 5 ≤ p ∧ p.Prime then (1 + ((p:ℚ)^2)⁻¹) else 1) (256+i)) ≤ (1000095221/1000000000 : ℚ) := by
  decide +kernel

private theorem block_288 :
    (∏ i ∈ Finset.range 32, (fun p : ℕ => if 5 ≤ p ∧ p.Prime then (1 + ((p:ℚ)^2)⁻¹) else 1) (288+i)) ≤ (500026379/500000000 : ℚ) := by
  decide +kernel

private theorem block_320 :
    (∏ i ∈ Finset.range 32, (fun p : ℕ => if 5 ≤ p ∧ p.Prime then (1 + ((p:ℚ)^2)⁻¹) else 1) (320+i)) ≤ (1000034449/1000000000 : ℚ) := by
  decide +kernel

private theorem block_352 :
    (∏ i ∈ Finset.range 32, (fun p : ℕ => if 5 ≤ p ∧ p.Prime then (1 + ((p:ℚ)^2)⁻¹) else 1) (352+i)) ≤ (1000044177/1000000000 : ℚ) := by
  decide +kernel

private theorem block_384 :
    (∏ i ∈ Finset.range 32, (fun p : ℕ => if 5 ≤ p ∧ p.Prime then (1 + ((p:ℚ)^2)⁻¹) else 1) (384+i)) ≤ (1000025151/1000000000 : ℚ) := by
  decide +kernel

private theorem block_416 :
    (∏ i ∈ Finset.range 32, (fun p : ℕ => if 5 ≤ p ∧ p.Prime then (1 + ((p:ℚ)^2)⁻¹) else 1) (416+i)) ≤ (50001617/50000000 : ℚ) := by
  decide +kernel

private theorem block_448 :
    (∏ i ∈ Finset.range 32, (fun p : ℕ => if 5 ≤ p ∧ p.Prime then (1 + ((p:ℚ)^2)⁻¹) else 1) (448+i)) ≤ (1000028063/1000000000 : ℚ) := by
  decide +kernel

private theorem block_480 :
    (∏ i ∈ Finset.range 32, (fun p : ℕ => if 5 ≤ p ∧ p.Prime then (1 + ((p:ℚ)^2)⁻¹) else 1) (480+i)) ≤ (1000020193/1000000000 : ℚ) := by
  decide +kernel

/-- Uniform upper bound for the square-factor contributions at primes at least five. -/
theorem square_baseline (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) :
    (∏ p ∈ P, (1 + ((p:ℚ)^2)⁻¹)) ≤ 10951/10000 := by
  classical
  let f := (fun p : ℕ => if 5 ≤ p ∧ p.Prime then (1 + ((p:ℚ)^2)⁻¹) else 1)
  have one (p : ℕ) : 1 ≤ f p := by dsimp [f]; split <;> first | exact baseline_one_le_explicit p | rfl
  have pos (p : ℕ) : 0 ≤ f p := zero_le_one.trans (one p)
  have h0 : (∏ i ∈ Finset.range 0, f i) ≤ (1:ℚ) := by simp
  have h32 := prefix_extend f pos 0 32 h0 block_0 (by norm_num : (1 : ℚ)*(1087510459/1000000000 : ℚ) ≤ (1087510459/1000000000 : ℚ))
  have h64 := prefix_extend f pos 32 32 h32 block_32 (by norm_num : (1087510459/1000000000 : ℚ)*(501617639/500000000 : ℚ) ≤ (545514429/500000000 : ℚ))
  have h96 := prefix_extend f pos 64 32 h64 block_64 (by norm_num : (545514429/500000000 : ℚ)*(1001040877/1000000000 : ℚ) ≤ (218432897/200000000 : ℚ))
  have h128 := prefix_extend f pos 96 32 h96 block_96 (by norm_num : (218432897/200000000 : ℚ)*(1000610557/1000000000 : ℚ) ≤ (546415657/500000000 : ℚ))
  have h160 := prefix_extend f pos 128 32 h128 block_128 (by norm_num : (546415657/500000000 : ℚ)*(200058563/200000000 : ℚ) ≤ (68321957/62500000 : ℚ))
  have h192 := prefix_extend f pos 160 32 h160 block_160 (by norm_num : (68321957/62500000 : ℚ)*(1000196069/1000000000 : ℚ) ≤ (546682823/500000000 : ℚ))
  have h224 := prefix_extend f pos 192 32 h192 block_192 (by norm_num : (546682823/500000000 : ℚ)*(500060221/500000000 : ℚ) ≤ (546748667/500000000 : ℚ))
  have h256 := prefix_extend f pos 224 32 h224 block_224 (by norm_num : (546748667/500000000 : ℚ)*(500053749/500000000 : ℚ) ≤ (1093614883/1000000000 : ℚ))
  have h288 := prefix_extend f pos 256 32 h256 block_256 (by norm_num : (1093614883/1000000000 : ℚ)*(1000095221/1000000000 : ℚ) ≤ (1093719019/1000000000 : ℚ))
  have h320 := prefix_extend f pos 288 32 h288 block_288 (by norm_num : (1093719019/1000000000 : ℚ)*(500026379/500000000 : ℚ) ≤ (546888361/500000000 : ℚ))
  have h352 := prefix_extend f pos 320 32 h320 block_320 (by norm_num : (546888361/500000000 : ℚ)*(1000034449/1000000000 : ℚ) ≤ (546907201/500000000 : ℚ))
  have h384 := prefix_extend f pos 352 32 h352 block_352 (by norm_num : (546907201/500000000 : ℚ)*(1000044177/1000000000 : ℚ) ≤ (273465681/250000000 : ℚ))
  have h416 := prefix_extend f pos 384 32 h384 block_384 (by norm_num : (273465681/250000000 : ℚ)*(1000025151/1000000000 : ℚ) ≤ (273472559/250000000 : ℚ))
  have h448 := prefix_extend f pos 416 32 h416 block_416 (by norm_num : (273472559/250000000 : ℚ)*(50001617/50000000 : ℚ) ≤ (1093925613/1000000000 : ℚ))
  have h480 := prefix_extend f pos 448 32 h448 block_448 (by norm_num : (1093925613/1000000000 : ℚ)*(1000028063/1000000000 : ℚ) ≤ (136744539/125000000 : ℚ))
  have h512 := prefix_extend f pos 480 32 h480 block_480 (by norm_num : (136744539/125000000 : ℚ)*(1000020193/1000000000 : ℚ) ≤ (1093978403/1000000000 : ℚ))
  have sub : P.filter (fun p => p < 512) ⊆ Finset.range 512 :=
    fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2
  have low : (∏ p ∈ P.filter (fun p => p < 512), (1 + ((p:ℚ)^2)⁻¹)) ≤ (1093978403/1000000000 : ℚ) := by
    calc
      _ = ∏ p ∈ P.filter (fun p => p < 512), f p := by
        refine Finset.prod_congr rfl ?_
        intro p pm
        have pp := pr p (Finset.mem_filter.mp pm).1
        simp [f,pp.1,pp.2]
      _ ≤ ∏ p ∈ Finset.range 512, f p :=
        Finset.prod_le_prod_of_subset_of_one_le sub (fun p _ => pos p) (fun p _ _ => one p)
      _ ≤ _ := h512
  have hi : (∏ p ∈ P.filter (fun p => ¬p < 512), (1 + ((p:ℚ)^2)⁻¹)) ≤ 1024 / 1023 := by
    exact odd_tail_finset _ (fun p pm => ⟨(pr p (Finset.mem_filter.mp pm).1).1,
      Nat.le_of_not_gt (Finset.mem_filter.mp pm).2⟩)
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p < 512) (fun p => 1 + ((p:ℚ)^2)⁻¹)]
  exact (mul_le_mul low hi (Finset.prod_nonneg fun _ _ => by positivity) (by norm_num)).trans (by norm_num)

/-- Account at the cubic baseline for primes which are neither simple nor squared. -/
theorem nine_balance {n e : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 24 ≤ n.factorization 2) (he3 : 3 ≤ n.factorization 3) (he : e ≤ n.factorization 3)
    (T D : Finset ℕ)
    (tdef : T = (n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1))
    (dpr : ∀ p ∈ D, p.Prime ∧ 5 ≤ p)
    (dbad : ∀ p ∈ D, n.factorization p ≠ 1 ∧ n.factorization p ≠ 2) :
    (2:ℚ) ≤ ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^e)⁻¹)*(10951/10000)) *
      (∏ p ∈ D, ((p:ℚ)^3 + 1)/(p*(p^2+1))) *
      ∏ p ∈ T, (p:ℚ)*(p+1)/(p^2+1) := by
  classical
  let P := n.primeFactors.filter (5 ≤ ·)
  let B := fun p : ℕ => 1 + ((p:ℚ)^2)⁻¹
  let C := fun p : ℕ => ((p:ℚ)^3+1)/(p*(p^2+1))
  let G := fun p : ℕ => (p:ℚ)*(p+1)/(p^2+1)
  let R := fun p : ℕ => 1 + ((p:ℚ)^n.factorization p)⁻¹
  let Q := P ∪ D
  have pp (p) (h : p ∈ P) : p.Prime ∧ 5 ≤ p :=
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
  have qp (p) (h : p ∈ Q) : p.Prime ∧ 5 ≤ p := (Finset.mem_union.mp h).elim (pp p) (dpr p)
  have tm (p) : p ∈ T ↔ p ∈ P ∧ n.factorization p = 1 := by rw [tdef]; exact Finset.mem_filter
  have ts : T ⊆ Q := fun p pm => Finset.mem_union_left _ ((tm p).mp pm).1
  have ds : D ⊆ Q := Finset.subset_union_right
  have ps : P ⊆ Q := Finset.subset_union_left
  have bc (p : ℕ) (h : 5 ≤ p) : B p * C p = 1 + ((p:ℚ)^3)⁻¹ := by
    have pos : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
    dsimp [B,C]
    field_simp <;> ring
  have bg (p : ℕ) (h : 5 ≤ p) : B p * G p = 1 + (p:ℚ)⁻¹ := by
    have pos : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
    dsimp [B,G]
    field_simp <;> ring
  have each (p) (pm : p ∈ Q) :
      (if p ∈ P then R p else 1) ≤ B p * (if p ∈ D then C p else 1) *
        (if p ∈ T then G p else 1) := by
    have hp := (qp p pm).2
    by_cases pd : p ∈ D
    · have no : p ∉ T := fun t => (dbad p pd).1 ((tm p).mp t).2
      rw [if_pos pd,if_neg no,mul_one,bc p hp]
      split_ifs with mem
      · have pos : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_filter.mp mem).1
        exact ratio_exponent_le_explicit (by omega) (by have := dbad p pd; omega)
      · exact le_add_of_nonneg_right (by positivity)
    · rw [if_neg pd,mul_one]
      by_cases pt : p ∈ T
      · obtain ⟨pm,exp⟩ := (tm p).mp pt
        rw [if_pos pm,if_pos pt,bg p hp]
        simp [R,exp]
      · rw [if_neg pt,mul_one]
        split_ifs with mem
        · have pos : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_filter.mp mem).1
          have notone : n.factorization p ≠ 1 := fun h => pt ((tm p).mpr ⟨mem,h⟩)
          exact ratio_exponent_le_explicit (by omega) (by omega)
        · exact baseline_one_le_explicit p
  have mask (A : Finset ℕ) (h : A ⊆ Q) (f : ℕ → ℚ) :
      (∏ p ∈ Q, if p ∈ A then f p else 1) = ∏ p ∈ A, f p := by
    rw [← Finset.prod_filter]
    congr 1
    ext p
    exact Finset.mem_filter.trans ⟨And.right, fun ha => ⟨h ha,ha⟩⟩
  have prodle := Finset.prod_le_prod (fun p (_ : p ∈ Q) => by
    show (0:ℚ) ≤ if p ∈ P then R p else 1
    split
    · change (0:ℚ) ≤ 1 + ((p:ℚ)^n.factorization p)⁻¹
      positivity
    · norm_num) each
  rw [mask P ps R,Finset.prod_mul_distrib,Finset.prod_mul_distrib,
    mask D ds C,mask T ts G] at prodle
  have upper : (∏ p ∈ P, R p) ≤ (10951/10000:ℚ)*(∏ p ∈ D, C p)*(∏ p ∈ T, G p) :=
    prodle.trans (by
      have h := square_baseline Q qp
      change (∏ p ∈ Q, B p) ≤ (10951/10000:ℚ) at h
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h ?_) ?_
      · exact Finset.prod_nonneg fun p _ => by dsimp [C]; positivity
      · exact Finset.prod_nonneg fun p _ => by dsimp [G]; positivity)
  have h2 : 2 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (by omega : n.factorization 2 ≠ 0)
  have h3 : 3 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (by omega : n.factorization 3 ≠ 0)
  have hk : ({2,3}:Finset ℕ) ⊆ n.primeFactors := by
    intro p pm
    simp only [Finset.mem_insert,Finset.mem_singleton] at pm
    rcases pm with rfl | rfl <;> assumption
  have peq : P = n.primeFactors \ {2,3} := by
    ext p
    simp only [P,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,not_or]
    constructor
    · rintro ⟨hp,h⟩; exact ⟨hp,by omega,by omega⟩
    · rintro ⟨hp,h2,h3⟩
      have prime := Nat.prime_of_mem_primeFactors hp
      have h4 : p ≠ 4 := fun eq => (by decide : ¬Nat.Prime 4) (eq ▸ prime)
      exact ⟨hp,by have := prime.two_le; omega⟩
  have split : R 2 * R 3 * (∏ p ∈ P, R p) = 2 := by
    rw [peq, ← ratio_product_explicit hn]
    simpa [R, mul_comm,mul_left_comm,mul_assoc] using (Finset.prod_sdiff (f:=R) hk)
  have bound := mul_le_mul (mul_le_mul (ratio_exponent_le_explicit (by decide : 1 ≤ 2) ha)
    (ratio_exponent_le_explicit (by decide : 1 ≤ 3) he) (by positivity) (by positivity)) upper
    (Finset.prod_nonneg fun p _ => by dsimp [R]; positivity) (by positivity)
  exact (le_of_eq split.symm).trans (bound.trans_eq (by simp only [C,G,mul_assoc,Nat.cast_ofNat]))

/-- Any collection of known prime powers gives a lower bound on the receiving exponent. -/
theorem component_charge {n q k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime)
    (hodd : q ≠ 2) (X : Finset ℕ) (f : ℕ → ℕ)
    (vals : ∀ p ∈ X, n.factorization p = f p ∧ 0 < f p)
    (hd : q^k ∣ ∏ p ∈ X, (1+p^f p)) : k ≤ n.factorization q := by
  have sub : X ⊆ n.primeFactors := by
    intro p pm
    obtain ⟨ex,pos⟩ := vals p pm
    exact Finsupp.mem_support_iff.mpr (by omega : n.factorization p ≠ 0)
  have congr : (∏ p ∈ X, (1+p^f p)) = ∏ p ∈ X, (1+p^n.factorization p) :=
    Finset.prod_congr rfl fun p hp => by rw [(vals p hp).1]
  rw [congr] at hd
  have total := hd.trans (Finset.prod_dvd_prod_of_subset X n.primeFactors _ sub)
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at total
  have hnq := (hq.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn.2.ne')).mp total
  rwa [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm hodd), zero_add] at hnq

/-- A squared prime with shift divisible by five cannot share the one copy already used by 19. -/
theorem blocked_square {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h5 : n.factorization 5 = 1)
    (h19 : n.factorization 19 = 1) (hne : r ≠ 19) (charge : 5 ∣ 1+r^2) : n.factorization r ≠ 2 := by
  intro hr
  let f := fun p : ℕ => if p=19 then 1 else 2
  have val (p) (pm : p ∈ ({19,r}:Finset ℕ)) : n.factorization p = f p ∧ 0 < f p := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at pm
    rcases pm with rfl | rfl <;> simp [f,h19,hr,hne]
  have total : 5^2 ∣ ∏ p ∈ ({19,r}:Finset ℕ), (1+p^f p) := by
    rw [Finset.prod_insert (by simpa using Ne.symm hne), Finset.prod_singleton]
    simp only [f,if_pos rfl,if_neg hne,pow_one]
    exact Nat.mul_dvd_mul (by decide : 5 ∣ 1+19) charge
  have := component_charge hn Nat.prime_five (by decide) _ _ val total
  omega

/-- Among at most nine simple primes, the first nine admissible primes maximize the gain. -/
theorem head_excludes {T : Finset ℕ} (card : T.card = 9)
    (pr : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) (e t : ℕ) (Y H : Finset ℕ)
    (miss : ∀ p ∈ Y, p ∉ T)
    (cert : 3 ≤ t ∧ H.card = 9 ∧ (∀ p ∈ H, 3 ≤ p ∧ p ≤ t) ∧
      (∀ j : Fin t, j.val.Prime → 5 ≤ j.val → j.val ∉ Y → j.val ∈ H) ∧
      ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^e)⁻¹)*(10951/10000)) *
        (∏ p ∈ H, (p:ℚ)*(p+1)/(p^2+1)) < 2)
    (bal : (2:ℚ) ≤ ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^e)⁻¹)*(10951/10000)) *
      ∏ p ∈ T, (p:ℚ)*(p+1)/(p^2+1)) : False := by
  let gain := fun p : ℕ => (p:ℚ)*(p+1)/(p^2+1)
  have one {p : ℕ} (hp : 1 ≤ p) : 1 ≤ gain p := by
    have hp' : (1:ℚ) ≤ p := by exact_mod_cast hp
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  have anti {p q : ℕ} (hp : 3 ≤ p) (pq : p ≤ q) : gain q ≤ gain p := by
    have p' : (3:ℚ) ≤ p := by exact_mod_cast hp
    have pq' : (p:ℚ) ≤ q := by exact_mod_cast pq
    have A : (0:ℚ) ≤ (p:ℚ)*q-p-q-1 := by
      nlinarith [mul_nonneg (show (0:ℚ) ≤ p-2 by linarith) (show (0:ℚ) ≤ q-2 by linarith)]
    have B := mul_nonneg (show (0:ℚ) ≤ q-p by linarith) A
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  obtain ⟨ht,hc,hs,cover,small⟩ := cert
  have out (p) (pm : p ∈ T) (no : p ∉ H) : t ≤ p := by
    by_contra! lt
    exact no (cover ⟨p,lt⟩ (pr p pm).1 (pr p pm).2 (fun h => miss p h pm))
  have h := product_majorant T H gain gain (gain t) H.card (by omega) le_rfl (one (by omega))
    (fun p pm => zero_le_one.trans (one (by have := (pr p pm).2; omega))) (fun _ _ _ => le_rfl)
    (fun p pm no => anti ht (out p pm no)) (fun p pm => anti (hs p pm).1 (hs p pm).2)
  have bound : (∏ p ∈ T, gain p) ≤ ∏ p ∈ H, gain p := by simpa using h
  exact (not_lt_of_ge (bal.trans (mul_le_mul_of_nonneg_left bound (by positivity)))) small

private theorem head_3_13_17 : 3 ≤ 41 ∧ ({5,7,11,19,23,29,31,37,41} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({5,7,11,19,23,29,31,37,41} : Finset ℕ), 3 ≤ p ∧ p ≤ 41) ∧
    (∀ j : Fin 41, j.val.Prime → 5 ≤ j.val → j.val ∉ ({13,17} : Finset ℕ) → j.val ∈ ({5,7,11,19,23,29,31,37,41} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^3)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({5,7,11,19,23,29,31,37,41} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_3_11 : 3 ≤ 37 ∧ ({5,7,13,17,19,23,29,31,37} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({5,7,13,17,19,23,29,31,37} : Finset ℕ), 3 ≤ p ∧ p ≤ 37) ∧
    (∀ j : Fin 37, j.val.Prime → 5 ≤ j.val → j.val ∉ ({11} : Finset ℕ) → j.val ∈ ({5,7,13,17,19,23,29,31,37} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^3)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({5,7,13,17,19,23,29,31,37} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_3_7 : 3 ≤ 37 ∧ ({5,11,13,17,19,23,29,31,37} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({5,11,13,17,19,23,29,31,37} : Finset ℕ), 3 ≤ p ∧ p ≤ 37) ∧
    (∀ j : Fin 37, j.val.Prime → 5 ≤ j.val → j.val ∉ ({7} : Finset ℕ) → j.val ∈ ({5,11,13,17,19,23,29,31,37} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^3)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({5,11,13,17,19,23,29,31,37} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_3_5 : 3 ≤ 37 ∧ ({7,11,13,17,19,23,29,31,37} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({7,11,13,17,19,23,29,31,37} : Finset ℕ), 3 ≤ p ∧ p ≤ 37) ∧
    (∀ j : Fin 37, j.val.Prime → 5 ≤ j.val → j.val ∉ ({5} : Finset ℕ) → j.val ∈ ({7,11,13,17,19,23,29,31,37} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^3)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({7,11,13,17,19,23,29,31,37} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_4_23_29 : 3 ≤ 41 ∧ ({5,7,11,13,17,19,31,37,41} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({5,7,11,13,17,19,31,37,41} : Finset ℕ), 3 ≤ p ∧ p ≤ 41) ∧
    (∀ j : Fin 41, j.val.Prime → 5 ≤ j.val → j.val ∉ ({23,29} : Finset ℕ) → j.val ∈ ({5,7,11,13,17,19,31,37,41} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^4)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({5,7,11,13,17,19,31,37,41} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_4_19 : 3 ≤ 37 ∧ ({5,7,11,13,17,23,29,31,37} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({5,7,11,13,17,23,29,31,37} : Finset ℕ), 3 ≤ p ∧ p ≤ 37) ∧
    (∀ j : Fin 37, j.val.Prime → 5 ≤ j.val → j.val ∉ ({19} : Finset ℕ) → j.val ∈ ({5,7,11,13,17,23,29,31,37} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^4)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({5,7,11,13,17,23,29,31,37} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_4_17 : 3 ≤ 37 ∧ ({5,7,11,13,19,23,29,31,37} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({5,7,11,13,19,23,29,31,37} : Finset ℕ), 3 ≤ p ∧ p ≤ 37) ∧
    (∀ j : Fin 37, j.val.Prime → 5 ≤ j.val → j.val ∉ ({17} : Finset ℕ) → j.val ∈ ({5,7,11,13,19,23,29,31,37} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^4)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({5,7,11,13,19,23,29,31,37} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_4_13 : 3 ≤ 37 ∧ ({5,7,11,17,19,23,29,31,37} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({5,7,11,17,19,23,29,31,37} : Finset ℕ), 3 ≤ p ∧ p ≤ 37) ∧
    (∀ j : Fin 37, j.val.Prime → 5 ≤ j.val → j.val ∉ ({13} : Finset ℕ) → j.val ∈ ({5,7,11,17,19,23,29,31,37} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^4)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({5,7,11,17,19,23,29,31,37} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_4_11 : 3 ≤ 37 ∧ ({5,7,13,17,19,23,29,31,37} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({5,7,13,17,19,23,29,31,37} : Finset ℕ), 3 ≤ p ∧ p ≤ 37) ∧
    (∀ j : Fin 37, j.val.Prime → 5 ≤ j.val → j.val ∉ ({11} : Finset ℕ) → j.val ∈ ({5,7,13,17,19,23,29,31,37} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^4)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({5,7,13,17,19,23,29,31,37} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_4_7 : 3 ≤ 37 ∧ ({5,11,13,17,19,23,29,31,37} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({5,11,13,17,19,23,29,31,37} : Finset ℕ), 3 ≤ p ∧ p ≤ 37) ∧
    (∀ j : Fin 37, j.val.Prime → 5 ≤ j.val → j.val ∉ ({7} : Finset ℕ) → j.val ∈ ({5,11,13,17,19,23,29,31,37} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^4)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({5,11,13,17,19,23,29,31,37} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_4_5 : 3 ≤ 37 ∧ ({7,11,13,17,19,23,29,31,37} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({7,11,13,17,19,23,29,31,37} : Finset ℕ), 3 ≤ p ∧ p ≤ 37) ∧
    (∀ j : Fin 37, j.val.Prime → 5 ≤ j.val → j.val ∉ ({5} : Finset ℕ) → j.val ∈ ({7,11,13,17,19,23,29,31,37} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^4)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({7,11,13,17,19,23,29,31,37} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_5_29_37_41_43 : 3 ≤ 47 ∧ ({5,7,11,13,17,19,23,31,47} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({5,7,11,13,17,19,23,31,47} : Finset ℕ), 3 ≤ p ∧ p ≤ 47) ∧
    (∀ j : Fin 47, j.val.Prime → 5 ≤ j.val → j.val ∉ ({29,37,41,43} : Finset ℕ) → j.val ∈ ({5,7,11,13,17,19,23,31,47} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^5)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({5,7,11,13,17,19,23,31,47} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_5_29_31 : 3 ≤ 41 ∧ ({5,7,11,13,17,19,23,37,41} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({5,7,11,13,17,19,23,37,41} : Finset ℕ), 3 ≤ p ∧ p ≤ 41) ∧
    (∀ j : Fin 41, j.val.Prime → 5 ≤ j.val → j.val ∉ ({29,31} : Finset ℕ) → j.val ∈ ({5,7,11,13,17,19,23,37,41} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^5)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({5,7,11,13,17,19,23,37,41} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_5_23 : 3 ≤ 37 ∧ ({5,7,11,13,17,19,29,31,37} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({5,7,11,13,17,19,29,31,37} : Finset ℕ), 3 ≤ p ∧ p ≤ 37) ∧
    (∀ j : Fin 37, j.val.Prime → 5 ≤ j.val → j.val ∉ ({23} : Finset ℕ) → j.val ∈ ({5,7,11,13,17,19,29,31,37} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^5)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({5,7,11,13,17,19,29,31,37} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_5_19 : 3 ≤ 37 ∧ ({5,7,11,13,17,23,29,31,37} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({5,7,11,13,17,23,29,31,37} : Finset ℕ), 3 ≤ p ∧ p ≤ 37) ∧
    (∀ j : Fin 37, j.val.Prime → 5 ≤ j.val → j.val ∉ ({19} : Finset ℕ) → j.val ∈ ({5,7,11,13,17,23,29,31,37} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^5)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({5,7,11,13,17,23,29,31,37} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_5_17 : 3 ≤ 37 ∧ ({5,7,11,13,19,23,29,31,37} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({5,7,11,13,19,23,29,31,37} : Finset ℕ), 3 ≤ p ∧ p ≤ 37) ∧
    (∀ j : Fin 37, j.val.Prime → 5 ≤ j.val → j.val ∉ ({17} : Finset ℕ) → j.val ∈ ({5,7,11,13,19,23,29,31,37} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^5)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({5,7,11,13,19,23,29,31,37} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_5_13 : 3 ≤ 37 ∧ ({5,7,11,17,19,23,29,31,37} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({5,7,11,17,19,23,29,31,37} : Finset ℕ), 3 ≤ p ∧ p ≤ 37) ∧
    (∀ j : Fin 37, j.val.Prime → 5 ≤ j.val → j.val ∉ ({13} : Finset ℕ) → j.val ∈ ({5,7,11,17,19,23,29,31,37} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^5)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({5,7,11,17,19,23,29,31,37} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_5_11 : 3 ≤ 37 ∧ ({5,7,13,17,19,23,29,31,37} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({5,7,13,17,19,23,29,31,37} : Finset ℕ), 3 ≤ p ∧ p ≤ 37) ∧
    (∀ j : Fin 37, j.val.Prime → 5 ≤ j.val → j.val ∉ ({11} : Finset ℕ) → j.val ∈ ({5,7,13,17,19,23,29,31,37} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^5)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({5,7,13,17,19,23,29,31,37} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_5_7 : 3 ≤ 37 ∧ ({5,11,13,17,19,23,29,31,37} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({5,11,13,17,19,23,29,31,37} : Finset ℕ), 3 ≤ p ∧ p ≤ 37) ∧
    (∀ j : Fin 37, j.val.Prime → 5 ≤ j.val → j.val ∉ ({7} : Finset ℕ) → j.val ∈ ({5,11,13,17,19,23,29,31,37} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^5)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({5,11,13,17,19,23,29,31,37} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_5_5 : 3 ≤ 37 ∧ ({7,11,13,17,19,23,29,31,37} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({7,11,13,17,19,23,29,31,37} : Finset ℕ), 3 ≤ p ∧ p ≤ 37) ∧
    (∀ j : Fin 37, j.val.Prime → 5 ≤ j.val → j.val ∉ ({5} : Finset ℕ) → j.val ∈ ({7,11,13,17,19,23,29,31,37} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^5)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({7,11,13,17,19,23,29,31,37} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_7_29_37 : 3 ≤ 41 ∧ ({5,7,11,13,17,19,23,31,41} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({5,7,11,13,17,19,23,31,41} : Finset ℕ), 3 ≤ p ∧ p ≤ 41) ∧
    (∀ j : Fin 41, j.val.Prime → 5 ≤ j.val → j.val ∉ ({29,37} : Finset ℕ) → j.val ∈ ({5,7,11,13,17,19,23,31,41} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^7)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({5,7,11,13,17,19,23,31,41} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_7_29_31 : 3 ≤ 41 ∧ ({5,7,11,13,17,19,23,37,41} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({5,7,11,13,17,19,23,37,41} : Finset ℕ), 3 ≤ p ∧ p ≤ 41) ∧
    (∀ j : Fin 41, j.val.Prime → 5 ≤ j.val → j.val ∉ ({29,31} : Finset ℕ) → j.val ∈ ({5,7,11,13,17,19,23,37,41} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^7)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({5,7,11,13,17,19,23,37,41} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_7_23 : 3 ≤ 37 ∧ ({5,7,11,13,17,19,29,31,37} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({5,7,11,13,17,19,29,31,37} : Finset ℕ), 3 ≤ p ∧ p ≤ 37) ∧
    (∀ j : Fin 37, j.val.Prime → 5 ≤ j.val → j.val ∉ ({23} : Finset ℕ) → j.val ∈ ({5,7,11,13,17,19,29,31,37} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^7)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({5,7,11,13,17,19,29,31,37} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_7_19 : 3 ≤ 37 ∧ ({5,7,11,13,17,23,29,31,37} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({5,7,11,13,17,23,29,31,37} : Finset ℕ), 3 ≤ p ∧ p ≤ 37) ∧
    (∀ j : Fin 37, j.val.Prime → 5 ≤ j.val → j.val ∉ ({19} : Finset ℕ) → j.val ∈ ({5,7,11,13,17,23,29,31,37} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^7)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({5,7,11,13,17,23,29,31,37} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_7_17 : 3 ≤ 37 ∧ ({5,7,11,13,19,23,29,31,37} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({5,7,11,13,19,23,29,31,37} : Finset ℕ), 3 ≤ p ∧ p ≤ 37) ∧
    (∀ j : Fin 37, j.val.Prime → 5 ≤ j.val → j.val ∉ ({17} : Finset ℕ) → j.val ∈ ({5,7,11,13,19,23,29,31,37} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^7)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({5,7,11,13,19,23,29,31,37} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_7_13 : 3 ≤ 37 ∧ ({5,7,11,17,19,23,29,31,37} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({5,7,11,17,19,23,29,31,37} : Finset ℕ), 3 ≤ p ∧ p ≤ 37) ∧
    (∀ j : Fin 37, j.val.Prime → 5 ≤ j.val → j.val ∉ ({13} : Finset ℕ) → j.val ∈ ({5,7,11,17,19,23,29,31,37} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^7)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({5,7,11,17,19,23,29,31,37} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_7_11 : 3 ≤ 37 ∧ ({5,7,13,17,19,23,29,31,37} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({5,7,13,17,19,23,29,31,37} : Finset ℕ), 3 ≤ p ∧ p ≤ 37) ∧
    (∀ j : Fin 37, j.val.Prime → 5 ≤ j.val → j.val ∉ ({11} : Finset ℕ) → j.val ∈ ({5,7,13,17,19,23,29,31,37} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^7)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({5,7,13,17,19,23,29,31,37} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_7_7 : 3 ≤ 37 ∧ ({5,11,13,17,19,23,29,31,37} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({5,11,13,17,19,23,29,31,37} : Finset ℕ), 3 ≤ p ∧ p ≤ 37) ∧
    (∀ j : Fin 37, j.val.Prime → 5 ≤ j.val → j.val ∉ ({7} : Finset ℕ) → j.val ∈ ({5,11,13,17,19,23,29,31,37} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^7)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({5,11,13,17,19,23,29,31,37} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem head_7_5 : 3 ≤ 37 ∧ ({7,11,13,17,19,23,29,31,37} : Finset ℕ).card = 9 ∧
    (∀ p ∈ ({7,11,13,17,19,23,29,31,37} : Finset ℕ), 3 ≤ p ∧ p ≤ 37) ∧
    (∀ j : Fin 37, j.val.Prime → 5 ≤ j.val → j.val ∉ ({5} : Finset ℕ) → j.val ∈ ({7,11,13,17,19,23,29,31,37} : Finset ℕ)) ∧
    ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^7)⁻¹)*(10951/10000)) *
      (∏ p ∈ ({7,11,13,17,19,23,29,31,37} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1)) < 2 := by decide +kernel

private theorem case_3 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 24 ≤ n.factorization 2) (he3 : 3 ≤ n.factorization 3)
    (exp : n.factorization 3 = 3) (T : Finset ℕ)
    (tdef : T = (n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1))
    (card : T.card = 9) (mem : ∀ p, p ∈ T ↔ p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) :
    n.factorization 3 = 5 ∧ T = ({5,7,11,13,17,19,23,31,37} : Finset ℕ) := by
  classical
  have he : 3 ≤ n.factorization 3 := by omega
  have val (p) (pm : p ∈ T) := ((mem p).mp pm).2.2
  have prime (p) (pm : p ∈ T) := And.intro ((mem p).mp pm).1 ((mem p).mp pm).2.1
  have bal := nine_balance hn ha he3 he T ∅ tdef (by simp) (by simp)
  simp only [Finset.prod_empty,mul_one] at bal
  by_cases m5 : 5 ∈ T
  · by_cases m7 : 7 ∈ T
    · by_cases m11 : 11 ∈ T
      · by_cases m13 : 13 ∈ T
        · have hb := component_charge (k:=2) hn (by decide : Nat.Prime 7) (by decide) ({13,3} : Finset ℕ) (fun p : ℕ => if p=3 then 3 else 1) (by
            intro p pm
            simp only [Finset.mem_insert,Finset.mem_singleton] at pm
            rcases pm with rfl | rfl
            · exact ⟨by simpa using (val 13 m13), by decide⟩
            · exact ⟨by simpa using exp, by decide⟩) (by decide +kernel)
          have hv := val 7 m7
          omega
        · by_cases m17 : 17 ∈ T
          · have hb := component_charge (k:=4) hn (by decide : Nat.Prime 3) (by decide) ({5,11,17} : Finset ℕ) (fun _ : ℕ => 1) (by
              intro p pm
              simp only [Finset.mem_insert,Finset.mem_singleton] at pm
              rcases pm with rfl | rfl | rfl
              · exact ⟨by simpa using (val 5 m5), by decide⟩
              · exact ⟨by simpa using (val 11 m11), by decide⟩
              · exact ⟨by simpa using (val 17 m17), by decide⟩) (by decide +kernel)
            have hv := exp
            omega
          · exact False.elim (head_excludes card prime 3 41 ({13,17} : Finset ℕ) ({5,7,11,19,23,29,31,37,41} : Finset ℕ) (by
              intro p pm
              simp only [Finset.mem_insert,Finset.mem_singleton] at pm
              rcases pm with rfl | rfl
              all_goals assumption) head_3_13_17 bal)
      · exact False.elim (head_excludes card prime 3 37 ({11} : Finset ℕ) ({5,7,13,17,19,23,29,31,37} : Finset ℕ) (by
          intro p pm
          simp only [Finset.mem_insert,Finset.mem_singleton] at pm
          rcases pm with rfl
          all_goals assumption) head_3_11 bal)
    · exact False.elim (head_excludes card prime 3 37 ({7} : Finset ℕ) ({5,11,13,17,19,23,29,31,37} : Finset ℕ) (by
        intro p pm
        simp only [Finset.mem_insert,Finset.mem_singleton] at pm
        rcases pm with rfl
        all_goals assumption) head_3_7 bal)
  · exact False.elim (head_excludes card prime 3 37 ({5} : Finset ℕ) ({7,11,13,17,19,23,29,31,37} : Finset ℕ) (by
      intro p pm
      simp only [Finset.mem_insert,Finset.mem_singleton] at pm
      rcases pm with rfl
      all_goals assumption) head_3_5 bal)

private theorem case_4 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 24 ≤ n.factorization 2) (he3 : 3 ≤ n.factorization 3)
    (exp : n.factorization 3 = 4) (T : Finset ℕ)
    (tdef : T = (n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1))
    (card : T.card = 9) (mem : ∀ p, p ∈ T ↔ p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) :
    n.factorization 3 = 5 ∧ T = ({5,7,11,13,17,19,23,31,37} : Finset ℕ) := by
  classical
  have he : 4 ≤ n.factorization 3 := by omega
  have val (p) (pm : p ∈ T) := ((mem p).mp pm).2.2
  have prime (p) (pm : p ∈ T) := And.intro ((mem p).mp pm).1 ((mem p).mp pm).2.1
  have bal := nine_balance hn ha he3 he T ∅ tdef (by simp) (by simp)
  simp only [Finset.prod_empty,mul_one] at bal
  by_cases m5 : 5 ∈ T
  · by_cases m7 : 7 ∈ T
    · by_cases m11 : 11 ∈ T
      · by_cases m13 : 13 ∈ T
        · by_cases m17 : 17 ∈ T
          · by_cases m19 : 19 ∈ T
            · by_cases m23 : 23 ∈ T
              · have hb := component_charge (k:=5) hn (by decide : Nat.Prime 3) (by decide) ({5,11,17,23} : Finset ℕ) (fun _ : ℕ => 1) (by
                  intro p pm
                  simp only [Finset.mem_insert,Finset.mem_singleton] at pm
                  rcases pm with rfl | rfl | rfl | rfl
                  · exact ⟨by simpa using (val 5 m5), by decide⟩
                  · exact ⟨by simpa using (val 11 m11), by decide⟩
                  · exact ⟨by simpa using (val 17 m17), by decide⟩
                  · exact ⟨by simpa using (val 23 m23), by decide⟩) (by decide +kernel)
                have hv := exp
                omega
              · by_cases m29 : 29 ∈ T
                · have hb := component_charge (k:=5) hn (by decide : Nat.Prime 3) (by decide) ({5,11,17,29} : Finset ℕ) (fun _ : ℕ => 1) (by
                    intro p pm
                    simp only [Finset.mem_insert,Finset.mem_singleton] at pm
                    rcases pm with rfl | rfl | rfl | rfl
                    · exact ⟨by simpa using (val 5 m5), by decide⟩
                    · exact ⟨by simpa using (val 11 m11), by decide⟩
                    · exact ⟨by simpa using (val 17 m17), by decide⟩
                    · exact ⟨by simpa using (val 29 m29), by decide⟩) (by decide +kernel)
                  have hv := exp
                  omega
                · exact False.elim (head_excludes card prime 4 41 ({23,29} : Finset ℕ) ({5,7,11,13,17,19,31,37,41} : Finset ℕ) (by
                    intro p pm
                    simp only [Finset.mem_insert,Finset.mem_singleton] at pm
                    rcases pm with rfl | rfl
                    all_goals assumption) head_4_23_29 bal)
            · exact False.elim (head_excludes card prime 4 37 ({19} : Finset ℕ) ({5,7,11,13,17,23,29,31,37} : Finset ℕ) (by
                intro p pm
                simp only [Finset.mem_insert,Finset.mem_singleton] at pm
                rcases pm with rfl
                all_goals assumption) head_4_19 bal)
          · exact False.elim (head_excludes card prime 4 37 ({17} : Finset ℕ) ({5,7,11,13,19,23,29,31,37} : Finset ℕ) (by
              intro p pm
              simp only [Finset.mem_insert,Finset.mem_singleton] at pm
              rcases pm with rfl
              all_goals assumption) head_4_17 bal)
        · exact False.elim (head_excludes card prime 4 37 ({13} : Finset ℕ) ({5,7,11,17,19,23,29,31,37} : Finset ℕ) (by
            intro p pm
            simp only [Finset.mem_insert,Finset.mem_singleton] at pm
            rcases pm with rfl
            all_goals assumption) head_4_13 bal)
      · exact False.elim (head_excludes card prime 4 37 ({11} : Finset ℕ) ({5,7,13,17,19,23,29,31,37} : Finset ℕ) (by
          intro p pm
          simp only [Finset.mem_insert,Finset.mem_singleton] at pm
          rcases pm with rfl
          all_goals assumption) head_4_11 bal)
    · exact False.elim (head_excludes card prime 4 37 ({7} : Finset ℕ) ({5,11,13,17,19,23,29,31,37} : Finset ℕ) (by
        intro p pm
        simp only [Finset.mem_insert,Finset.mem_singleton] at pm
        rcases pm with rfl
        all_goals assumption) head_4_7 bal)
  · exact False.elim (head_excludes card prime 4 37 ({5} : Finset ℕ) ({7,11,13,17,19,23,29,31,37} : Finset ℕ) (by
      intro p pm
      simp only [Finset.mem_insert,Finset.mem_singleton] at pm
      rcases pm with rfl
      all_goals assumption) head_4_5 bal)

private theorem case_5 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 24 ≤ n.factorization 2) (he3 : 3 ≤ n.factorization 3)
    (exp : n.factorization 3 = 5) (T : Finset ℕ)
    (tdef : T = (n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1))
    (card : T.card = 9) (mem : ∀ p, p ∈ T ↔ p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) :
    n.factorization 3 = 5 ∧ T = ({5,7,11,13,17,19,23,31,37} : Finset ℕ) := by
  classical
  have he : 5 ≤ n.factorization 3 := by omega
  have val (p) (pm : p ∈ T) := ((mem p).mp pm).2.2
  have prime (p) (pm : p ∈ T) := And.intro ((mem p).mp pm).1 ((mem p).mp pm).2.1
  have bal := nine_balance hn ha he3 he T ∅ tdef (by simp) (by simp)
  simp only [Finset.prod_empty,mul_one] at bal
  by_cases m5 : 5 ∈ T
  · by_cases m7 : 7 ∈ T
    · by_cases m11 : 11 ∈ T
      · by_cases m13 : 13 ∈ T
        · by_cases m17 : 17 ∈ T
          · by_cases m19 : 19 ∈ T
            · by_cases m23 : 23 ∈ T
              · by_cases m29 : 29 ∈ T
                · have hb := component_charge (k:=6) hn (by decide : Nat.Prime 3) (by decide) ({5,11,17,23,29} : Finset ℕ) (fun _ : ℕ => 1) (by
                    intro p pm
                    simp only [Finset.mem_insert,Finset.mem_singleton] at pm
                    rcases pm with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨by simpa using (val 5 m5), by decide⟩
                    · exact ⟨by simpa using (val 11 m11), by decide⟩
                    · exact ⟨by simpa using (val 17 m17), by decide⟩
                    · exact ⟨by simpa using (val 23 m23), by decide⟩
                    · exact ⟨by simpa using (val 29 m29), by decide⟩) (by decide +kernel)
                  have hv := exp
                  omega
                · by_cases m31 : 31 ∈ T
                  · by_cases m37 : 37 ∈ T
                    · have equal : T = ({5,7,11,13,17,19,23,31,37} : Finset ℕ) := (Finset.eq_of_subset_of_card_le (by
                        intro p pm
                        simp only [Finset.mem_insert,Finset.mem_singleton] at pm
                        rcases pm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        all_goals assumption) (by rw [card]; decide +kernel)).symm
                      exact ⟨exp,equal⟩
                    · by_cases m41 : 41 ∈ T
                      · have hb := component_charge (k:=6) hn (by decide : Nat.Prime 3) (by decide) ({5,11,17,23,41} : Finset ℕ) (fun _ : ℕ => 1) (by
                          intro p pm
                          simp only [Finset.mem_insert,Finset.mem_singleton] at pm
                          rcases pm with rfl | rfl | rfl | rfl | rfl
                          · exact ⟨by simpa using (val 5 m5), by decide⟩
                          · exact ⟨by simpa using (val 11 m11), by decide⟩
                          · exact ⟨by simpa using (val 17 m17), by decide⟩
                          · exact ⟨by simpa using (val 23 m23), by decide⟩
                          · exact ⟨by simpa using (val 41 m41), by decide⟩) (by decide +kernel)
                        have hv := exp
                        omega
                      · by_cases m43 : 43 ∈ T
                        · have equal : T = ({5,7,11,13,17,19,23,31,43} : Finset ℕ) := (Finset.eq_of_subset_of_card_le (by
                            intro p pm
                            simp only [Finset.mem_insert,Finset.mem_singleton] at pm
                            rcases pm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                            all_goals assumption) (by rw [card]; decide +kernel)).symm
                          have info : ∀ p ∈ ({37,47,53} : Finset ℕ), p.Prime ∧ 5 ≤ p ∧ p ≠ 19 ∧ 5 ∣ 1+p^2 := by decide +kernel
                          have away : ∀ p ∈ ({37,47,53} : Finset ℕ), p ∉ T := by rw [equal]; decide +kernel
                          have bad (p) (pm : p ∈ ({37,47,53} : Finset ℕ)) : n.factorization p ≠ 1 ∧ n.factorization p ≠ 2 :=
                            ⟨fun hh => away p pm ((mem p).mpr ⟨(info p pm).1,(info p pm).2.1,hh⟩),
                             blocked_square hn (val 5 m5) (val 19 m19) (info p pm).2.2.1 (info p pm).2.2.2⟩
                          have tightened := nine_balance hn ha he3 he T ({37,47,53} : Finset ℕ) tdef (fun p pm => ⟨(info p pm).1,(info p pm).2.1⟩) bad
                          rw [equal] at tightened
                          exact False.elim ((by decide +kernel : ¬ ((2:ℚ) ≤ ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^5)⁻¹)*(10951/10000)) *
                            (∏ p ∈ ({37,47,53} : Finset ℕ), ((p:ℚ)^3 + 1)/(p*(p^2+1))) *
                            ∏ p ∈ ({5,7,11,13,17,19,23,31,43} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1))) tightened)
                        · exact False.elim (head_excludes card prime 5 47 ({29,37,41,43} : Finset ℕ) ({5,7,11,13,17,19,23,31,47} : Finset ℕ) (by
                            intro p pm
                            simp only [Finset.mem_insert,Finset.mem_singleton] at pm
                            rcases pm with rfl | rfl | rfl | rfl
                            all_goals assumption) head_5_29_37_41_43 bal)
                  · exact False.elim (head_excludes card prime 5 41 ({29,31} : Finset ℕ) ({5,7,11,13,17,19,23,37,41} : Finset ℕ) (by
                      intro p pm
                      simp only [Finset.mem_insert,Finset.mem_singleton] at pm
                      rcases pm with rfl | rfl
                      all_goals assumption) head_5_29_31 bal)
              · exact False.elim (head_excludes card prime 5 37 ({23} : Finset ℕ) ({5,7,11,13,17,19,29,31,37} : Finset ℕ) (by
                  intro p pm
                  simp only [Finset.mem_insert,Finset.mem_singleton] at pm
                  rcases pm with rfl
                  all_goals assumption) head_5_23 bal)
            · exact False.elim (head_excludes card prime 5 37 ({19} : Finset ℕ) ({5,7,11,13,17,23,29,31,37} : Finset ℕ) (by
                intro p pm
                simp only [Finset.mem_insert,Finset.mem_singleton] at pm
                rcases pm with rfl
                all_goals assumption) head_5_19 bal)
          · exact False.elim (head_excludes card prime 5 37 ({17} : Finset ℕ) ({5,7,11,13,19,23,29,31,37} : Finset ℕ) (by
              intro p pm
              simp only [Finset.mem_insert,Finset.mem_singleton] at pm
              rcases pm with rfl
              all_goals assumption) head_5_17 bal)
        · exact False.elim (head_excludes card prime 5 37 ({13} : Finset ℕ) ({5,7,11,17,19,23,29,31,37} : Finset ℕ) (by
            intro p pm
            simp only [Finset.mem_insert,Finset.mem_singleton] at pm
            rcases pm with rfl
            all_goals assumption) head_5_13 bal)
      · exact False.elim (head_excludes card prime 5 37 ({11} : Finset ℕ) ({5,7,13,17,19,23,29,31,37} : Finset ℕ) (by
          intro p pm
          simp only [Finset.mem_insert,Finset.mem_singleton] at pm
          rcases pm with rfl
          all_goals assumption) head_5_11 bal)
    · exact False.elim (head_excludes card prime 5 37 ({7} : Finset ℕ) ({5,11,13,17,19,23,29,31,37} : Finset ℕ) (by
        intro p pm
        simp only [Finset.mem_insert,Finset.mem_singleton] at pm
        rcases pm with rfl
        all_goals assumption) head_5_7 bal)
  · exact False.elim (head_excludes card prime 5 37 ({5} : Finset ℕ) ({7,11,13,17,19,23,29,31,37} : Finset ℕ) (by
      intro p pm
      simp only [Finset.mem_insert,Finset.mem_singleton] at pm
      rcases pm with rfl
      all_goals assumption) head_5_5 bal)

private theorem case_7 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 24 ≤ n.factorization 2) (he3 : 3 ≤ n.factorization 3)
    (exp : n.factorization 3 ≥ 7) (T : Finset ℕ)
    (tdef : T = (n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1))
    (card : T.card = 9) (mem : ∀ p, p ∈ T ↔ p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) :
    n.factorization 3 = 5 ∧ T = ({5,7,11,13,17,19,23,31,37} : Finset ℕ) := by
  classical
  have he : 7 ≤ n.factorization 3 := by omega
  have val (p) (pm : p ∈ T) := ((mem p).mp pm).2.2
  have prime (p) (pm : p ∈ T) := And.intro ((mem p).mp pm).1 ((mem p).mp pm).2.1
  have bal := nine_balance hn ha he3 he T ∅ tdef (by simp) (by simp)
  simp only [Finset.prod_empty,mul_one] at bal
  by_cases m5 : 5 ∈ T
  · by_cases m7 : 7 ∈ T
    · by_cases m11 : 11 ∈ T
      · by_cases m13 : 13 ∈ T
        · by_cases m17 : 17 ∈ T
          · by_cases m19 : 19 ∈ T
            · by_cases m23 : 23 ∈ T
              · by_cases m29 : 29 ∈ T
                · have hb := component_charge (k:=2) hn (by decide : Nat.Prime 5) (by decide) ({19,29} : Finset ℕ) (fun _ : ℕ => 1) (by
                    intro p pm
                    simp only [Finset.mem_insert,Finset.mem_singleton] at pm
                    rcases pm with rfl | rfl
                    · exact ⟨by simpa using (val 19 m19), by decide⟩
                    · exact ⟨by simpa using (val 29 m29), by decide⟩) (by decide +kernel)
                  have hv := val 5 m5
                  omega
                · by_cases m31 : 31 ∈ T
                  · by_cases m37 : 37 ∈ T
                    · have equal : T = ({5,7,11,13,17,19,23,31,37} : Finset ℕ) := (Finset.eq_of_subset_of_card_le (by
                        intro p pm
                        simp only [Finset.mem_insert,Finset.mem_singleton] at pm
                        rcases pm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        all_goals assumption) (by rw [card]; decide +kernel)).symm
                      have info : ∀ p ∈ ({43,47,53} : Finset ℕ), p.Prime ∧ 5 ≤ p ∧ p ≠ 19 ∧ 5 ∣ 1+p^2 := by decide +kernel
                      have away : ∀ p ∈ ({43,47,53} : Finset ℕ), p ∉ T := by rw [equal]; decide +kernel
                      have bad (p) (pm : p ∈ ({43,47,53} : Finset ℕ)) : n.factorization p ≠ 1 ∧ n.factorization p ≠ 2 :=
                        ⟨fun hh => away p pm ((mem p).mpr ⟨(info p pm).1,(info p pm).2.1,hh⟩),
                         blocked_square hn (val 5 m5) (val 19 m19) (info p pm).2.2.1 (info p pm).2.2.2⟩
                      have tightened := nine_balance hn ha he3 he T ({43,47,53} : Finset ℕ) tdef (fun p pm => ⟨(info p pm).1,(info p pm).2.1⟩) bad
                      rw [equal] at tightened
                      exact False.elim ((by decide +kernel : ¬ ((2:ℚ) ≤ ((1 + ((2:ℚ)^24)⁻¹)*(1 + ((3:ℚ)^7)⁻¹)*(10951/10000)) *
                        (∏ p ∈ ({43,47,53} : Finset ℕ), ((p:ℚ)^3 + 1)/(p*(p^2+1))) *
                        ∏ p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ), (p:ℚ)*(p+1)/(p^2+1))) tightened)
                    · exact False.elim (head_excludes card prime 7 41 ({29,37} : Finset ℕ) ({5,7,11,13,17,19,23,31,41} : Finset ℕ) (by
                        intro p pm
                        simp only [Finset.mem_insert,Finset.mem_singleton] at pm
                        rcases pm with rfl | rfl
                        all_goals assumption) head_7_29_37 bal)
                  · exact False.elim (head_excludes card prime 7 41 ({29,31} : Finset ℕ) ({5,7,11,13,17,19,23,37,41} : Finset ℕ) (by
                      intro p pm
                      simp only [Finset.mem_insert,Finset.mem_singleton] at pm
                      rcases pm with rfl | rfl
                      all_goals assumption) head_7_29_31 bal)
              · exact False.elim (head_excludes card prime 7 37 ({23} : Finset ℕ) ({5,7,11,13,17,19,29,31,37} : Finset ℕ) (by
                  intro p pm
                  simp only [Finset.mem_insert,Finset.mem_singleton] at pm
                  rcases pm with rfl
                  all_goals assumption) head_7_23 bal)
            · exact False.elim (head_excludes card prime 7 37 ({19} : Finset ℕ) ({5,7,11,13,17,23,29,31,37} : Finset ℕ) (by
                intro p pm
                simp only [Finset.mem_insert,Finset.mem_singleton] at pm
                rcases pm with rfl
                all_goals assumption) head_7_19 bal)
          · exact False.elim (head_excludes card prime 7 37 ({17} : Finset ℕ) ({5,7,11,13,19,23,29,31,37} : Finset ℕ) (by
              intro p pm
              simp only [Finset.mem_insert,Finset.mem_singleton] at pm
              rcases pm with rfl
              all_goals assumption) head_7_17 bal)
        · exact False.elim (head_excludes card prime 7 37 ({13} : Finset ℕ) ({5,7,11,17,19,23,29,31,37} : Finset ℕ) (by
            intro p pm
            simp only [Finset.mem_insert,Finset.mem_singleton] at pm
            rcases pm with rfl
            all_goals assumption) head_7_13 bal)
      · exact False.elim (head_excludes card prime 7 37 ({11} : Finset ℕ) ({5,7,13,17,19,23,29,31,37} : Finset ℕ) (by
          intro p pm
          simp only [Finset.mem_insert,Finset.mem_singleton] at pm
          rcases pm with rfl
          all_goals assumption) head_7_11 bal)
    · exact False.elim (head_excludes card prime 7 37 ({7} : Finset ℕ) ({5,11,13,17,19,23,29,31,37} : Finset ℕ) (by
        intro p pm
        simp only [Finset.mem_insert,Finset.mem_singleton] at pm
        rcases pm with rfl
        all_goals assumption) head_7_7 bal)
  · exact False.elim (head_excludes card prime 7 37 ({5} : Finset ℕ) ({7,11,13,17,19,23,29,31,37} : Finset ℕ) (by
      intro p pm
      simp only [Finset.mem_insert,Finset.mem_singleton] at pm
      rcases pm with rfl
      all_goals assumption) head_7_5 bal)

/-- The surviving nine primes use every factor of 3, and 19 uses the only factor of 5. -/
theorem remaining_core {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 24 ≤ n.factorization 2) (he : n.factorization 3 = 5)
    (support : ∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) ↔
      p ∈ ({5,7,11,13,17,19,23,31,37}:Finset ℕ)) :
    4 ∣ n.factorization 2 ∧ 61^2 ∣ n := by
  have val (p) (hp : p ∈ ({5,7,11,13,17,19,23,31,37}:Finset ℕ)) := ((support p).mpr hp).2.2
  have included (p) (h : p ∈ ({5,7,11,13,17,19,23,31,37}:Finset ℕ)) : p ∈ n.primeFactors :=
    Finsupp.mem_support_iff.mpr (show n.factorization p ≠ 0 by rw [val p h]; decide)
  have h5 := val 5 (by decide)
  have h19 := val 19 (by decide)
  have h2 : 2 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (by omega : n.factorization 2 ≠ 0)
  have even : Even (n.factorization 2) := by
    by_contra no
    have odd := Nat.not_even_iff_odd.mp no
    have div : 3 ∣ 2^n.factorization 2+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
    let F : Finset ℕ := {2,5,11,17,23}
    have sub : F ⊆ n.primeFactors := by
      intro p hp
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact h2
      all_goals exact included _ (by decide)
    have hb := odd_charge_le hn Nat.prime_three (by decide) F sub
      (fun p => if p=17 then 2 else 1) (by
        intro p hp
        simp only [F,Finset.mem_insert,Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · simpa using div
        all_goals rw [val _ (by decide)]; decide)
    have sum : (∑ p ∈ F, (if p=17 then 2 else 1 : ℕ)) = 6 := by decide
    omega
  have four : 4 ∣ n.factorization 2 := by
    by_contra no
    obtain ⟨v,hv⟩ := even
    have odd : Odd v := by rw [Nat.odd_iff]; omega
    have div : 5 ∣ 2^n.factorization 2+1 := by
      rw [show n.factorization 2 = 2*v by omega,pow_mul]
      simpa using odd.nat_add_dvd_pow_add_pow 4 1
    have sub : ({2,19}:Finset ℕ) ⊆ n.primeFactors := by
      intro p pm
      simp only [Finset.mem_insert,Finset.mem_singleton] at pm
      rcases pm with rfl | rfl
      · exact h2
      · exact Finsupp.mem_support_iff.mpr (by omega : n.factorization 19 ≠ 0)
    have hb := odd_charge_le hn Nat.prime_five (by decide) {2,19} sub
      (fun _ => 1) (by
        intro p pm
        simp only [Finset.mem_insert,Finset.mem_singleton] at pm
        rcases pm with rfl | rfl
        · simpa using div
        · rw [h19]; decide)
    have sum : (∑ p ∈ ({2,19}:Finset ℕ), (1:ℕ)) = 2 := by decide
    omega
  have lower := component_charge (k:=1) hn (by decide : Nat.Prime 61) (by decide) {3} (fun _ => 5)
    (by intro p pm; obtain rfl := Finset.mem_singleton.mp pm; exact ⟨he,by decide⟩) (by decide)
  have no : n.factorization 61 ≠ 1 := fun eq =>
    (by decide : 61 ∉ ({5,7,11,13,17,19,23,31,37}:Finset ℕ))
      ((support 61).mp ⟨by decide,by decide,eq⟩)
  exact ⟨four, ((show Nat.Prime 61 by decide).pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2.H2 := by
  classical
  rintro ⟨A,one⟩ ⟨B,many⟩
  refine ⟨max 24 (max A B),?_⟩
  intro n hn S rep sc he nine guard table five seven
  by_cases large : 24 ≤ padicValNat 2 n
  · let T := (n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)
    have ha : 24 ≤ n.factorization 2 := by simpa only [Nat.factorization_def _ Nat.prime_two] using large
    by_cases ten : 10 ≤ T.card
    · exact (many n hn S rep sc he ten guard table five seven large).trans
        ((le_max_right A B).trans (le_max_right ..))
    · change 9 ≤ T.card at nine
      have card : T.card = 9 := by omega
      have mem (p : ℕ) : p ∈ T ↔ p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1 := by
        constructor
        · intro pm
          obtain ⟨q,eq⟩ := Finset.mem_filter.mp pm
          obtain ⟨pm,lo⟩ := Finset.mem_filter.mp q
          exact ⟨Nat.prime_of_mem_primeFactors pm,lo,eq⟩
        · rintro ⟨_,lo,eq⟩
          have pm : p ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (by omega : n.factorization p ≠ 0)
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨pm,lo⟩,eq⟩
      have six : n.factorization 3 ≠ 6 := by
        intro eq
        have ht := table 6 (by decide)
        rw [eq] at ht
        exact ht (by decide)
      have classify : n.factorization 3 = 5 ∧ T = ({5,7,11,13,17,19,23,31,37}:Finset ℕ) := by
        by_cases h : n.factorization 3 = 3
        · exact case_3 hn ha he h T rfl card mem
        by_cases h' : n.factorization 3 = 4
        · exact case_4 hn ha he h' T rfl card mem
        by_cases h'' : n.factorization 3 = 5
        · exact case_5 hn ha he h'' T rfl card mem
        exact case_7 hn ha he (by omega) T rfl card mem
      have support (p : ℕ) := (mem p).symm.trans (show p ∈ T ↔ p ∈
        ({5,7,11,13,17,19,23,31,37}:Finset ℕ) by rw [classify.2])
      obtain ⟨four,sixty⟩ := remaining_core hn ha classify.1 support
      have div : 4 ∣ padicValNat 2 n := by simpa only [Nat.factorization_def _ Nat.prime_two] using four
      exact (one n hn large classify.1 sixty div support).trans ((le_max_left A B).trans (le_max_right ..))
  · exact (by omega : padicValNat 2 n ≤ 24).trans (le_max_left ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1
