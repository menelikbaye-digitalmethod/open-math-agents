import OMAStatements.S_mo_147406
import Mathlib

open OMA.S_mo_147406 Finset Filter

private def blk (p : ℕ → ℕ → ℝ) (k : ℕ) : ℝ := p (Nat.sqrt k) (k - Nat.sqrt k ^ 2)

private noncomputable def ind (t x : ℝ) : ℝ := if x < t then 1 else 0

private theorem blk_add (p : ℕ → ℕ → ℝ) (s j : ℕ) (hj : j ≤ s + s) :
    blk p (s ^ 2 + j) = p s j := by
  unfold blk; rw [Nat.sqrt_add_eq' s hj]; simp

private theorem sum_blk (p : ℕ → ℕ → ℝ) (G : ℝ → ℝ) (S : ℕ) :
    ∑ k ∈ range (S ^ 2), G (blk p k) = ∑ s ∈ range S, ∑ j ∈ range (2 * s + 1), G (p s j) := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [show (S + 1) ^ 2 = S ^ 2 + (2 * S + 1) by ring, sum_range_add, ih, sum_range_succ (n := S)]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [blk_add]
    simp at hj; omega

private theorem sum_odd (S : ℕ) : ∑ s ∈ range S, (2 * (s:ℝ) + 1) = (S:ℝ) ^ 2 := by
  induction S with
  | zero => simp
  | succ S ih => rw [sum_range_succ, ih]; push_cast; ring

private theorem Icc_range (F : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Icc 1 N, F (k - 1) = ∑ k ∈ range N, F k := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Icc_succ_top (by omega), sum_range_succ, ih]; simp

section
variable (p : ℕ → ℕ → ℝ)
  (hp : ∀ s j : ℕ, j < 2 * s + 1 → p s j ∈ Set.Ico ((j:ℝ) / (2 * s + 1)) ((j + 1) / (2 * s + 1)))
include hp

private theorem blk_mem (n : ℕ) : blk p n ∈ Set.Ico (0:ℝ) 1 := by
  have h1 := Nat.sqrt_le' n
  have h2 := Nat.lt_succ_sqrt' n
  set S := Nat.sqrt n
  have hj : n - S ^ 2 < 2 * S + 1 := by rw [Nat.succ_eq_add_one] at h2; nlinarith [Nat.sub_add_cancel h1]
  obtain ⟨a, b⟩ := hp S (n - S ^ 2) hj
  have hm : (0:ℝ) < 2 * S + 1 := by positivity
  have hj' : ((n - S ^ 2 : ℕ) : ℝ) + 1 ≤ 2 * S + 1 := by exact_mod_cast hj
  refine ⟨le_trans (by positivity) a, lt_of_lt_of_le b ?_⟩
  rw [div_le_one hm]; exact hj'

private theorem block_bound (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (s : ℕ) :
    |∑ j ∈ range (2 * s + 1), ind t (p s j) - t * (2 * s + 1)| ≤ 1 := by
  have hm : (0:ℝ) < 2 * s + 1 := by positivity
  have htm : 0 ≤ t * (2 * s + 1) := by positivity
  rw [abs_le]; constructor
  · have hfl : ⌊t * (2 * s + 1)⌋₊ ≤ 2 * s + 1 := by
      have := Nat.floor_le htm
      have : (⌊t * (2 * s + 1)⌋₊ : ℝ) ≤ ((2 * s + 1 : ℕ) : ℝ) := by push_cast; nlinarith
      exact_mod_cast this
    have hlt := Nat.lt_floor_add_one (t * (2 * s + 1))
    have : (⌊t * (2 * s + 1)⌋₊ : ℝ) ≤ ∑ j ∈ range (2 * s + 1), ind t (p s j) := by
      calc (⌊t * (2 * s + 1)⌋₊ : ℝ) = ∑ j ∈ range ⌊t * (2 * s + 1)⌋₊, (1:ℝ) := by simp
        _ = ∑ j ∈ range ⌊t * (2 * s + 1)⌋₊, ind t (p s j) := by
            refine sum_congr rfl fun j hj => ?_
            have hj := mem_range.1 hj
            obtain ⟨_, b⟩ := hp s j (by omega)
            have : ((j:ℝ) + 1) ≤ t * (2 * s + 1) := by
              have : ((j + 1 : ℕ) : ℝ) ≤ ⌊t * (2 * s + 1)⌋₊ := by exact_mod_cast hj
              push_cast at this; linarith [Nat.floor_le htm]
            have : ((j:ℝ) + 1) / (2 * s + 1) ≤ t := by rw [div_le_iff₀ hm]; linarith
            simp [ind, show p s j < t by linarith]

        _ ≤ _ := by
            refine sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hfl) fun j _ _ => ?_
            unfold ind; split_ifs <;> norm_num
    linarith
  · have hce := Nat.ceil_lt_add_one htm
    have : ∑ j ∈ range (2 * s + 1), ind t (p s j) ≤ (⌈t * (2 * s + 1)⌉₊ : ℝ) := by
      calc ∑ j ∈ range (2 * s + 1), ind t (p s j)
          ≤ ∑ j ∈ range (2 * s + 1), (if j < ⌈t * (2 * s + 1)⌉₊ then (1:ℝ) else 0) := by
            refine sum_le_sum fun j hj => ?_
            have hj := mem_range.1 hj
            obtain ⟨a, _⟩ := hp s j hj
            unfold ind
            split_ifs with h1 h2 <;> try norm_num
            exfalso; apply h2
            rw [Nat.lt_ceil]
            rw [div_le_iff₀ hm] at a; nlinarith
        _ ≤ _ := by
            rw [sum_boole]
            have : (range (2 * s + 1)).filter (fun j => j < ⌈t * (2 * s + 1)⌉₊)
                ⊆ range ⌈t * (2 * s + 1)⌉₊ := by
              intro j; simp only [mem_filter, mem_range]; omega
            exact_mod_cast (card_le_card this).trans (card_range _).le
    linarith

private theorem count_bound (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (N : ℕ) :
    |∑ k ∈ range N, ind t (blk p k) - t * N| ≤ 3 * Nat.sqrt N := by
  have h1 := Nat.sqrt_le' N
  have h2 := Nat.lt_succ_sqrt' N
  set S := Nat.sqrt N
  set r := N - S ^ 2 with hr
  have hrS : r ≤ 2 * S := by rw [Nat.succ_eq_add_one] at h2; nlinarith [Nat.sub_add_cancel h1]
  have hN : N = S ^ 2 + r := by omega
  have hsplit : ∑ k ∈ range N, ind t (blk p k)
      = ∑ s ∈ range S, ∑ j ∈ range (2 * s + 1), ind t (p s j) + ∑ j ∈ range r, ind t (p S j) := by
    rw [hN, sum_range_add, sum_blk]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [blk_add]; simp at hj; omega
  have hA : |∑ s ∈ range S, ∑ j ∈ range (2 * s + 1), ind t (p s j) - t * (S:ℝ) ^ 2| ≤ S := by
    rw [← sum_odd, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun s _ => block_bound p hp t ht0 ht1 s).trans ?_
    simp
  have hB0 : 0 ≤ ∑ j ∈ range r, ind t (p S j) :=
    sum_nonneg fun j _ => by unfold ind; split_ifs <;> norm_num
  have hB1 : ∑ j ∈ range r, ind t (p S j) ≤ r := by
    calc _ ≤ ∑ j ∈ range r, (1:ℝ) := sum_le_sum fun j _ => by unfold ind; split_ifs <;> norm_num
      _ = r := by simp
  have hrS' : (r:ℝ) ≤ 2 * S := by exact_mod_cast hrS
  have hN' : (N:ℝ) = (S:ℝ) ^ 2 + r := by exact_mod_cast hN
  rw [hsplit, hN']
  rw [abs_le] at hA ⊢
  constructor <;> nlinarith [hA.1, hA.2]

private theorem tend (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Tendsto (fun N : ℕ => (∑ k ∈ range N, ind t (blk p k)) / N) atTop (nhds t) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hg : Tendsto (fun N : ℕ => 3 * (Real.sqrt N)⁻¹) atTop (nhds 0) := by
    have := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop.const_mul 3
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _) ?_ hg
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.norm_eq_abs]
  have hb := count_bound p hp t ht0 ht1 N
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hs : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.2 hN'
  rw [show (∑ k ∈ range N, ind t (blk p k)) / N - t
      = (∑ k ∈ range N, ind t (blk p k) - t * N) / N by field_simp, abs_div, abs_of_pos hN',
    div_le_iff₀ hN']
  calc _ ≤ 3 * Real.sqrt N := by linarith
    _ = 3 * (Real.sqrt N)⁻¹ * (Real.sqrt N * Real.sqrt N) := by field_simp
    _ = _ := by rw [Real.mul_self_sqrt hN'.le]

private theorem equi : EquiDistrib (fun k => blk p (k - 1)) := by
  refine ⟨fun k _ => blk_mem p hp _, fun c d hc hcd hd => ?_⟩
  have hcount : ∀ N : ℕ, (({k : ℕ | k ∈ Icc 1 N ∧ blk p (k - 1) ∈ Set.Ico c d}.ncard : ℕ) : ℝ)
      = ∑ k ∈ range N, ind d (blk p k) - ∑ k ∈ range N, ind c (blk p k) := by
    intro N
    rw [← coe_filter, Set.ncard_coe_finset, card_filter]
    push_cast
    rw [← sum_sub_distrib,
      ← Icc_range (fun k => ind d (blk p k) - ind c (blk p k))]
    refine sum_congr rfl fun k _ => ?_
    simp only [ind, Set.mem_Ico]
    split_ifs with h1 h2 h3 <;> norm_num <;>
      first | linarith [h1.1, h1.2] | exact h1 ⟨not_lt.1 ‹¬blk p (k - 1) < c›, ‹blk p (k - 1) < d›⟩ | linarith
  have := (tend p hp d (hc.trans hcd) hd).sub (tend p hp c hc (hcd.trans hd))
  refine this.congr fun N => ?_
  rw [hcount, sub_div]

end

private theorem key (f : ℝ → ℝ) (L : ℝ)
    (H : ∀ a : ℕ → ℝ, EquiDistrib a →
      Tendsto (fun N : ℕ => (1 / (N:ℝ)) * ∑ k ∈ Icc 1 N, f (a k)) atTop (nhds L))
    (p q : ℕ → ℕ → ℝ)
    (hp : ∀ s j : ℕ, j < 2 * s + 1 → p s j ∈ Set.Ico ((j:ℝ) / (2 * s + 1)) ((j + 1) / (2 * s + 1)))
    (hq : ∀ s j : ℕ, j < 2 * s + 1 → q s j ∈ Set.Ico ((j:ℝ) / (2 * s + 1)) ((j + 1) / (2 * s + 1)))
    (c : ℝ) (hc : 0 < c)
    (hs : ∀ s : ℕ, c * (2 * s + 1) ≤ ∑ j ∈ range (2 * s + 1), (f (p s j) - f (q s j))) : False := by
  have T := (H _ (equi p hp)).sub (H _ (equi q hq))
  rw [sub_self] at T
  have T2 := T.comp (tendsto_pow_atTop (α := ℕ) two_ne_zero)
  have hge : ∀ S : ℕ, 1 ≤ S → c ≤ ((fun N : ℕ => (1 / (N:ℝ)) * ∑ k ∈ Icc 1 N, f (blk p (k - 1))
      - (1 / (N:ℝ)) * ∑ k ∈ Icc 1 N, f (blk q (k - 1))) ∘ fun S : ℕ => S ^ 2) S := by
    intro S hS
    simp only [Function.comp]
    rw [Icc_range (fun k => f (blk p k)), Icc_range (fun k => f (blk q k)), sum_blk, sum_blk,
      ← mul_sub, ← sum_sub_distrib]
    simp_rw [← sum_sub_distrib]
    have hS' : (0:ℝ) < S := by exact_mod_cast hS
    have : c * (S:ℝ) ^ 2 ≤ ∑ s ∈ range S, ∑ j ∈ range (2 * s + 1), (f (p s j) - f (q s j)) := by
      rw [← sum_odd, mul_sum]; exact sum_le_sum fun s _ => hs s
    push_cast
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    exact this
  exact absurd (ge_of_tendsto T2 (eventually_atTop.2 ⟨1, hge⟩)) (not_le.2 hc)

private theorem upper (f : ℝ → ℝ) (L : ℝ)
    (H : ∀ a : ℕ → ℝ, EquiDistrib a →
      Tendsto (fun N : ℕ => (1 / (N:ℝ)) * ∑ k ∈ Icc 1 N, f (a k)) atTop (nhds L)) :
    ∃ M, ∀ x ∈ Set.Ico (0:ℝ) 1, f x ≤ M := by
  by_contra hne
  push Not at hne
  choose x hx hfx using hne
  obtain ⟨Mf, hMf⟩ : ∃ Mf : ℕ → ℝ, ∀ s : ℕ,
      Mf s = ∑ j ∈ range (2 * s + 1), |f ((j:ℝ) / (2 * s + 1))| + (2 * s + 1) := ⟨_, fun _ => rfl⟩
  obtain ⟨j0, hj0⟩ : ∃ j0 : ℕ → ℕ, ∀ s : ℕ, j0 s = ⌊x (Mf s) * (2 * s + 1)⌋₊ := ⟨_, fun _ => rfl⟩
  have hfl : ∀ s : ℕ, (j0 s : ℝ) / (2 * s + 1) ≤ x (Mf s) ∧ x (Mf s) < ((j0 s : ℝ) + 1) / (2 * s + 1)
      ∧ j0 s < 2 * s + 1 := by
    intro s
    have hm : (0:ℝ) < 2 * s + 1 := by positivity
    obtain ⟨h0, h1⟩ := hx (Mf s)
    have hnn : 0 ≤ x (Mf s) * (2 * s + 1) := by positivity
    have a := Nat.floor_le hnn
    have b := Nat.lt_floor_add_one (x (Mf s) * (2 * s + 1))
    rw [← hj0] at a b
    refine ⟨by rw [div_le_iff₀ hm]; exact a, by rw [lt_div_iff₀ hm]; exact b, ?_⟩
    have : (j0 s : ℝ) < ((2 * s + 1 : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  refine key f L H (fun s j => if j = j0 s then x (Mf s) else (j:ℝ) / (2 * s + 1))
    (fun s j => (j:ℝ) / (2 * s + 1)) ?_ ?_ 1 one_pos ?_
  · intro s j hj
    have hm : (0:ℝ) < 2 * s + 1 := by positivity
    split_ifs with h
    · subst h; exact ⟨(hfl s).1, (hfl s).2.1⟩
    · exact ⟨le_rfl, div_lt_div_of_pos_right (lt_add_one _) hm⟩
  · intro s j hj
    have hm : (0:ℝ) < 2 * s + 1 := by positivity
    exact ⟨le_rfl, div_lt_div_of_pos_right (lt_add_one _) hm⟩
  · intro s
    rw [sum_eq_single (j0 s)]
    · rw [if_pos rfl]
      have h1 := hfx (Mf s)
      have h3 := hMf s
      have h2 : |f ((j0 s : ℝ) / (2 * s + 1))| ≤ ∑ j ∈ range (2 * s + 1), |f ((j:ℝ) / (2 * s + 1))| :=
        single_le_sum (f := fun j : ℕ => |f ((j:ℝ) / (2 * s + 1))|) (fun j _ => abs_nonneg _)
          (mem_range.2 (hfl s).2.2)
      linarith [le_abs_self (f ((j0 s : ℝ) / (2 * s + 1)))]
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (mem_range.2 (hfl s).2.2) h

private theorem cont (f : ℝ → ℝ) (L : ℝ)
    (H : ∀ a : ℕ → ℝ, EquiDistrib a →
      Tendsto (fun N : ℕ => (1 / (N:ℝ)) * ∑ k ∈ Icc 1 N, f (a k)) atTop (nhds L)) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ico (0:ℝ) 1)), ContinuousAt f x := by
  classical
  by_contra hne
  rw [MeasureTheory.ae_iff, MeasureTheory.Measure.restrict_apply' measurableSet_Ico] at hne
  obtain ⟨D, hD⟩ : ∃ D : ℕ → Set ℝ, ∀ n, D n = {x | ∀ δ > 0, ∃ y z : ℝ, |y - x| < δ ∧ |z - x| < δ
      ∧ 1 / ((n:ℝ) + 1) ≤ f y - f z} := ⟨_, fun _ => rfl⟩
  have hsub : {x | ¬ContinuousAt f x} ∩ Set.Ico (0:ℝ) 1 ⊆ ⋃ n, (D n ∩ Set.Ico 0 1) := by
    rintro x ⟨hx, hxI⟩
    simp only [Set.mem_ofPred_eq, Metric.continuousAt_iff] at hx
    push Not at hx
    obtain ⟨ε, hε, hδ⟩ := hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine Set.mem_iUnion.2 ⟨n, ?_, hxI⟩
    rw [hD]
    intro δ hδpos
    obtain ⟨y, hy, hfy⟩ := hδ δ hδpos
    rw [Real.dist_eq] at hy hfy
    rcases le_abs'.1 hfy with h | h
    · exact ⟨x, y, by simpa using hδpos, hy, by linarith⟩
    · exact ⟨y, x, hy, by simpa using hδpos, by linarith⟩
  obtain ⟨n, hn⟩ : ∃ n, MeasureTheory.volume (D n ∩ Set.Ico (0:ℝ) 1) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_iUnion_null hall))
  have hfin : MeasureTheory.volume (D n ∩ Set.Ico (0:ℝ) 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ico])
      (MeasureTheory.measure_mono Set.inter_subset_right)
  set η := (MeasureTheory.volume (D n ∩ Set.Ico (0:ℝ) 1)).toReal with hη
  have hηpos : 0 < η := ENNReal.toReal_pos hn hfin
  set ε : ℝ := 1 / ((n:ℝ) + 1) with hε
  have hεpos : 0 < ε := by positivity
  have hch : ∀ s j : ℕ, ∃ y z : ℝ, y ∈ Set.Ico ((j:ℝ) / (2 * s + 1)) ((j + 1) / (2 * s + 1)) ∧
      z ∈ Set.Ico ((j:ℝ) / (2 * s + 1)) ((j + 1) / (2 * s + 1)) ∧ 0 ≤ f y - f z ∧
      ((∃ y z : ℝ, y ∈ Set.Ico ((j:ℝ) / (2 * s + 1)) ((j + 1) / (2 * s + 1)) ∧
        z ∈ Set.Ico ((j:ℝ) / (2 * s + 1)) ((j + 1) / (2 * s + 1)) ∧ ε ≤ f y - f z) →
        ε ≤ f y - f z) := by
    intro s j
    by_cases hb : ∃ y z : ℝ, y ∈ Set.Ico ((j:ℝ) / (2 * s + 1)) ((j + 1) / (2 * s + 1)) ∧
        z ∈ Set.Ico ((j:ℝ) / (2 * s + 1)) ((j + 1) / (2 * s + 1)) ∧ ε ≤ f y - f z
    · obtain ⟨y, z, hy, hz, hyz⟩ := hb
      exact ⟨y, z, hy, hz, by linarith, fun _ => hyz⟩
    · have hm : (0:ℝ) < 2 * s + 1 := by positivity
      have hmem : (j:ℝ) / (2 * s + 1) ∈ Set.Ico ((j:ℝ) / (2 * s + 1)) ((j + 1) / (2 * s + 1)) :=
        ⟨le_rfl, div_lt_div_of_pos_right (lt_add_one _) hm⟩
      exact ⟨_, _, hmem, hmem, by simp, fun h => absurd h hb⟩
  choose p q hp hq hpq hbad using hch
  refine key f L H p q (fun s j _ => hp s j) (fun s j _ => hq s j) (ε * η) (by positivity) ?_
  intro s
  have hm : (0:ℝ) < 2 * s + 1 := by positivity
  set bad := (range (2 * s + 1)).filter (fun j : ℕ => ∃ y z : ℝ,
    y ∈ Set.Ico ((j:ℝ) / (2 * s + 1)) ((j + 1) / (2 * s + 1)) ∧
    z ∈ Set.Ico ((j:ℝ) / (2 * s + 1)) ((j + 1) / (2 * s + 1)) ∧ ε ≤ f y - f z) with hbaddef
  have hcov : D n ∩ Set.Ico (0:ℝ) 1 ⊆ (⋃ j ∈ bad, Set.Ico ((j:ℝ) / (2 * s + 1)) ((j + 1) / (2 * s + 1)))
      ∪ ↑((range (2 * s + 2)).image (fun j : ℕ => (j:ℝ) / (2 * s + 1))) := by
    rintro x ⟨hxD, hx0, hx1⟩
    have hnn : 0 ≤ x * (2 * s + 1) := by positivity
    have h1 := Nat.floor_le hnn
    have h2 := Nat.lt_floor_add_one (x * (2 * s + 1))
    set j := ⌊x * (2 * s + 1)⌋₊
    have hjm : j < 2 * s + 1 := by
      have : (j : ℝ) < ((2 * s + 1 : ℕ) : ℝ) := by push_cast; nlinarith
      exact_mod_cast this
    rcases eq_or_lt_of_le h1 with heq | hlt
    · right
      simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio]
      exact ⟨j, by omega, by rw [div_eq_iff hm.ne']; linarith⟩
    · left
      simp only [Set.mem_iUnion]
      have ha : (j:ℝ) / (2 * s + 1) < x := by rw [div_lt_iff₀ hm]; linarith
      have hb : x < ((j:ℝ) + 1) / (2 * s + 1) := by rw [lt_div_iff₀ hm]; linarith
      refine ⟨j, mem_filter.2 ⟨mem_range.2 hjm, ?_⟩, ha.le, hb⟩
      rw [hD] at hxD
      obtain ⟨y, z, hy, hz, hyz⟩ := hxD (min (x - j / (2 * s + 1)) ((j + 1) / (2 * s + 1) - x))
        (lt_min (by linarith) (by linarith))
      have hy1 := min_le_left (x - j / (2 * s + 1)) ((j + 1) / (2 * s + 1) - x)
      have hy2 := min_le_right (x - j / (2 * s + 1)) ((j + 1) / (2 * s + 1) - x)
      rw [abs_lt] at hy hz
      exact ⟨y, z, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hyz⟩
  have hle : MeasureTheory.volume (D n ∩ Set.Ico (0:ℝ) 1)
      ≤ (bad.card : ENNReal) * ENNReal.ofReal (1 / (2 * s + 1)) := by
    calc _ ≤ _ := MeasureTheory.measure_mono hcov
      _ ≤ _ := MeasureTheory.measure_union_le _ _
      _ ≤ ∑ j ∈ bad, MeasureTheory.volume (Set.Ico ((j:ℝ) / (2 * s + 1)) ((j + 1) / (2 * s + 1)))
          + 0 := add_le_add (MeasureTheory.measure_biUnion_finset_le _ _)
            (le_of_eq (Set.Finite.measure_zero (finite_toSet _) _))
      _ = _ := by
        rw [add_zero]
        simp only [Real.volume_Ico]
        rw [sum_congr rfl fun (j : ℕ) _ => congrArg ENNReal.ofReal (show
          ((j:ℝ) + 1) / (2 * s + 1) - (j:ℝ) / (2 * s + 1) = 1 / (2 * s + 1) by
            rw [← sub_div, add_sub_cancel_left])]
        rw [sum_const, nsmul_eq_mul]
  have hle' := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (by simp)) hle
  rw [← hη, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at hle'
  have hcnt : η * (2 * s + 1) ≤ bad.card := by
    rw [mul_one_div, le_div_iff₀ hm] at hle'; exact hle'
  calc ε * η * (2 * s + 1) ≤ ε * bad.card := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcnt hεpos.le
    _ = ∑ j ∈ bad, ε := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j ∈ bad, (f (p s j) - f (q s j)) := sum_le_sum fun j hj => hbad s j (mem_filter.1 hj).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => hpq s j

theorem OMA.solution : type_of% @OMA.S_mo_147406.main := by
  intro f _ H
  refine ⟨?_, cont f _ H⟩
  obtain ⟨M1, h1⟩ := upper f _ H
  obtain ⟨M2, h2⟩ := upper (fun x => -f x) (-(∫ x in Set.Ico (0:ℝ) 1, f x)) (fun a ha => by
    have := (H a ha).neg
    simpa [sum_neg_distrib, mul_neg] using this)
  exact ⟨max M1 M2, fun x hx => abs_le.2 ⟨by linarith [h2 x hx, le_max_right M1 M2],
    (h1 x hx).trans (le_max_left _ _)⟩⟩
