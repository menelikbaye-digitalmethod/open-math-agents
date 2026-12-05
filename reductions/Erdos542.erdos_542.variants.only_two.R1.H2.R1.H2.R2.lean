import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R1_H2_R1

/-! The upper-half fibers of distinct denominators are disjoint. Their exact
harmonic weights reduce the task to a packing problem on lower denominators.
Families with a common divisor are settled unconditionally, including the
even case by separating quotient two from the larger quotients. -/

-- Reduction Erdos542.erdos_542.variants.only_two.R1.H2.R1.H2.R2 of step Erdos542.erdos_542.variants.only_two.R1.H2.R1.H2
-- Credit: @William7743
namespace OMA.R_Erdos542_erdos_542_variants_only_two_R1_H2_R1_H2_R2
open Finset

/-- The primitive, saturated family consists entirely of odd denominators. -/
def H1 : Prop := ∀ (n : ℕ) (C : Finset ℕ), C ⊆ Icc 6 (n/2) → Erdos542.IsLcmFree n C →
    (∃ a ∈ C, a*a ≤ n) → (∀ d : ℕ, 2 ≤ d → ∃ c ∈ C, ¬ d ∣ c) →
    (29/50 : ℚ) < ∑ c ∈ C, (1:ℚ)/c →
    (∀ x ∈ Icc 6 (n/2), x ∉ C → ∃ c ∈ C, Nat.lcm x c ≤ n) →
    (∀ c ∈ C, ¬ 2 ∣ c) →
    let D := fun k : ℕ => ∑ j ∈ Icc (k/2+1) k, (1:ℚ)/j
    (∑ c ∈ C, (1-D (n/c))/c) ≤ 1-D n

/-- In a mixed family, bound the gain on even members by the budget left by odd ones. -/
def H2 : Prop := ∀ (n : ℕ) (C : Finset ℕ), C ⊆ Icc 6 (n/2) → Erdos542.IsLcmFree n C →
    (∃ a ∈ C, a*a ≤ n) → (∀ d : ℕ, 2 ≤ d → ∃ c ∈ C, ¬ d ∣ c) →
    (29/50 : ℚ) < ∑ c ∈ C, (1:ℚ)/c →
    (∀ x ∈ Icc 6 (n/2), x ∉ C → ∃ c ∈ C, Nat.lcm x c ≤ n) →
    (∃ c ∈ C, 2 ∣ c) →
    let D := fun k : ℕ => ∑ j ∈ Icc (k/2+1) k, (1:ℚ)/j
    (∑ c ∈ C.filter (fun c => 2 ∣ c), (1-D (n/c))/c) ≤
      1-D n-(∑ c ∈ C.filter (fun c => ¬ 2 ∣ c), (1-D (n/c))/c)

lemma fiber (n b : ℕ) (hb : 0 < b) :
    ((Icc (n/2+1) n).filter (fun x => b ∣ x)) = (Icc ((n/b)/2+1) (n/b)).image (b*·) := by
  ext x
  simp only [mem_filter, mem_image, mem_Icc]
  constructor
  · rintro ⟨⟨hx, hn⟩, j, rfl⟩
    refine ⟨j, ⟨?_, (Nat.le_div_iff_mul_le hb).2 (by simpa [Nat.mul_comm] using hn)⟩, rfl⟩
    rw [Nat.div_div_eq_div_mul]
    apply Nat.succ_le_of_lt
    apply (Nat.div_lt_iff_lt_mul (by positivity)).2
    have := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).1 (show n/2 < b*j by omega)
    nlinarith
  · rintro ⟨j, ⟨hj, hq⟩, rfl⟩
    refine ⟨⟨?_, by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hb).1 hq⟩, dvd_mul_right _ _⟩
    apply Nat.succ_le_of_lt
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
    rw [Nat.div_div_eq_div_mul] at hj
    have := (Nat.div_lt_iff_lt_mul (by positivity : 0 < b*2)).1 (show n/(b*2)<j by omega)
    nlinarith

lemma mass_fiber (n b : ℕ) (hb : 0 < b) :
    (∑ j ∈ ((Icc (n/2+1) n).filter (fun x => b ∣ x)), (1:ℚ)/j) = (∑ j ∈ (Icc ((n/b)/2+1) (n/b)), (1:ℚ)/j)/b := by
  rw [fiber n b hb]
  rw [sum_image (by intro i hi j hj h; exact Nat.eq_of_mul_eq_mul_left hb h), sum_div]
  apply sum_congr rfl
  intro i _
  push_cast
  ring

theorem gain_identity (n : ℕ) (B : Finset ℕ) (hf : Erdos542.IsLcmFree n B) :
    (∑ j ∈ B, (1:ℚ)/j) + (∑ j ∈ ((Icc (n/2+1) n).filter (fun x => ∀ b ∈ B, ¬ b ∣ x)), (1:ℚ)/j) = (∑ j ∈ (Icc (n/2+1) n), (1:ℚ)/j) + ∑ b ∈ B, (1-(∑ j ∈ (Icc ((n/b)/2+1) (n/b)), (1:ℚ)/j))/b := by
  classical
  let F (b : ℕ) := (Icc (n/2+1) n).filter (fun x => b ∣ x)
  have hp : (↑B : Set ℕ).PairwiseDisjoint F := by
    intro b hb c hc hbc
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨hx',hd⟩ := mem_filter.mp hx
    have hl := Nat.lcm_dvd hd (mem_filter.mp hy).2
    have hxpos : 0 < x := by have := (mem_Icc.mp hx').1; omega
    exact (not_lt_of_ge ((Nat.le_of_dvd hxpos hl).trans (mem_Icc.mp hx').2)) (hf.2 hb hc hbc)
  have he : B.biUnion F ∪ ((Icc (n/2+1) n).filter (fun x => ∀ b ∈ B, ¬ b ∣ x)) = (Icc (n/2+1) n) := by
    ext x
    simp only [F,mem_union,mem_biUnion,mem_filter]
    by_cases hx : x ∈ (Icc (n/2+1) n) <;> simp [hx]
    exact Classical.em _ |>.imp_right (by push Not; tauto)
  have hdis : Disjoint (B.biUnion F) ((Icc (n/2+1) n).filter (fun x => ∀ b ∈ B, ¬ b ∣ x)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hy).2 b hb (mem_filter.mp hx).2
  have hsum : (∑ j ∈ (Icc (n/2+1) n), (1:ℚ)/j) = (∑ b ∈ B, (∑ j ∈ (Icc ((n/b)/2+1) (n/b)), (1:ℚ)/j)/b) + (∑ j ∈ ((Icc (n/2+1) n).filter (fun x => ∀ b ∈ B, ¬ b ∣ x)), (1:ℚ)/j) := by
    conv_lhs => rw [← he, sum_union hdis, sum_biUnion hp]
    congr 1
    apply sum_congr rfl
    intro b hb
    exact mass_fiber _ _ (mem_Icc.mp (hf.1 hb)).1
  rw [hsum]
  simp only [sub_div, sum_sub_distrib]
  ring

lemma half_le_D (q : ℕ) (hq : 0 < q) : 1/2 ≤ (∑ j ∈ (Icc (q/2+1) q), (1:ℚ)/j) := by
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  have h : (∑ _j ∈ (Icc (q/2+1) q), (1:ℚ)/q) ≤ (∑ j ∈ (Icc (q/2+1) q), (1:ℚ)/j) := by
    apply sum_le_sum
    intro j hj
    obtain ⟨h1,h2⟩ := mem_Icc.mp hj
    exact one_div_le_one_div_of_le (by exact_mod_cast (show 0<j by omega)) (by exact_mod_cast h2)
  have hc : (Icc (q/2+1) q).card = q-q/2 := by simp [Nat.card_Icc]
  rw [sum_const, nsmul_eq_mul, hc] at h
  refine le_trans ?_ h
  rw [mul_one_div, le_div_iff₀ hq']
  have : q ≤ 2*(q-q/2) := by omega
  have hh : (q:ℚ) ≤ ((q-q/2:ℕ):ℚ)*2 := by exact_mod_cast (by omega : q ≤ (q-q/2)*2)
  linarith

private lemma env_step (k : ℕ) : (∑ j ∈ Ico ((k+1)+1) (2*(k+1)+2), (1:ℚ)/j) ≤ (∑ j ∈ Ico (k+1) (2*k+2), (1:ℚ)/j) := by
  let u := 2*k+2
  have h : (1:ℚ)/(u:ℕ) + 1/(u+1:ℕ) ≤ 1/(k+1:ℕ) := by
    have hle : (1:ℚ)/(u+1:ℕ) ≤ 1/u :=
      one_div_le_one_div_of_le (by dsimp [u]; positivity) (by exact_mod_cast (by omega : u≤u+1))
    have he : (1:ℚ)/u + 1/u = 1/(k+1:ℕ) := by dsimp [u]; push_cast; field_simp; ring
    linarith
  have hle : k+2 ≤ u := by dsimp [u]; omega
  change (∑ j ∈ Ico (k+2) (2*(k+1)+2), (1:ℚ)/j) ≤ ∑ j ∈ Ico (k+1) u, (1:ℚ)/j
  rw [show 2*(k+1)+2=u+2 by dsimp [u]; omega,
    ← sum_Ico_consecutive _ hle (by omega : u ≤ u+2),
    ← sum_Ico_consecutive _ (by omega : k+1 ≤ k+2) hle]
  have hcut : (∑ j ∈ Ico u (u+2), (1:ℚ)/j) = 1/u + 1/(u+1:ℕ) := by
    rw [show u+2=(u+1)+1 by omega, sum_Ico_succ_top (by omega)]
    simp
  rw [hcut]
  simpa [add_comm] using add_le_add_left h (∑ j ∈ Ico (k+2) u, (1:ℚ)/j)

theorem D_le (n : ℕ) (hn : 36 ≤ n) : (∑ j ∈ (Icc (n/2+1) n), (1:ℚ)/j) ≤ 71/100 := by
  let k := n/2
  have hs : (Icc (n/2+1) n) ⊆ Ico (k+1) (2*k+2) := by
    intro j hj
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
    apply mem_Ico.mpr
    dsimp [k]
    omega
  have h0 : (∑ j ∈ (Icc (n/2+1) n), (1:ℚ)/j) ≤ (∑ j ∈ Ico (k+1) (2*k+2), (1:ℚ)/j) := sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
  have hk : 18 ≤ k := by dsimp [k]; omega
  have h1 : (∑ j ∈ Ico (k+1) (2*k+2), (1:ℚ)/j) ≤ (∑ j ∈ Ico (18+1:ℕ) (2*18+2), (1:ℚ)/j) := (antitone_nat_of_succ_le (f := fun k : ℕ => ∑ j ∈ Ico (k+1) (2*k+2), (1:ℚ)/j) env_step) hk
  exact h0.trans (h1.trans (by decide +kernel))

theorem half_budget (n : ℕ) (B : Finset ℕ) (hf : Erdos542.IsLcmFree n B) (hn : 36 ≤ n) :
    (∑ j ∈ B, (1:ℚ)/j) + (∑ j ∈ ((Icc (n/2+1) n).filter (fun x => ∀ b ∈ B, ¬ b ∣ x)), (1:ℚ)/j) ≤ 71/100 + (∑ j ∈ B, (1:ℚ)/j) / 2 := by
  rw [gain_identity _ _ hf]
  apply add_le_add (D_le n hn)
  rw [sum_div]
  apply sum_le_sum
  intro b hb
  obtain ⟨hb1,hbn⟩ := mem_Icc.mp (hf.1 hb)
  have hq := half_le_D (n/b) (Nat.div_pos hbn hb1)
  have hb' : (0:ℚ)<b := by exact_mod_cast hb1
  calc
    _ ≤ (1/2:ℚ)/b := div_le_div_of_nonneg_right (by linarith) hb'.le
    _ = _ := by ring

private lemma D_even_step (k : ℕ) (hk : 0 < k) : (∑ j ∈ (Icc ((2*k)/2+1) (2*k)), (1:ℚ)/j) ≤ (∑ j ∈ (Icc ((2*(k+1))/2+1) (2*(k+1))), (1:ℚ)/j) := by
  let u := 2*k+1
  have hu : k+2 ≤ u := by dsimp [u]; omega
  have hc (s : ℕ) : (∑ j ∈ (Icc ((2*s)/2+1) (2*s)), (1:ℚ)/j) = ∑ j ∈ Ico (s+1) (2*s+1), (1:ℚ)/j := by
    have h : Icc (s+1) (2*s) = Ico (s+1) (2*s+1) := by ext x; simp
    simp [h]
  rw [hc,hc]
  change (∑ j ∈ Ico (k+1) u, (1:ℚ)/j) ≤ ∑ j ∈ Ico (k+2) (2*(k+1)+1), (1:ℚ)/j
  rw [show 2*(k+1)+1=u+2 by dsimp [u]; omega,
    ← sum_Ico_consecutive _ (by omega : k+1≤k+2) hu,
    ← sum_Ico_consecutive _ hu (by omega : u≤u+2)]
  have hcut : (∑ j ∈ Ico u (u+2), (1:ℚ)/j) = 1/u + 1/(u+1:ℕ) := by
    rw [show u+2=(u+1)+1 by omega, sum_Ico_succ_top (by omega)]; simp
  rw [hcut]
  have he : (1:ℚ)/(k+1:ℕ) = 1/(u+1:ℕ) + 1/(u+1:ℕ) := by
    dsimp [u]; push_cast; field_simp; ring
  have hle : (1:ℚ)/(u+1:ℕ) ≤ 1/u :=
    one_div_le_one_div_of_le (by dsimp [u]; positivity) (by exact_mod_cast (by omega : u ≤ u+1))
  have hh : (∑ j ∈ Ico (k+1) (k+2), (1:ℚ)/j) = 1/(k+1:ℕ) := by simp
  rw [hh]
  linarith

lemma D_lower_four (q : ℕ) (hq : 4 ≤ q) : 7/12 ≤ (∑ j ∈ (Icc (q/2+1) q), (1:ℚ)/j) := by
  let k := q/2
  have hk : 2 ≤ k := by dsimp [k]; omega
  have haux : ∀ t : ℕ, 2≤t → (∑ j ∈ (Icc (4/2+1:ℕ) 4), (1:ℚ)/j) ≤ (∑ j ∈ (Icc ((2*t)/2+1) (2*t)), (1:ℚ)/j) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact ih.trans (D_even_step k (by omega))
  have hs : (Icc ((2*k)/2+1) (2*k)) ⊆ (Icc (q/2+1) q) := by
    dsimp [k]; intro j hj; apply mem_Icc.mpr
    obtain ⟨h1,h2⟩ := mem_Icc.mp hj; omega
  exact (show (7/12:ℚ) ≤ (∑ j ∈ (Icc (4/2+1:ℕ) 4), (1:ℚ)/j) by decide +kernel).trans
    ((haux k hk).trans (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)))

private lemma charge (n b : ℕ) (hb : 0 < b) (hn : 2*b ≤ n) :
    48*(n:ℚ)*((1-(∑ j ∈ (Icc ((n/b)/2+1) (n/b)), (1:ℚ)/j))/b) ≤
      25*(n/b:ℕ) + (if n < 3*b then 10 else 0) +
        (if n < 3*b ∧ 5*b < 2*n then 12 else 0) := by
  let q := n/b
  have hq : 2 ≤ q := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  have hlt : n < (q+1)*b := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self q)
  have hbr : (0:ℚ)<b := by exact_mod_cast hb
  have hnr : (0:ℚ)≤ n := by positivity
  change 48*(n:ℚ)*((1-(∑ j ∈ (Icc (q/2+1) q), (1:ℚ)/j))/b) ≤ 25*(q:ℚ) + _ + _
  rw [← mul_div_assoc, div_le_iff₀ hbr]
  by_cases h2 : n < 3*b
  · have he : q=2 := by have := (Nat.div_lt_iff_lt_mul hb).2 h2; dsimp [q] at *; omega
    rw [he, show (∑ j ∈ (Icc (2/2+1:ℕ) 2), (1:ℚ)/j) = 1/2 by decide +kernel]
    have hr : (n:ℚ) < 3*b := by exact_mod_cast h2
    by_cases hs : 5*b < 2*n
    · simp [h2,hs]; linarith
    · have hsr : 2*(n:ℚ) ≤ 5*b := by exact_mod_cast (by omega : 2*n ≤ 5*b)
      simp [h2,hs]; linarith
  · simp only [h2,false_and,if_false,add_zero]
    have h3 : 3≤q := (Nat.le_div_iff_mul_le hb).2 (by omega)
    have hr : (n:ℚ) < ((q:ℚ)+1)*b := by exact_mod_cast hlt
    rcases eq_or_lt_of_le h3 with he|he
    · rw [←he, show (∑ j ∈ (Icc (3/2+1:ℕ) 3), (1:ℚ)/j)=5/6 by decide +kernel]
      rw [←he] at hr
      push_cast at *
      linarith
    · have hD := D_lower_four q (by omega)
      have hqb : 4*(b:ℚ) ≤ (q:ℚ)*b := mul_le_mul_of_nonneg_right (by exact_mod_cast (show 4≤q by omega)) hbr.le
      nlinarith [mul_le_mul_of_nonneg_left hD hnr]

private lemma even_packing (n : ℕ) (B : Finset ℕ) (hf : Erdos542.IsLcmFree n B)
    (hb : ∀ b ∈ B, 6 ≤ b ∧ 2 ∣ b) :
    ∑ b ∈ B, n/b ≤ n/2-2 := by
  let F (b : ℕ) := (Icc 1 (n/b)).image (b*·)
  have memF {b x : ℕ} (h : x ∈ F b) (h1 : 0 < b) : b ∣ x ∧ b ≤ x ∧ x ≤ n := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
    exact ⟨dvd_mul_right _ _, by nlinarith, by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le h1).1 hj2⟩
  have hp : (↑B : Set ℕ).PairwiseDisjoint F := by
    intro b h c h' hbc
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨hd,hbx,hxn⟩ := memF hx (mem_Icc.mp (hf.1 h)).1
    have hc := memF hy (mem_Icc.mp (hf.1 h')).1
    have h6 := (hb b h).1
    exact (not_lt_of_ge ((Nat.le_of_dvd (by omega) (Nat.lcm_dvd hd hc.1)).trans hxn)) (hf.2 h h' hbc)
  let S := (Icc 3 (n/2)).image (2*·)
  have hs : B.biUnion F ⊆ S := by
    intro x hx
    obtain ⟨b,h,hx⟩ := mem_biUnion.mp hx
    have hb' := hb b h
    obtain ⟨hd,hbx,hxn⟩ := memF hx (by omega)
    obtain ⟨j,rfl⟩ := dvd_trans hb'.2 hd
    exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩
  have hh := card_le_card hs
  rw [card_biUnion hp] at hh
  calc
    _ = ∑ b ∈ B, (F b).card := by
      apply sum_congr rfl
      intro b h
      have h1 := (mem_Icc.mp (hf.1 h)).1
      have hinj : Function.Injective (b*·) := fun _ _ he => Nat.eq_of_mul_eq_mul_left h1 he
      simp [F,card_image_of_injective _ hinj,Nat.card_Icc]
    _ ≤ S.card := hh
    _ ≤ n/2-2 := (card_image_le.trans (by simp [Nat.card_Icc]))

theorem all_even (n : ℕ) (B : Finset ℕ) (hf : Erdos542.IsLcmFree n B)
    (hb : ∀ b ∈ B, 6 ≤ b ∧ b ≤ n/2 ∧ 2 ∣ b) (hn : 36 ≤ n) :
    (∑ j ∈ B, (1:ℚ)/j) + (∑ j ∈ ((Icc (n/2+1) n).filter (fun x => ∀ b ∈ B, ¬ b ∣ x)), (1:ℚ)/j) ≤ 1 := by
  classical
  let P := B.filter (fun b => n<3*b)
  let T := B.filter (fun b => n<3*b ∧ 5*b<2*n)
  have hP : P ⊆ (Icc (n/6+1) (n/4)).image (2*·) := by
    intro b h
    obtain ⟨hb1,hb2⟩ := mem_filter.mp h
    obtain ⟨_,hbn,j,rfl⟩ := hb _ hb1
    exact mem_image.mpr ⟨j,mem_Icc.mpr (by omega),rfl⟩
  have hT : T ⊆ (Icc (n/6+1) (n/5)).image (2*·) := by
    intro b h
    obtain ⟨hb1,hb2,hb3⟩ := mem_filter.mp h
    obtain ⟨_,_,j,rfl⟩ := hb _ hb1
    exact mem_image.mpr ⟨j,mem_Icc.mpr (by omega),rfl⟩
  have cp := (card_le_card hP).trans card_image_le
  have ct := (card_le_card hT).trans card_image_le
  simp only [Nat.card_Icc] at cp ct
  have pbound : 12*(P.card:ℚ) ≤ n+12 := by exact_mod_cast (by omega : 12*P.card ≤ n+12)
  have tbound : 30*(T.card:ℚ) ≤ n+30 := by exact_mod_cast (by omega : 30*T.card ≤ n+30)
  have ep := even_packing n B hf (fun b h => ⟨(hb b h).1,(hb b h).2.2⟩)
  have eb : 2*(∑ b ∈ B, ((n/b:ℕ):ℚ)) ≤ n-4 := by
    have he : 2*(∑ b ∈ B,n/b)+4 ≤ n := by omega
    have he' : 2*(∑ b ∈ B,((n/b:ℕ):ℚ))+4 ≤ n := by exact_mod_cast he
    linarith
  have hc := sum_le_sum (s := B) (fun b h => charge n b (by have := (hb b h).1; omega) (by have := (hb b h).2.1; omega))
  rw [← mul_sum] at hc
  simp only [sum_add_distrib, ← mul_sum] at hc
  have pcount : (∑ b ∈ B, if n<3*b then (10:ℚ) else 0) = 10*P.card := by
    rw [← sum_filter]; simp [P,mul_comm]
  have tcount : (∑ b ∈ B, if n<3*b ∧ 5*b<2*n then (12:ℚ) else 0) = 12*T.card := by
    rw [← sum_filter]; simp [T,mul_comm]
  rw [pcount,tcount] at hc
  have hg : (∑ b ∈ B, (1-(∑ j ∈ (Icc ((n/b)/2+1) (n/b)), (1:ℚ)/j))/b) ≤ 29/100 := by
    by_contra! h
    have hpos : (0:ℚ)<n := by exact_mod_cast (show 0<n by omega)
    nlinarith [mul_lt_mul_of_pos_left h hpos]
  rw [gain_identity n B hf]
  linarith [D_le n hn,hg]

/-- A common divisor at least three suffices by charging the entire multiples
of each selected b to the n/d permitted slots. -/
theorem common_large (n d : ℕ) (B : Finset ℕ) (hf : Erdos542.IsLcmFree n B)
    (hd : 3 ≤ d) (hb : ∀ b ∈ B, d ∣ b ∧ 2*b ≤ n) (hn : 36 ≤ n) :
    (∑ j ∈ B, (1:ℚ)/j) + (∑ j ∈ ((Icc (n/2+1) n).filter (fun x => ∀ b ∈ B, ¬ b ∣ x)), (1:ℚ)/j) ≤ 1 := by
  let F (b : ℕ) := (Icc 1 (n/b)).image (b*·)
  have memF {b x : ℕ} (h : x ∈ F b) (h1 : 0 < b) : b ∣ x ∧ 0 < x ∧ x ≤ n := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
    exact ⟨dvd_mul_right _ _,Nat.mul_pos h1 hj1,by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le h1).1 hj2⟩
  have hp : (↑B : Set ℕ).PairwiseDisjoint F := by
    intro b h c h' hbc
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨hd,hpos,hxn⟩ := memF hx (mem_Icc.mp (hf.1 h)).1
    have hc := memF hy (mem_Icc.mp (hf.1 h')).1
    exact (not_lt_of_ge ((Nat.le_of_dvd hpos (Nat.lcm_dvd hd hc.1)).trans hxn)) (hf.2 h h' hbc)
  have hs : B.biUnion F ⊆ (Icc 1 (n/d)).image (d*·) := by
    intro x hx
    obtain ⟨b,h,hx⟩ := mem_biUnion.mp hx
    obtain ⟨hdiv,hpos,hxn⟩ := memF hx (mem_Icc.mp (hf.1 h)).1
    obtain ⟨j,rfl⟩ := dvd_trans (hb b h).1 hdiv
    exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨by cases j <;> simp_all,
      (Nat.le_div_iff_mul_le (by omega)).2 (by simpa [Nat.mul_comm] using hxn)⟩,rfl⟩
  have bound : ∑ b ∈ B, n/b ≤ n/d := by
    have hh := (card_le_card hs).trans card_image_le
    rw [card_biUnion hp,Nat.card_Icc] at hh
    calc
      _ = ∑ b ∈ B, (F b).card := by
        apply sum_congr rfl
        intro b h
        have h1 := (mem_Icc.mp (hf.1 h)).1
        have hinj : Function.Injective (b*·) := fun _ _ he => Nat.eq_of_mul_eq_mul_left h1 he
        simp [F,card_image_of_injective _ hinj,Nat.card_Icc]
      _ ≤ n/d := by simpa using hh
  have charge' (b : ℕ) (h : b ∈ B) : 2*(n:ℚ)*((1:ℚ)/b) ≤ 3*(n/b:ℕ) := by
    have hpos := (mem_Icc.mp (hf.1 h)).1
    have hr : (0:ℚ)<b := by exact_mod_cast hpos
    have hq : 2 ≤ n/b := (Nat.le_div_iff_mul_le hpos).2 (hb b h).2
    have hl := (Nat.div_lt_iff_lt_mul hpos).1 (Nat.lt_succ_self (n/b))
    have h2 : 2*n ≤ 3*(n/b)*b := by nlinarith [Nat.mul_le_mul_right b hq]
    rw [← mul_div_assoc,div_le_iff₀ hr]
    exact_mod_cast (by simpa using h2)
  have hsum := sum_le_sum charge'
  rw [← mul_sum, ← mul_sum] at hsum
  have hn' : (0:ℚ)<n := by exact_mod_cast (show 0<n by omega)
  have hpack : 3*(∑ b ∈ B, ((n/b:ℕ):ℚ)) ≤ n := by
    have := (Nat.le_div_iff_mul_le (by omega : 0<d)).1 bound
    exact_mod_cast (show 3*(∑ b ∈ B,n/b) ≤ n by nlinarith [Nat.mul_le_mul_right (∑ b ∈ B,n/b) hd])
  have hmass : (∑ j ∈ B, (1:ℚ)/j) ≤ 1/2 := by
    by_contra! h
    nlinarith [mul_lt_mul_of_pos_left h hn']
  linarith [half_budget n B hf hn]

private lemma D_le_one (q : ℕ) : (∑ j ∈ (Icc (q/2+1) q), (1:ℚ)/j) ≤ 1 := by
  have hp : (0:ℚ)<(q/2+1:ℕ) := by positivity
  have h : (∑ j ∈ (Icc (q/2+1) q), (1:ℚ)/j) ≤ ∑ _j ∈ (Icc (q/2+1) q), (1:ℚ)/(q/2+1:ℕ) := by
    apply sum_le_sum
    intro j hj
    exact one_div_le_one_div_of_le hp (by exact_mod_cast (mem_Icc.mp hj).1)
  refine h.trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_one hp]
  have hc : (Icc (q/2+1) q).card = q-q/2 := by simp [Nat.card_Icc]
  rw [hc]; exact_mod_cast (by omega : q-q/2≤q/2+1)

/-- Any counterexample extends to a maximal lower family with no common factor,
reciprocal sum exceeding 29/50, and the same square-small witness. -/
theorem necessary (n : ℕ) (B : Finset ℕ) (hf : Erdos542.IsLcmFree n B)
    (hb : ∀ b ∈ B, 6 ≤ b ∧ b ≤ n/2) (ha : ∃ a ∈ B, a*a ≤ n)
    (hbad : 1 < (∑ j ∈ B, (1:ℚ)/j) + (∑ j ∈ ((Icc (n/2+1) n).filter (fun x => ∀ b ∈ B, ¬ b ∣ x)), (1:ℚ)/j)) :
    ∃ C : Finset ℕ, B ⊆ C ∧ Erdos542.IsLcmFree n C ∧ C ⊆ Icc 6 (n/2) ∧
      (∀ d : ℕ, 2 ≤ d → ∃ c ∈ C, ¬d ∣ c) ∧ 29/50 < (∑ j ∈ C, (1:ℚ)/j) ∧
      (∀ x ∈ Icc 6 (n/2), x ∉ C → ∃ c ∈ C, Nat.lcm x c ≤ n) ∧
      1 < (∑ j ∈ (Icc (n/2+1) n), (1:ℚ)/j) + ∑ c ∈ C, (1-(∑ j ∈ (Icc ((n/c)/2+1) (n/c)), (1:ℚ)/j))/c := by
  classical
  obtain ⟨a,hab,ha⟩ := ha
  have h6 := (hb _ hab).1
  have hn : 36 ≤ n := by nlinarith
  let S := (Icc 6 (n/2)).powerset.filter (fun C => B ⊆ C ∧ Erdos542.IsLcmFree n C)
  have hmem : B ∈ S := mem_filter.mpr ⟨mem_powerset.mpr (fun b h => mem_Icc.mpr (hb b h)),Subset.rfl,hf⟩
  obtain ⟨C,hcs,hmax⟩ := exists_max_image S Finset.card ⟨B,hmem⟩
  obtain ⟨hr,hsub,hfree⟩ := mem_filter.mp hcs
  have hC := mem_powerset.mp hr
  have hinc : (∑ b ∈ B,(1-(∑ j ∈ (Icc ((n/b)/2+1) (n/b)), (1:ℚ)/j))/b) ≤ ∑ c ∈ C,(1-(∑ j ∈ (Icc ((n/c)/2+1) (n/c)), (1:ℚ)/j))/c :=
    sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; exact div_nonneg (sub_nonneg.mpr (D_le_one _)) (by positivity))
  have hbadC : 1 < (∑ j ∈ C, (1:ℚ)/j) + (∑ j ∈ ((Icc (n/2+1) n).filter (fun x => ∀ b ∈ C, ¬ b ∣ x)), (1:ℚ)/j) := by
    rw [gain_identity _ _ hf] at hbad
    rw [gain_identity _ _ hfree]
    linarith
  refine ⟨C,hsub,hfree,hC,?_,?_,?_,by rwa [← gain_identity _ _ hfree]⟩
  · intro d hd
    by_contra! h
    rcases eq_or_lt_of_le hd with he|he
    · subst d
      exact (not_lt_of_ge (all_even n C hfree (fun c hc => ⟨(mem_Icc.mp (hC hc)).1,
        (mem_Icc.mp (hC hc)).2,h c hc⟩) hn)) hbadC
    · exact (not_lt_of_ge (common_large n d C hfree he (fun c hc => ⟨h c hc,
        by have := (mem_Icc.mp (hC hc)).2; omega⟩) hn)) hbadC
  · linarith [half_budget n C hfree hn]
  · intro x hx hxC
    by_contra! h
    have hpos := mem_Icc.mp hx
    have hnew : Erdos542.IsLcmFree n (insert x C) := by
      refine ⟨insert_subset (mem_Icc.mpr (by omega)) hfree.1, ?_⟩
      intro i hi j hj hij
      rcases mem_insert.mp hi with hix|hic
      · subst i
        rcases mem_insert.mp hj with hjx|hjc
        · exact (hij hjx.symm).elim
        · exact h j hjc
      · rcases mem_insert.mp hj with hjx|hjc
        · subst j
          simpa [Nat.lcm_comm] using h i hic
        · exact hfree.2 hic hjc hij
    have hm : insert x C ∈ S := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hC),
      hsub.trans (subset_insert _ _),hnew⟩
    have := hmax (insert x C) hm
    simp [card_insert_of_notMem hxC] at this

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_only_two_R1_H2_R1.H2 := by
  intro h1 h2 n B hf hb ha
  by_contra! hbad
  obtain ⟨C,hBC,hfC,hC,hd,hm,hmax,hg⟩ := necessary n B hf hb ha hbad
  obtain ⟨a,hab,ha⟩ := ha
  have haC : ∃ a ∈ C, a*a ≤ n := ⟨a,hBC hab,ha⟩
  let D := fun k : ℕ => ∑ j ∈ Icc (k/2+1) k, (1:ℚ)/j
  let w := fun c : ℕ => (1-D (n/c))/c
  change 1 < D n + ∑ c ∈ C, w c at hg
  by_cases he : ∃ c ∈ C, 2 ∣ c
  · have hh := h2 n C hC hfC haC hd hm hmax he
    change (∑ c ∈ C.filter (fun c => 2 ∣ c), w c) ≤
      1-D n-(∑ c ∈ C.filter (fun c => ¬ 2 ∣ c), w c) at hh
    have hs := sum_filter_add_sum_filter_not C (fun c => 2 ∣ c) w
    linarith
  · push Not at he
    have hh := h1 n C hC hfC haC hd hm hmax he
    change (∑ c ∈ C, w c) ≤ 1-D n at hh
    linarith

end OMA.R_Erdos542_erdos_542_variants_only_two_R1_H2_R1_H2_R2