import OMAStatements.S_mo_386375

/-!
# A forced utility imbalance in truthful cake sharing

Fix the opponent's report B = [0,1/3]. Some other report of length 1/3 must
obtain strictly more utility than B whenever the rightmost third is served
against B. The advantage can approach the entire utility of that rightmost
report from below. In particular, equal utilities on reports of equal length
are impossible, even if an allocation may underspend its budget.

The related Theorem 6.2 of Bei, Lu and Suksompong, *Truthful Cake Sharing*
(https://arxiv.org/abs/2112.05632), uses Pareto optimality and position
obliviousness. Here the gain at each iteration comes from padding the previous
allocation outside B and applying truthfulness.

Credit: @s1dny
-/

namespace OMA.R_mo_386375_R1

open Set MeasureTheory OMA.S_mo_386375

/-- Pad any small allocation to the same length as B without changing its
intersection with B. -/
def H1 : Prop := ∀ C : Set ℝ, IsU C → volume.real C < 1 / 10000 →
  ∃ A : Set ℝ, IsU A ∧ volume.real A = 1 / 3 ∧ C ⊆ A ∧
    A ∩ Icc 0 (1/3) = C ∩ Icc 0 (1/3)

/-- The remaining case: rule out positive service everywhere for a rule
admitting a challenger strictly preferred on the left-third slice. -/
def H2 : Prop := ∀ f : Set ℝ → Set ℝ → Set ℝ,
  (∀ A B, IsU A → IsU B → IsU (f A B)) →
  (∀ A B, IsU A → IsU B → f A B = f B A) →
  (∀ A B, IsU A → IsU B → volume (f A B) < ENNReal.ofReal (1 / 10000)) →
  (∀ A B, IsU A → IsU B → ∀ X, IsU X →
    volume (f X B ∩ A) ≤ volume (f A B ∩ A)) →
  (∀ ε : ℝ, 0 < ε → ∃ A : Set ℝ, IsU A ∧ volume.real A = 1/3 ∧
    volume.real (f A (Icc 0 (1/3)) ∩ Icc 0 (1/3)) +
      volume.real (f (Icc (2/3) 1) (Icc 0 (1/3)) ∩ Icc (2/3) 1) - ε <
    volume.real (f A (Icc 0 (1/3)) ∩ A)) →
  ∃ P Q, IsU P ∧ IsU Q ∧ volume (f P Q ∩ P) = 0

theorem interval_ok {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    IsU (Icc a b) := by
  exact ⟨{(a,b)}, by simp, by simpa using hab, by simpa using And.intro ha hb, by simp⟩

theorem add_interval {C : Set ℝ} (hC : IsU C) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : IsU (C ∪ Icc a b) := by
  classical
  obtain ⟨s, hs, hn, hd, rfl⟩ := hC
  refine ⟨insert (a,b) s, Finset.insert_nonempty _ _, ?_, ?_, ?_⟩
  · simpa [hab] using hn
  · simpa [ha,hb] using hd
  · rw [Finset.set_biUnion_insert, union_comm]

theorem finite_length {C : Set ℝ} (hC : IsU C) : volume C ≠ ⊤ := by
  obtain ⟨s, -, -, h, rfl⟩ := hC
  apply ne_top_of_le_ne_top (b := volume (Icc (0:ℝ) 1)) (by simp [Real.volume_Icc])
  apply measure_mono
  simp only [iUnion_subset_iff]
  exact fun p hp => Icc_subset_Icc (h p hp).1 (h p hp).2

theorem pad_allocation : H1 := by
  intro C hC hsmall
  let g (t : ℝ) := volume.real (C ∪ Icc (1/2) t)
  have fin (t : ℝ) : volume (C ∪ Icc (1/2) t) ≠ ⊤ :=
    (measure_union_lt_top (finite_length hC).lt_top (by simp [Real.volume_Icc])).ne
  have step {s t : ℝ} (hst : s ≤ t) : g t ≤ g s + (t-s) := by
    have sub : C ∪ Icc (1/2) t ⊆ (C ∪ Icc (1/2) s) ∪ Icc s t := by
      rintro z (hz | hz)
      · exact Or.inl (Or.inl hz)
      · by_cases h : z ≤ s
        · exact Or.inl (Or.inr ⟨hz.1,h⟩)
        · exact Or.inr ⟨(lt_of_not_ge h).le,hz.2⟩
    have bound := (measureReal_mono (μ := volume) sub
      (measure_union_lt_top (fin s).lt_top (by simp [Real.volume_Icc])).ne).trans
      (measureReal_union_le _ _)
    simpa [g, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hst)] using bound
  have mono : Monotone g := fun s t h =>
    measureReal_mono (union_subset_union_right C (Icc_subset_Icc_right h)) (fin t)
  have lips : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total s t with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr (mono h)), abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [step h]
    · rw [abs_of_nonneg (sub_nonneg.mpr (mono h)), abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [step h]
  have start : g (1/2) < 1/3 := by
    have h := measureReal_union_le (μ := volume) C (Icc (1/2:ℝ) (1/2))
    rw [Real.volume_real_Icc, sub_self, max_self, add_zero] at h
    change g (1/2) ≤ volume.real C at h
    linarith
  have finish : 1/3 ≤ g 1 := by
    have h := measureReal_mono (μ := volume) (s₁ := Icc (1/2:ℝ) 1)
      (s₂ := C ∪ Icc (1/2) 1) subset_union_right (fin 1)
    rw [Real.volume_real_Icc] at h
    change 1/3 ≤ volume.real (C ∪ Icc (1/2) 1)
    linarith [le_max_left ((1:ℝ)-1/2) 0]
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (by norm_num : (1/2:ℝ) ≤ 1)
    lips.continuous.continuousOn ⟨start.le,finish⟩
  have hlt : 1/2 < t := lt_of_le_of_ne ht.1 (by rintro rfl; linarith)
  refine ⟨_, add_interval hC (by norm_num) hlt ht.2, eq, subset_union_left, ?_⟩
  ext z
  constructor
  · rintro ⟨hz, hb⟩
    obtain hz | hz := hz
    · exact ⟨hz,hb⟩
    · have := hz.1
      have := hb.2
      linarith
  · exact fun hz => ⟨Or.inl hz.1,hz.2⟩

/-- With the opponent fixed to the left third, truthfulness and positive service
on the right third force an equal-length challenger whose utility advantage
approaches the service given to the right third.
No assumption on exchanging agents or using the whole budget is needed. -/
theorem forced_imbalance (pad : H1) (F : Set ℝ → Set ℝ)
    (out : ∀ X, IsU X → IsU (F X))
    (cap : ∀ X, IsU X → volume.real (F X) < 1 / 10000)
    (truth : ∀ A X, IsU A → IsU X →
      volume.real (F X ∩ A) ≤ volume.real (F A ∩ A))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : Set ℝ, IsU A ∧ volume.real A = 1/3 ∧
      volume.real (F A ∩ Icc 0 (1/3)) +
        volume.real (F (Icc (2/3) 1) ∩ Icc (2/3) 1) - ε < volume.real (F A ∩ A) := by
  let B := Icc (0:ℝ) (1/3)
  let R := Icc (2/3:ℝ) 1
  have hR : IsU R := interval_ok (by norm_num) (by norm_num) (by norm_num)
  let d := volume.real (F R ∩ R)
  have outside : F R ∩ R ⊆ F R \ B := by
    rintro z ⟨hz,hr⟩
    refine ⟨hz,fun hb => ?_⟩
    have lo := hr.1
    have hi := hb.2
    change (2:ℝ)/3 ≤ z at lo
    change z ≤ 1/3 at hi
    linarith
  by_contra! h
  have grow (n : ℕ) : ∃ X, IsU X ∧ (n:ℝ)*ε ≤ volume.real (F X) ∧
      d ≤ volume.real (F X \ B) := by
    induction n with
    | zero =>
      refine ⟨R,hR,by simp [measureReal_nonneg], ?_⟩
      exact measureReal_mono outside
        (ne_top_of_le_ne_top (finite_length (out _ hR)) (measure_mono sdiff_subset))
    | succ n ih =>
      obtain ⟨X,hX,hn,hgap⟩ := ih
      obtain ⟨A,hA,hsize,sub,hinter⟩ := pad _ (out X hX) (cap X hX)
      have gain := truth A X hA hX
      rw [inter_eq_left.mpr sub] at gain
      have bal := h A hA hsize
      have cover : F A ∩ A ⊆ (F A \ B) ∪ (A ∩ B) := by
        rintro z ⟨hz,ha⟩
        by_cases hb : z ∈ B
        · exact Or.inr ⟨ha,hb⟩
        · exact Or.inl ⟨hz,hb⟩
      have fin₁ : volume (F A \ B) ≠ ⊤ :=
        ne_top_of_le_ne_top (finite_length (out A hA)) (measure_mono sdiff_subset)
      have fin₂ : volume (A ∩ B) ≠ ⊤ :=
        ne_top_of_le_ne_top (finite_length hA) (measure_mono inter_subset_left)
      have split := (measureReal_mono (μ := volume) cover
        (measure_union_lt_top fin₁.lt_top fin₂.lt_top).ne).trans (measureReal_union_le _ _)
      change A ∩ B = F X ∩ B at hinter
      rw [hinter] at split
      have balance (Y : Set ℝ) (hY : IsU Y) :=
        measureReal_inter_add_sdiff (μ := volume) (s := F Y) (t := B)
          measurableSet_Icc (finite_length (out Y hY))
      change volume.real (F A ∩ A) ≤ volume.real (F A ∩ B) + d - ε at bal
      have gap : d ≤ volume.real (F A \ B) := by linarith [balance X hX]
      refine ⟨A,hA,?_,gap⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith [balance A hA]
  obtain ⟨n,hn⟩ := exists_nat_gt ((1/10000:ℝ)/ε)
  obtain ⟨X,hX,hnX,-⟩ := grow n
  exact (not_lt_of_ge hnX) ((cap X hX).trans ((div_lt_iff₀ hε).mp hn))

theorem main : H1 → H2 → type_of% @OMA.S_mo_386375.main := by
  rintro pad obstruction ⟨f,out,symm,cap,pos,truth⟩
  let B := Icc (0:ℝ) (1/3)
  have hB : IsU B := interval_ok (by norm_num) (by norm_num) (by norm_num)
  have hR : IsU (Icc (2/3:ℝ) 1) := interval_ok (by norm_num) (by norm_num) (by norm_num)
  have inter_fin (A X : Set ℝ) (hA : IsU A) : volume (X ∩ A) ≠ ⊤ :=
    ne_top_of_le_ne_top (finite_length hA) (measure_mono inter_subset_right)
  have bias := forced_imbalance pad (fun X => f X B) (fun X hX => out X B hX hB)
    (fun X hX => by
      have hh := ENNReal.toReal_lt_toReal (finite_length (out X B hX hB))
        (ENNReal.ofReal_ne_top : ENNReal.ofReal (1/10000:ℝ) ≠ ⊤)
      simpa [Measure.real, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/10000)]
        using hh.mpr (cap X B hX hB))
    (fun A X hA hX => (ENNReal.toReal_le_toReal (inter_fin _ _ hA)
      (inter_fin _ _ hA)).mpr (truth A B hA hB X hX))

  obtain ⟨P,Q,hP,hQ,hzero⟩ := obstruction f out symm cap truth bias
  exact (pos P Q hP hQ).ne' hzero

end OMA.R_mo_386375_R1
