import OMAStatements.S_arxiv_2609_30098

/-! Amplification by independent small recursive trees, followed by a
diagonal choice of the exponent. -/

namespace OMA.R_arxiv_2609_30098_R1
open Filter OMA.S_arxiv_2609_30098
open scoped Topology Classical

private theorem probability_mem_interval (n : ℕ) (x : ℝ) :
    0 ≤ probabilityOfLargeSubtree n x ∧ probabilityOfLargeSubtree n x ≤ 1 := by
  classical
  unfold probabilityOfLargeSubtree
  constructor
  · positivity
  · have : Nonempty (AttachmentChoices n) := ⟨fun i => ⟨0, by omega⟩⟩
    apply (div_le_one (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card
      (AttachmentChoices n × AttachmentChoices n))).mpr
    exact_mod_cast Finset.card_le_univ _

private theorem exponent_grid :
    let a := fun k : ℕ => 1-1/((k : ℝ)+2)
    (∀ k, 0 < a k ∧ a k < 1) ∧ Tendsto (fun k => a k * a k) atTop (𝓝 1) := by
  dsimp only
  constructor
  · intro k
    have h : (1:ℝ) < k+2 := by exact_mod_cast (show 1 < k + 2 by omega)
    constructor
    · have := (div_lt_one (by positivity : (0:ℝ) < k+2)).mpr h
      linarith
    · have := one_div_pos.mpr (by positivity : (0:ℝ) < k+2)
      linarith
  · have hi : Tendsto (fun k : ℕ => 1 / ((k:ℝ)+2)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop))
    have h1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using (h1.sub hi).mul (h1.sub hi)


private theorem diagonal_exponents {P : ℕ → ℝ → ℝ} {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 1))
    (hP : ∀ k, Tendsto (fun n => P n (b k)) atTop (𝓝 1)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun n => P n (1 - ε n)) atTop (𝓝 1) := by
  classical
  have hN : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      dist (P n (b k)) 1 < 1 / ((k:ℝ) + 1) := by
    intro k
    apply eventually_atTop.mp
    exact Metric.tendsto_nhds.mp (hP k) _ (by positivity)
  choose N hN using hN
  let idx := fun n => Nat.findGreatest (fun k => N k ≤ n) n
  have hi : Tendsto idx atTop atTop := by
    rw [tendsto_atTop]
    intro k
    filter_upwards [eventually_ge_atTop (max k (N k))] with n hn
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  refine ⟨fun n => 1 - b (idx n), ?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hb.comp hi)
  · simp only [sub_sub_cancel]
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    have hz : Tendsto (fun n => 1 / ((idx n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hi
    filter_upwards [hz.eventually_lt_const hδ, eventually_ge_atTop (N 0)] with n hsmall hn
    exact lt_trans (hN (idx n) n (Nat.findGreatest_spec (P := fun k => N k ≤ n) (m := 0) (Nat.zero_le _) hn)) hsmall


private theorem mean_bound {n : ℕ} (b : ℝ)
    (M : AttachmentChoices n × AttachmentChoices n → ℕ)
    (hle : ∀ w, M w ≤ n)
    (hfeas : ∀ w, 0 < M w → HasCommonSubtree w.1 w.2 (M w)) :
    (∑ w, (M w : ℝ)) / Fintype.card (AttachmentChoices n × AttachmentChoices n) ≤
      (n:ℝ)^b + n * probabilityOfLargeSubtree n b := by
  classical
  let G := fun w : AttachmentChoices n × AttachmentChoices n => ∃ size : ℕ,
    (n:ℝ)^b ≤ (size:ℝ) ∧ HasCommonSubtree w.1 w.2 size
  let good := Finset.univ.filter G
  let N := Fintype.card (AttachmentChoices n × AttachmentChoices n)
  have hN : (0:ℝ) < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hb : 0 ≤ (n:ℝ)^b := Real.rpow_nonneg (by positivity) _
  have hsum : (∑ w, (M w:ℝ)) ≤ ∑ w, ((n:ℝ)^b + if G w then (n:ℝ) else 0) := by
    apply Finset.sum_le_sum
    intro w hw
    by_cases hg : G w
    · simp only [if_pos hg]
      linarith [show (M w:ℝ) ≤ n by exact_mod_cast hle w]
    · simp only [if_neg hg, add_zero]
      by_contra! hbad
      have hpos : 0 < M w := by exact_mod_cast (hb.trans_lt hbad)
      exact hg ⟨M w, hbad.le, hfeas w hpos⟩
  have heq : (∑ w, ((n:ℝ)^b + if G w then (n:ℝ) else 0)) =
      (N:ℝ)*(n:ℝ)^b + good.card*n := by
    rw [Finset.sum_add_distrib, ← Finset.sum_filter]
    simp [N, good]
  rw [heq] at hsum
  change (∑ w, (M w:ℝ)) / N ≤ (n:ℝ)^b + (n:ℝ)*(good.card / (N:ℝ))
  apply (div_le_iff₀ hN).mpr
  apply hsum.trans_eq
  field_simp [ne_of_gt hN]

private theorem max_mean_bound (n : ℕ) (b : ℝ) :
    (∑ w : AttachmentChoices n × AttachmentChoices n,
      (Nat.findGreatest (fun s => HasCommonSubtree w.1 w.2 s) n : ℝ)) /
        Fintype.card (AttachmentChoices n × AttachmentChoices n) ≤
      (n:ℝ)^b + n * probabilityOfLargeSubtree n b := by
  classical
  exact mean_bound b _ (fun _ => Nat.findGreatest_le n)
    (fun _ hp => Nat.findGreatest_of_ne_zero rfl hp.ne')


private lemma subpolynomial_probability (P : ℕ → ℝ → ℝ) (M : ℕ → ℝ)
    (hm : ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ᶠ n : ℕ in atTop, (n:ℝ)^γ ≤ M n)
    (htail : ∀ n : ℕ, ∀ b : ℝ, M n ≤ (n:ℝ)^b + (n:ℝ) * P n b)
    {b δ : ℝ} (hb : 0 < b) (hb' : b < 1) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-δ) ≤ P n b := by
  let x := max b (1-δ)
  have hbx : b ≤ x := le_max_left _ _
  have hdx : 1-δ ≤ x := le_max_right _ _
  have hx : x < 1 := max_lt hb' (by linarith)
  obtain ⟨γ,hxγ,hγ⟩ := exists_between hx
  have hg : 0 < γ := hb.trans_le (hbx.trans hxγ.le)
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^(γ-x)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hm γ hg hγ,hlim.eventually_ge_atTop 2,eventually_ge_atTop 1] with n hM hbig hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have h1 := Real.rpow_le_rpow_of_exponent_le hn1 hbx
  have h2 := Real.rpow_le_rpow_of_exponent_le hn1 hdx
  have h3 : 2 * (n:ℝ)^x ≤ (n:ℝ)^γ := by
    calc
      2 * (n:ℝ)^x ≤ (n:ℝ)^(γ-x) * (n:ℝ)^x :=
        mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hn0.le _)
      _ = (n:ℝ)^γ := by rw [← Real.rpow_add hn0, sub_add_cancel]
  have he : (n:ℝ)^(1-δ) = (n:ℝ)*(n:ℝ)^(-δ) := by
    rw [sub_eq_add_neg,Real.rpow_add hn0,Real.rpow_one]
  apply (mul_le_mul_iff_right₀ hn0).mp
  rw [← he]
  linarith [htail n b]


private theorem amplify_subpolynomial (P : ℕ → ℝ → ℝ)
    (hP : ∀ n x, P n x ∈ Set.Icc 0 1)
    (hblock : ∀ n m k : ℕ, 2 ≤ n → 1 ≤ k → k ≤ n → 1 ≤ m → m ≤ n →
      ∀ x y : ℝ, (n:ℝ)^x ≤ (m:ℝ)^y →
        1 - P n x ≤ 2*(k:ℝ)^2*(m:ℝ)/((n:ℝ)-1) + (1-P m y)^k)
    {a b : ℝ} (ha : 0 < a) (ha' : a < 1) (hb : 0 < b)
    (hseed : ∀ d : ℝ, 0 < d → ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-d) ≤ P n b) :
    Tendsto (fun n => P n (a*b)) atTop (𝓝 1) := by
  let s := (1-a)/4
  have hs : 0 < s := by dsimp [s]; linarith
  have hs' : s < 1 := by dsimp [s]; linarith
  have hgap : 0 < 1 - (2*s+a) := by dsimp [s]; linarith
  let m := fun n : ℕ => ⌈(n:ℝ)^a⌉₊
  let k := fun n : ℕ => ⌈(n:ℝ)^s⌉₊
  have hm : Tendsto m atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)
  have hcut := (((tendsto_rpow_neg_atTop hgap).comp tendsto_natCast_atTop_atTop).const_mul 32)
  have hfail := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_rpow_atTop (by linarith : 0 < s/2)).comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n : ℕ => 32*(n:ℝ)^(-(1-(2*s+a))) + Real.exp (-((n:ℝ)^(s/2))))
      atTop (𝓝 0) := by simpa using hcut.add hfail
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hlim.eventually_lt_const hε, eventually_ge_atTop 2,
    hm.eventually (hseed (s/2) (by linarith))] with n herr hn hmn
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hn1 : 1 ≤ (n:ℝ) := by linarith
  have ceilBounds (u : ℝ) (hu : 0 < u) (hu' : u < 1) :
      1 ≤ ⌈(n:ℝ)^u⌉₊ ∧ ⌈(n:ℝ)^u⌉₊ ≤ n ∧
        (⌈(n:ℝ)^u⌉₊:ℝ) ≤ 2*(n:ℝ)^u := by
    have hpow := Real.one_le_rpow hn1 hu.le
    have hupp := Nat.ceil_lt_add_one (Real.rpow_nonneg hn0.le u)
    have hlow := Nat.le_ceil ((n:ℝ)^u)
    refine ⟨?_, Nat.ceil_le.mpr ?_, by linarith⟩
    · exact_mod_cast (show (1:ℝ) ≤ ⌈(n:ℝ)^u⌉₊ by linarith)
    · simpa using Real.rpow_le_rpow_of_exponent_le hn1 hu'.le
  obtain ⟨hm1, hmn', hm2⟩ := ceilBounds a ha ha'
  obtain ⟨hk1, hkn', hk2⟩ := ceilBounds s hs hs'
  have hpow : (n:ℝ)^(a*b) ≤ (m n:ℝ)^b := by
    rw [Real.rpow_mul hn0.le]
    exact Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) hb.le
  have hblk := hblock n (m n) (k n) hn hk1 hkn' hm1 hmn' _ _ hpow
  have hE : 2*(k n:ℝ)^2*(m n:ℝ)/((n:ℝ)-1) ≤ 32*(n:ℝ)^(-(1-(2*s+a))) := by
    calc
      _ ≤ 2*(2*(n:ℝ)^s)^2*(2*(n:ℝ)^a)/((n:ℝ)/2) := by
        gcongr
        · linarith
      _ = _ := by
        rw [neg_sub, Real.rpow_sub hn0, Real.rpow_one, Real.rpow_add hn0,
          mul_comm 2 s, Real.rpow_mul hn0.le, Real.rpow_two]
        ring
  have hprob := ((Real.rpow_le_rpow_of_nonpos (x := (m n:ℝ)) (y := (n:ℝ))
    (by exact_mod_cast (show 0 < m n from hm1))
    (by exact_mod_cast hmn') (by linarith : -(s/2) ≤ 0))).trans hmn
  have hprod : (n:ℝ)^(s/2) ≤ (k n:ℝ)*P (m n) b := by
    calc
      _ = (n:ℝ)^s*(n:ℝ)^(-(s/2)) := by rw [← Real.rpow_add hn0]; congr 1; ring
      _ ≤ _ := mul_le_mul (Nat.le_ceil _) hprob (by positivity) (by positivity)
  have hR : (1-P (m n) b)^(k n) ≤ Real.exp (-((n:ℝ)^(s/2))) := by
    calc
      _ ≤ (Real.exp (-P (m n) b))^(k n) :=
        pow_le_pow_left₀ (sub_nonneg.mpr (hP _ _).2)
          (by linarith [Real.add_one_le_exp (-P (m n) b)]) _
      _ = Real.exp ((k n:ℝ)*(-P (m n) b)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hP n (a*b)).2)]
  exact lt_of_le_of_lt (by linarith only [hblk, hE, hR]) herr

/-- A near-linear lower bound in expectation on the largest common subtree. -/
def H1 : Prop := ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ᶠ n : ℕ in atTop,
    (n:ℝ)^γ ≤ (∑ w : AttachmentChoices n × AttachmentChoices n,
      (Nat.findGreatest (fun s => HasCommonSubtree w.1 w.2 s) n : ℝ)) /
        Fintype.card (AttachmentChoices n × AttachmentChoices n)

/-- Failure amplification using the k descendant families of the first k
seed vertices. The error allows for families with fewer than m vertices. -/
def H2 : Prop := ∀ n m k : ℕ, 2 ≤ n → 1 ≤ k → k ≤ n → 1 ≤ m → m ≤ n →
    ∀ x y : ℝ, (n:ℝ)^x ≤ (m:ℝ)^y →
      1 - probabilityOfLargeSubtree n x ≤ 2*(k:ℝ)^2*(m:ℝ)/((n:ℝ)-1) +
        (1 - probabilityOfLargeSubtree m y)^k

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_30098.main := by
  intro hmean hblock
  let a (k : ℕ) : ℝ := 1 - 1 / ((k:ℝ) + 2)
  apply diagonal_exponents (b := fun k => a k * a k) exponent_grid.2
  intro k
  obtain ⟨ha, ha'⟩ := exponent_grid.1 k
  apply amplify_subpolynomial _ probability_mem_interval hblock ha ha' ha
  intro δ hδ
  exact subpolynomial_probability _ _ hmean max_mean_bound ha ha' hδ

end OMA.R_arxiv_2609_30098_R1
