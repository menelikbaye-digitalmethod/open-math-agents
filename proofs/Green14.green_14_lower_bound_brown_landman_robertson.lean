import FormalConjectures.GreensOpenProblems.«14»
import Mathlib

open Finset MeasureTheory ProbabilityTheory Filter Asymptotics

namespace G14

lemma ap_mem {n k : ℕ} (P : ℕ → Prop) (hk : 2 ≤ k) {s : Finset (Set.Icc 1 n)}
    (h : ({(x : ℕ) | x ∈ s}).IsAPOfLength k) (hs : ∀ x ∈ s, P x) :
    ∃ a d, 0 < d ∧ a + (k-1)*d ≤ n ∧ ∀ j < k, P (a+j*d) := by
  obtain ⟨a, d, hc, he⟩ := h
  have m j (hj : j < k) : ∃ x ∈ s, (x : ℕ) = a + j * d :=
    (Set.ext_iff.1 he _).2 ⟨j, by exact_mod_cast hj, rfl⟩
  obtain ⟨x, -, e⟩ := m (k-1) (by omega)
  refine ⟨a, d, Nat.pos_of_ne_zero ?_, e ▸ x.2.2, fun j hj => ?_⟩
  · rintro rfl
    have := hc.symm.trans_le (Set.encard_le_encard (t := {a}) (by rw [he]; rintro _ ⟨_, _, rfl⟩; simp))
    simp at this
    omega
  · obtain ⟨x, hx, e⟩ := m j hj
    exact e ▸ hs x hx

lemma mk_ap {n k a d : ℕ} (hd : 0 < d) (f : Fin k → Set.Icc 1 n) (hf : ∀ j, (f j : ℕ) = a + j * d) :
    ({(x : ℕ) | x ∈ univ.image f}).IsAPOfLength k := by
  rw [show {(x : ℕ) | x ∈ univ.image f} = (a + · * d) '' {i | i < k} by
    ext; simp [hf, Fin.exists_iff, -Subtype.exists]]
  exact ⟨a, d, (show (a + · * d).Injective from fun _ _ => by simp [hd.ne']).encard_image _ |>.trans (Set.Nat.encard_range k), by ext; simp⟩

lemma nonempty (r : ℕ) (hr : 3 ≤ r) : (Green14.mixedMonoAPGuaranteeSet 3 r).Nonempty := by
  obtain ⟨ι, _, H⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin r) (Fin 2)
  refine ⟨∑ _i : ι, r + 1, fun c => ?_⟩
  have ht (z : ι → Fin r) : ∑ i, (z i : ℕ) + 1 ∈ Set.Icc 1 (∑ _i : ι, r + 1) :=
    ⟨by omega, add_le_add_left (sum_le_sum fun i _ => (z i).2.le) 1⟩
  obtain ⟨l, b, hl⟩ := H fun z => c ⟨_, ht z⟩
  have F k (hk : k ≤ r) := mk_ap (a := ∑ i, ((l.idxFun i).map Fin.val).getD 0 + 1)
    (d := #{i | l.idxFun i = none}) (card_pos.2 ⟨_, mem_filter.2 ⟨mem_univ _, l.proper.choose_spec⟩⟩)
    (fun j : Fin k => ⟨_, ht (l (j.castLE hk))⟩) fun j => by
      rw [add_right_comm, card_eq_sum_ones, mul_sum, sum_filter, ← sum_add_distrib]
      exact congrArg (· + 1) (sum_congr rfl fun i _ => by cases h : l.idxFun i <;> simp [h])
  fin_cases b
  · exact .inl ⟨_, F 3 hr, forall_mem_image.2 fun j _ => hl (j.castLE hr)⟩
  · exact .inr ⟨_, F r le_rfl, forall_mem_image.2 fun j _ => hl (j.castLE le_rfl)⟩

def bad {V} (e : Finset V) (b : Fin 2) : Set (V → Fin 2) := {f | ∀ v ∈ e, f v = b}

def good {V I} (A : Finset I) (E : I → Finset V) (c : I → Fin 2) (S : Finset V) : Set (V → Fin 2) :=
  {f | ∀ i ∈ A, E i ⊆ S → f ∉ bad (E i) (c i)}

lemma anti {V I} {A : Finset I} {E : I → Finset V} {c S T} (h : T ⊆ S) :
    good A E c S ⊆ good A E c T :=
  fun _ hf i hi he => hf i hi (he.trans h)

lemma good_dep {V I} (A : Finset I) (E : I → Finset V) (c) (S : Finset V) :
    DependsOn (good A E c S) S := by
  intro f g h
  exact propext ⟨fun H i hi hs hb => H i hi hs fun v hv => (h v (hs hv)).trans (hb v hv),
    fun H i hi hs hb => H i hi hs fun v hv => (h v (hs hv)).symm.trans (hb v hv)⟩

lemma bad_dep {V} (S : Finset V) (b) : DependsOn (bad S b) S := by
  intro f g h
  exact propext ⟨fun H i hi => (h i hi).symm.trans (H i hi), fun H i hi => (h i hi).trans (H i hi)⟩

lemma inter_prob {V} [Fintype V] (ν : Measure (Fin 2)) [IsProbabilityMeasure ν]
    {s t : Finset V} (hd : Disjoint s t) {E F : Set (V → Fin 2)}
    (hE : DependsOn E s) (hF : DependsOn F t) :
    (Measure.pi fun _ ↦ ν).real (E ∩ F) =
      (Measure.pi fun _ ↦ ν).real E * (Measure.pi fun _ ↦ ν).real F := by
  obtain ⟨e, rfl⟩ := dependsOn_iff_exists_comp.1 hE
  obtain ⟨f, rfl⟩ := dependsOn_iff_exists_comp.1 hF
  exact (congrArg ENNReal.toReal (((iIndepFun_pi (X := fun _ : V ↦ @id (Fin 2))
    fun _ ↦ aemeasurable_id).indepFun_finset s t hd fun i ↦ measurable_pi_apply i
    ).measure_inter_preimage_eq_mul e f (Set.to_countable _).measurableSet
      (Set.to_countable _).measurableSet)).trans ENNReal.toReal_mul

lemma bad_prob {V} [Fintype V] (ν : Measure (Fin 2)) [IsProbabilityMeasure ν] (e : Finset V) (b) :
    (Measure.pi fun _ : V ↦ ν).real (bad e b) = ν.real {b} ^ #e := by
  simp [Measure.real, show bad e b = (e : Set V).pi fun _ ↦ {b} from rfl, Measure.pi_pi_finset,
    ENNReal.toReal_pow]

lemma avoid {V I} [Fintype V] [DecidableEq V] (ν : Measure (Fin 2)) [IsProbabilityMeasure ν]
    (A : Finset I) (E : I → Finset V) (c : I → Fin 2) (ne : ∀ i ∈ A, (E i).Nonempty)
    (q : ℝ) (hq : 0 < q)
    (cost : ∀ v, ∑ i ∈ A with v ∈ E i, ν.real {c i} ^ #(E i) / q ^ (#(E i) - 1) ≤ 1 - q) :
    (good A E c univ).Nonempty := by
  classical
  let Z S := (Measure.pi fun _ : V ↦ ν).real (good A E c S)
  have mono S T (h : T ⊆ S) : Z T / q ^ #T ≤ Z S / q ^ #S := by
    induction S using strongInduction generalizing T with | H S ih => ?_
    obtain rfl | ⟨v, hv, hvT⟩ := (eq_or_ne T S).imp_right fun h' => exists_of_ssubset (h.ssubset_of_ne h')
    · rfl
    have hR := erase_ssubset hv
    refine (ih _ hR T (subset_erase.2 ⟨h, hvT⟩)).trans ?_
    have sd i (h : v ∈ E i) : S \ E i ⊆ S.erase v := subset_erase.2 ⟨sdiff_subset, fun h' => (mem_sdiff.1 h').2 h⟩
    have step : Z (S.erase v) ≤ Z S + ∑ i ∈ A with v ∈ E i ∧ E i ⊆ S,
        (Measure.pi fun _ : V ↦ ν).real (bad (E i) (c i) ∩ good A E c (S \ E i)) := by
      refine (measureReal_mono (h₂ := measure_ne_top _ _) fun w hw => ?_).trans ((measureReal_union_le _ _).trans
        (add_le_add_right (measureReal_biUnion_finset_le _ _) _))
      by_cases h : ∃ i ∈ A, E i ⊆ S ∧ w ∈ bad (E i) (c i)
      · obtain ⟨i, hi, he, hb⟩ := h
        have hv : v ∈ E i := by_contra fun hv => hw i hi (subset_erase.2 ⟨he, hv⟩) hb
        exact .inr (Set.mem_iUnion₂.2 ⟨i, mem_filter.2 ⟨hi, hv, he⟩, hb, anti (sd i hv) hw⟩)
      · exact .inl fun i hi he hb => h ⟨i, hi, he, hb⟩
    have key : ∑ i ∈ A with v ∈ E i ∧ E i ⊆ S,
        (Measure.pi fun _ : V ↦ ν).real (bad (E i) (c i) ∩ good A E c (S \ E i)) ≤ (1 - q) * Z (S.erase v) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (cost v) measureReal_nonneg)
      rw [sum_mul]
      refine (sum_le_sum fun i hi => ?_).trans (sum_le_sum_of_subset_of_nonneg
        (fun i => by simp +contextual) fun _ _ _ => mul_nonneg (by positivity) measureReal_nonneg)
      obtain ⟨-, hv', he⟩ := mem_filter.1 hi
      rw [inter_prob ν disjoint_sdiff_self_right (bad_dep ..) (good_dep ..), bad_prob]
      have H := ih _ hR _ (sd i hv')
      rw [show #(S.erase v) = #(S \ E i) + (#(E i) - 1) by
        have := card_le_card he; have := card_pos.2 ⟨v, hv'⟩
        rw [card_sdiff_of_subset he, card_erase_of_mem hv]; omega, pow_add, ← div_div,
        div_right_comm, div_le_div_iff_of_pos_right (pow_pos hq _)] at H
      calc _ ≤ ν.real {c i} ^ #(E i) * (Z (S.erase v) / q ^ (#(E i) - 1)) := by gcongr
        _ = _ := by ring
    have := step.trans (add_le_add_right key _)
    rw [← card_erase_add_one hv, pow_succ, ← div_div, le_div_iff₀ hq, div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right (pow_pos hq _)]
    linarith
  refine Set.nonempty_iff_ne_empty.2 fun h => ?_
  have := mono univ ∅ (empty_subset _)
  norm_num [Z, h, show good A E c ∅ = Set.univ from Set.eq_univ_of_forall fun w i hi hs =>
    ((ne i hi).ne_empty (subset_empty.1 hs)).elim] at this

def parameters (n k : ℕ) : Finset (ℕ × ℕ) :=
  (range (n+1) ×ˢ range (n+1)).filter fun z ↦ 0 < z.2 ∧ z.1 + (k-1)*z.2 ≤ n

def edge (n k : ℕ) (z : ℕ × ℕ) : Finset (Fin (n+1)) := (range k).image fun j ↦ Fin.ofNat _ (z.1+j*z.2)

lemma par {n k a d : ℕ} (hk : 1 < k) (hd : 0 < d) (h : a + (k-1)*d ≤ n) : (a, d) ∈ parameters n k := by
  have := Nat.le_mul_of_pos_left d (by omega : 0 < k-1)
  simp [parameters]
  omega

lemma edge_index {n k z} (hz : z ∈ parameters n k) {j} (hj : j < k) :
    (Fin.ofNat (n+1) (z.1+j*z.2) : ℕ) = z.1+j*z.2 := by
  have h := (mem_filter.1 hz).2.2
  have := Nat.mul_le_mul_right z.2 (show j ≤ k-1 by omega)
  exact Nat.mod_eq_of_lt (by omega)

lemma edge_card {n k z} (hz : z ∈ parameters n k) : #(edge n k z) = k := by
  rw [edge, card_image_of_injOn, card_range]
  intro i hi j hj h
  have := congrArg Fin.val h
  rw [edge_index hz (mem_range.1 hi), edge_index hz (mem_range.1 hj)] at this
  exact Nat.eq_of_mul_eq_mul_right (mem_filter.1 hz).2.1 (Nat.add_left_cancel this)

lemma incidence {n k} (v : Fin (n+1)) : #{z ∈ parameters n k | v ∈ edge n k z} ≤ k*(n+1) := by
  refine (card_le_card (t := (range k ×ˢ range (n+1)).image fun x => (v.1 - x.1*x.2, x.2))
    fun z hz => ?_).trans (card_image_le.trans (by simp))
  obtain ⟨hz, hv⟩ := mem_filter.1 hz
  obtain ⟨j, hj, e⟩ := mem_image.1 hv
  have := congrArg Fin.val e
  rw [edge_index hz (mem_range.1 hj)] at this
  exact mem_image.2 ⟨(j, z.2), mem_product.2 ⟨hj, (mem_product.1 (mem_filter.1 hz).1).2⟩,
    Prod.ext (by dsimp; omega) rfl⟩

lemma coloring (n r : ℕ) (hr : 3 ≤ r) (p q : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 < q)
    (hb : 3*(n+1)*(p^3/q^2) + r*(n+1)*((1-p)^r/q^(r-1)) ≤ 1-q) :
    ∃ w : ℕ → Fin 2, (∀ a d, 0 < d → a+(3-1)*d ≤ n → ¬∀ j < 3, w (a+j*d) = 0) ∧
      ∀ a d, 0 < d → a+(r-1)*d ≤ n → ¬∀ j < r, w (a+j*d) = 1 := by
  let ν := bernoulliMeasure (0 : Fin 2) 1 ⟨p,hp,hp'⟩
  have bd k b v : ∑ z ∈ parameters n k, (if v ∈ edge n k z then
      ν.real {b} ^ #(edge n k z) / q ^ (#(edge n k z) - 1) else 0) ≤
      k*(n+1)*(ν.real {b} ^ k / q^(k-1)) := by
    rw [← sum_filter]
    refine (sum_le_card_nsmul _ _ _ fun z hz => by rw [edge_card (mem_filter.1 hz).1]).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast incidence v) (by positivity)
  obtain ⟨g, hg⟩ := avoid ν ((parameters n 3).disjSum (parameters n r))
    (Sum.elim (edge n 3) (edge n r)) (Sum.elim 0 1)
    (by rintro (z|z) hz <;> simp at hz <;> exact card_pos.1 (by simp [edge_card hz] <;> omega))
    q hq fun v => by
      simp only [sum_filter, sum_disjSum]
      refine (add_le_add (bd 3 0 v) (bd r 1 v)).trans ?_
      have h₁ : ν.real {0} = p := by simp [ν]
      have h₀ : ν.real {1} = 1-p := by simp [ν]
      norm_num [h₁, h₀]
      linarith
  exact ⟨fun x => g (Fin.ofNat _ x), fun a d hd h H => hg (.inl (a,d)) (inl_mem_disjSum.2
    (par (by omega) hd h)) (subset_univ _) (by simpa [bad, edge] using H), fun a d hd h H =>
    hg (.inr (a,d)) (inr_mem_disjSum.2 (par (by omega) hd h)) (subset_univ _)
    (by simpa [bad, edge] using H)⟩

lemma budget {n r : ℕ} (hr : 3 ≤ r) (hl : 1 ≤ Real.log (r:ℝ))
    (p : ℝ) (hp : p*(r:ℝ) = 16 * Real.log r) (hsm : p ≤ 1/10)
    (hn : (n:ℝ)+1 ≤ 1/(50*p^2)) :
    3*((n:ℝ)+1)*(p^3/(1-p/2)^2) +
      (r:ℝ)*(n+1)*((1-p)^r/(1-p/2)^(r-1)) ≤ 1-(1-p/2) := by
  have hrp : 0 < (r:ℝ) := by positivity
  have hp0 : 0 < p := by nlinarith [mul_nonpos_of_nonpos_of_nonneg (a:=p) (b:=(r:ℝ))]
  have hq : 0 < 1-p/2 := by linarith
  have hq' : 1-p/2 ≤ 1 := by linarith
  have hred : 3*((n:ℝ)+1)*(p^3/(1-p/2)^2) ≤ p/4 := by
    calc
      _ ≤ 3*(1/(50*p^2))*(p^3/(1-p/2)^2) := by gcongr
      _ ≤ p/4 := by
        have hq2 : 1/2 ≤ (1-p/2)^2 := by nlinarith [sq_nonneg p]
        calc
          _ = (3*p/50)/(1-p/2)^2 := by field_simp
          _ ≤ p/4 := (div_le_iff₀ (sq_pos_of_pos hq)).mpr (by nlinarith [mul_le_mul_of_nonneg_left hq2 hp0.le])
  have hratio : (1-p)^r/(1-p/2)^(r-1) ≤ (Real.exp (-(p/2)))^r := by
    have h1 : 1-p ≤ (1-p/2)^2 := by nlinarith [sq_nonneg p]
    have he : 1-p/2 ≤ Real.exp (-(p/2)) := by linarith [Real.add_one_le_exp (-(p/2))]
    calc
      _ ≤ ((1-p/2)^2)^r/(1-p/2)^(r-1) := by gcongr; linarith
      _ = (1-p/2)^r*(1-p/2) := by
        apply (div_eq_iff (pow_ne_zero _ hq.ne')).2
        rw [← pow_mul, mul_assoc, ← pow_succ', ← pow_add]
        congr 1
        omega
      _ ≤ (1-p/2)^r*1 := by gcongr
      _ ≤ _ := by rw [mul_one]; gcongr
  have hpow : (Real.exp (-(p/2)))^r = 1/(r:ℝ)^8 := by
    rw [← Real.exp_nat_mul, show (r:ℝ) * -(p/2) = -(8*Real.log r) by linarith only [hp],
      Real.exp_neg, show (8:ℝ)*Real.log r = (8:ℕ)*Real.log r by norm_num,
      Real.exp_nat_mul, Real.exp_log hrp, one_div]
  have hn' : (n:ℝ)+1 ≤ (r:ℝ)^2 := by
    apply hn.trans
    apply (div_le_iff₀ (by positivity)).2
    have hpr : 1 ≤ p*(r:ℝ) := by linarith
    nlinarith [sq_nonneg (p*r-1), mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hpr]
  have hblue : (r:ℝ)*(n+1)*((1-p)^r/(1-p/2)^(r-1)) ≤ p/4 := by
    rw [hpow] at hratio
    calc
      _ ≤ (r:ℝ)*(r:ℝ)^2*(1/(r:ℝ)^8) := by gcongr; exact div_nonneg (pow_nonneg (by linarith) _) (pow_pos hq _).le
      _ ≤ 1/(r:ℝ) := by
        field_simp
        exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ r by omega))
      _ ≤ p/4 := by apply (div_le_iff₀ hrp).2; linarith
  linarith

lemma scale : ∀ᶠ r : ℕ in atTop,
    ∃ (p : ℝ) (n : ℕ), 3 ≤ r ∧ 1 ≤ Real.log (r:ℝ) ∧ 0 < p ∧
      p * r = 16*Real.log r ∧ p ≤ 1/10 ∧ (n:ℝ)+1 ≤ 1/(50*p^2) ∧
      ((r:ℝ)/Real.log r)^2 < 25600*((n:ℝ)+1) := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := (Real.isLittleO_log_id_atTop.def (show (0:ℝ) < 1/160 by norm_num)).filter_mono
    (show Filter.map (fun n:ℕ ↦ (n:ℝ)) atTop ≤ atTop from tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 3, hlog.eventually_ge_atTop 1, hsmall] with r hr hl hs
  change 1 ≤ Real.log (r:ℝ) at hl
  have hrp : 0 < (r:ℝ) := by positivity
  change ‖Real.log (r:ℝ)‖ ≤ 1/160*‖id (r:ℝ)‖ at hs
  rw [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < Real.log (r:ℝ)),
    Real.norm_eq_abs, id_eq, abs_of_pos hrp] at hs
  let p := 16*Real.log (r:ℝ)/(r:ℝ)
  have hp : p*(r:ℝ) = 16*Real.log r := div_mul_cancel₀ _ hrp.ne'
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hsm : p ≤ 1/10 := (div_le_iff₀ hrp).mpr (by linarith)
  let n := ⌊1/(100*p^2)⌋₊
  have hlower : (n:ℝ) ≤ 1/(100*p^2) := Nat.floor_le (by positivity)
  have hupper : 1/(100*p^2) < (n:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨p,n,hr,hl,hp0,hp,hsm,?_,?_⟩
  · have hs1 : 1 ≤ 1/(100*p^2) := (le_div_iff₀ (by positivity)).mpr (by
      nlinarith [mul_self_le_mul_self hp0.le hsm])
    have : 1/(50*p^2) = 2*(1/(100*p^2)) := by ring
    linarith
  · have hlog0 : Real.log (r:ℝ) ≠ 0 := by linarith
    have he : ((r:ℝ)/Real.log r)^2 = 25600*(1/(100*p^2)) := by
      dsimp only [p]
      field_simp
      ring
    rw [he]
    linarith

lemma lower_bound : (fun r : ℕ ↦ ((r:ℝ)/Real.log r)^2) =O[atTop]
    fun r : ℕ ↦ (Green14.W 3 r : ℝ) := by
  refine isBigO_iff.mpr ⟨25600,?_⟩
  filter_upwards [scale] with r h
  obtain ⟨p,n,hr,hl,hp,heq,hs,hn,hsize⟩ := h
  obtain ⟨w, red, blue⟩ := coloring n r hr p (1-p/2) hp.le (by linarith) (by linarith)
    (budget hr hl p heq hs hn)
  have hW : n < Green14.W 3 r := lt_of_not_ge fun h : sInf _ ≤ n => by
    obtain ⟨s, hs, hc⟩ | ⟨s, hs, hc⟩ := csInf_mem (nonempty r hr) fun x => w x
    · obtain ⟨a, d, hd, h', hj⟩ := ap_mem (w · = 0) (by omega) hs hc
      exact red a d hd (h'.trans h) hj
    · obtain ⟨a, d, hd, h', hj⟩ := ap_mem (w · = 1) (by omega) hs hc
      exact blue a d hd (h'.trans h) hj
  have hW' : (n:ℝ)+1 ≤ (Green14.W 3 r : ℝ) := by exact_mod_cast hW
  simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Real.log (r:ℝ) by linarith)] using
    hsize.le.trans (mul_le_mul_of_nonneg_left hW' (by norm_num : (0:ℝ) ≤ 25600))

lemma log_comparison :
    (fun r : ℕ ↦ (r:ℝ)^(2-1/Real.log (Real.log (r:ℝ)))) =O[atTop]
    fun r : ℕ ↦ ((r:ℝ)/Real.log r)^2 := by
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll := Real.tendsto_log_atTop.comp hl
  apply isBigO_iff.mpr
  refine ⟨1,?_⟩
  filter_upwards [eventually_ge_atTop 2, hl.eventually_ge_atTop 1, hll.eventually_ge_atTop 12]
    with r hr hlog hu
  change 1 ≤ Real.log (r:ℝ) at hlog
  change 12 ≤ Real.log (Real.log (r:ℝ)) at hu
  let u := Real.log (Real.log (r:ℝ))
  have hu' : 12 ≤ u := hu
  have hr' : 0 < (r:ℝ) := by positivity
  have hlog' : 0 < Real.log (r:ℝ) := by linarith
  have hbound := Real.pow_div_factorial_le_exp u (show 0 ≤ u by linarith) 3
  have heu : Real.exp u = Real.log (r:ℝ) := Real.exp_log hlog'
  rw [heu] at hbound
  norm_num at hbound
  have hsq : 2*u^2 ≤ Real.log (r:ℝ) := by nlinarith [mul_le_mul_of_nonneg_right hu' (sq_nonneg u)]
  have hu0 : 0 < u := by linarith
  have hexp : Real.log (r:ℝ) * (2-1/u) ≤ 2*(Real.log (r:ℝ)-u) := by
    have := (le_div_iff₀ hu0).2 (show 2*u*u ≤ Real.log (r:ℝ) by linarith only [hsq])
    calc
      _ = 2*Real.log (r:ℝ) - Real.log (r:ℝ)/u := by ring
      _ ≤ _ := by linarith
  have hratio : Real.exp (2*(Real.log (r:ℝ)-u)) = ((r:ℝ)/Real.log r)^2 := by
    rw [two_mul, Real.exp_add, Real.exp_sub, Real.exp_log hr', heu]
    ring
  have h := (Real.exp_le_exp.mpr hexp).trans_eq hratio
  rw [← Real.rpow_def_of_pos hr'] at h
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr'.le _),
    abs_of_nonneg (sq_nonneg ((r:ℝ)/Real.log r)), one_mul] using h

end G14

theorem OMA.solution : type_of% @Green14.green_14_lower_bound_brown_landman_robertson :=
  G14.log_comparison.trans G14.lower_bound
