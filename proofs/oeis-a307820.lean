import OMAStatements.S_oeis_a307820

-- This proof was authored by AI (gpt-6.2-astra in Codex CLI).

namespace InfinitaryDensity

def ratio (s : Finset ℕ) : ℚ := ∏ p ∈ s, ((p + 1 : ℕ) : ℚ) / p

private lemma cross {s t : Finset ℕ} (hs : ∀ q ∈ s, 0 < q) (ht : ∀ q ∈ t, 0 < q)
    (h : ratio s = ratio t) :
    (∏ q ∈ s, (q+1)) * (∏ q ∈ t, q) = (∏ q ∈ t, (q+1)) * (∏ q ∈ s, q) := by
  unfold ratio at h
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib] at h
  have pos (u : Finset ℕ) (hu : ∀ q ∈ u, 0 < q) : (∏ q ∈ u, (q : ℚ)) ≠ 0 :=
    (Finset.prod_pos (fun q hq => by exact_mod_cast hu q hq)).ne'
  have he := (div_eq_div_iff (pos s hs) (pos t ht)).mp h
  apply Nat.cast_injective (R := ℚ)
  push_cast
  simpa only [Nat.cast_add, Nat.cast_one] using he

private lemma exclusive {p : ℕ} {s t : Finset ℕ} (hps : p ∈ s) (hpt : p ∉ t)
    (hs : ∀ q ∈ s, q.Prime ∧ Odd q ∧ q ≤ p) (ht : ∀ q ∈ t, q.Prime ∧ Odd q ∧ q ≤ p) :
    ratio s ≠ ratio t := by
  intro h
  obtain ⟨hp, ho, _⟩ := hs p hps
  have he := cross (fun q hq => (hs q hq).1.pos) (fun q hq => (ht q hq).1.pos) h
  have hd : p ∣ (∏ q ∈ s, (q+1)) * (∏ q ∈ t, q) := by
    rw [he]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hps) _
  rcases hp.dvd_mul.mp hd with ha | hb
  · obtain ⟨q,hq,hdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp ha
    obtain ⟨_, hqo, hle⟩ := hs q hq
    by_cases hh : q = p
    · subst q
      exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp hdq)
    · have hlt : q+1 < p := by obtain ⟨_, ha⟩ := hqo; obtain ⟨_, hb⟩ := ho; omega
      exact (Nat.not_dvd_of_pos_of_lt (by omega) hlt) hdq
  · obtain ⟨q,hq,hdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hb
    have heq := ((Nat.prime_dvd_prime_iff_eq hp (ht q hq).1).mp hdq)
    exact hpt (heq ▸ hq)

private lemma split_ratio (s t : Finset ℕ) :
    ratio (s \ t) * ratio (s ∩ t) = ratio s := by
  unfold ratio
  rw [← Finset.prod_union (Finset.disjoint_sdiff_inter s t), Finset.sdiff_union_inter]

theorem distinctProducts {s t : Finset ℕ}
    (hs : ∀ q ∈ s, q.Prime ∧ Odd q) (ht : ∀ q ∈ t, q.Prime ∧ Odd q)
    (he : ratio s = ratio t) : s = t := by
  classical
  by_contra hne
  let u := (s \ t) ∪ (t \ s)
  have hu : u.Nonempty := by
    by_contra h
    apply hne
    ext q
    constructor
    · intro hqs
      by_contra hqt
      exact h ⟨q, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hqs,hqt⟩)⟩
    · intro hqt
      by_contra hqs
      exact h ⟨q, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hqt,hqs⟩)⟩
  let p := u.max' hu
  have hpu : p ∈ u := Finset.max'_mem _ _
  have bound {q : ℕ} (hq : q ∈ u) : q ≤ p := Finset.le_max' _ _ hq
  have left' (q) (hq : q ∈ s \ t) := And.intro (hs q (Finset.mem_sdiff.mp hq).1).1
    (And.intro (hs q (Finset.mem_sdiff.mp hq).1).2 (bound (Finset.mem_union_left _ hq)))
  have right' (q) (hq : q ∈ t \ s) := And.intro (ht q (Finset.mem_sdiff.mp hq).1).1
    (And.intro (ht q (Finset.mem_sdiff.mp hq).1).2 (bound (Finset.mem_union_right _ hq)))
  have hpos : 0 < ratio (s ∩ t) := by
    apply Finset.prod_pos
    intro q hq
    have h0 := (hs q (Finset.mem_inter.mp hq).1).1.pos
    positivity
  have he' := (split_ratio s t).trans (he.trans (split_ratio t s).symm)
  rw [Finset.inter_comm t s] at he'
  have heq := mul_right_cancel₀ hpos.ne' he'
  rcases Finset.mem_union.mp hpu with ha | hb
  · exact exclusive ha (fun h => (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp h).1) left' right' heq
  · exact exclusive hb (fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_sdiff.mp h).1) right' left' heq.symm

/-- Probability of one configuration of the independent first exponent bits. -/
noncomputable def configMass (s chosen : Finset ℕ) : ℝ :=
  ∏ p ∈ s, if p ∈ chosen then 1 / ((p : ℝ)+1) else p / ((p : ℝ)+1)

/-- At every rational ratio, the entire finite-block probability is bounded by
the probability that all first bits are absent. -/
theorem atomMass (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime ∧ Odd p) (v : ℚ) :
    (∑ t ∈ s.powerset.filter (fun t => ratio t = v), configMass s t) ≤
    ∏ p ∈ s, ((p : ℝ) / (p+1)) := by
  classical
  let f := s.powerset.filter (fun t => ratio t = v)
  change (∑ t ∈ f, configMass s t) ≤ _
  by_cases h : f.Nonempty
  · obtain ⟨a, ha⟩ := h
    have mem {b : Finset ℕ} (hb : b ∈ f) : b ⊆ s ∧ ratio b = v := by
      simpa [f] using hb
    have eq : f = {a} := by
      ext b
      constructor
      · intro hb
        have hab := distinctProducts (s := b) (t := a)
          (fun p hq => hp p ((mem hb).1 hq)) (fun p hq => hp p ((mem ha).1 hq))
          ((mem hb).2.trans (mem ha).2.symm)
        simpa using hab
      · intro hb
        exact (Finset.mem_singleton.mp hb) ▸ ha
    rw [eq, Finset.sum_singleton]
    apply Finset.prod_le_prod
    · intro p hps
      split <;> positivity
    · intro p hps
      split
      · exact div_le_div_of_nonneg_right (by exact_mod_cast (hp p hps).1.one_le) (by positivity)
      · rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty]
    positivity

private lemma finite_gap (f : Finset ℝ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ a ∈ f, ∀ b ∈ f, a ≠ b → δ ≤ |a-b| := by
  classical
  let g := ((f ×ˢ f).image (fun z => |z.1-z.2|)).filter (0 < ·)
  let h := insert 1 g
  have hn : h.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨h.min' hn, ?_, ?_⟩
  · have hm := h.min'_mem hn
    rcases Finset.mem_insert.mp hm with he | hg
    · rw [he]; norm_num
    · exact (Finset.mem_filter.mp hg).2
  · intro a ha b hb hab
    apply Finset.min'_le
    apply Finset.mem_insert_of_mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩,
      abs_pos.mpr (sub_ne_zero.mpr hab)⟩

/-- A single window size controls all translated thresholds for a finite odd-prime block. -/
theorem smallWindows (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime ∧ Odd p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ,
      (∑ t ∈ s.powerset.filter (fun t => Real.log (ratio t : ℝ) ∈ Set.Ico x (x+δ)),
        configMass s t) ≤ ∏ p ∈ s, ((p : ℝ)/(p+1)) := by
  classical
  let val := fun t : Finset ℕ => Real.log (ratio t : ℝ)
  let f := s.powerset.image val
  obtain ⟨δ, hδ, gap⟩ := finite_gap f
  refine ⟨δ, hδ, ?_⟩
  intro x
  let w := s.powerset.filter (fun t => val t ∈ Set.Ico x (x+δ))
  change (∑ t ∈ w, configMass s t) ≤ _
  by_cases hw : w.Nonempty
  · obtain ⟨a,ha⟩ := hw
    have sub (t) (ht : t ∈ w) : t ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
    have pos (t) (ht : t ∈ w) : 0 < (ratio t : ℝ) := by
      have h : 0 < ratio t := Finset.prod_pos (fun p hpt => by
        have := (hp p (sub t ht hpt)).1.pos
        positivity)
      exact_mod_cast h
    have inside (b) (hb : b ∈ w) : val b ∈ f :=
      Finset.mem_image.mpr ⟨b, (Finset.mem_filter.mp hb).1, rfl⟩
    apply le_trans _ (atomMass s hp (ratio a))
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro b hb
      have he : val a = val b := by
        by_contra h
        have bound := gap _ (inside a ha) _ (inside b hb) h
        obtain ⟨ha₁,ha₂⟩ := (Finset.mem_filter.mp ha).2
        obtain ⟨hb₁,hb₂⟩ := (Finset.mem_filter.mp hb).2
        rcases le_total (val a) (val b) with hz | hz
        · rw [abs_of_nonpos (sub_nonpos.mpr hz)] at bound; linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr hz)] at bound; linarith
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, ?_⟩
      have hrat := (Real.log_injOn_pos (pos a ha) (pos b hb) he).symm
      exact_mod_cast hrat
    · intro b _ _
      apply Finset.prod_nonneg
      intro p _
      split <;> positivity
  · rw [Finset.not_nonempty_iff_eq_empty.mp hw, Finset.sum_empty]
    positivity

end InfinitaryDensity

namespace InfinitaryDensity

/-- Removing 2 still leaves finite sets of odd primes with arbitrarily large reciprocal sum. -/
theorem oddPrimeBlocks (M : ℝ) : ∃ s : Finset ℕ,
    (∀ p ∈ s, p.Prime ∧ Odd p) ∧ M < ∑ p ∈ s, (1 : ℝ) / p := by
  classical
  have hlarge : ∃ t : Finset Nat.Primes, M + 1 < ∑ p ∈ t, (1 : ℝ) / p := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun _ => by positivity) h)
  obtain ⟨t, ht⟩ := hlarge
  let e : Nat.Primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let u := t.map e
  have hu (p : ℕ) (hp : p ∈ u) : p.Prime := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hp
    exact a.property
  have hsum : M + 1 < ∑ p ∈ u, (1 : ℝ)/p := by
    dsimp only [u]
    rw [Finset.sum_map]
    exact ht
  refine ⟨u.erase 2, ?_, ?_⟩
  · intro p hp
    obtain ⟨h2, h⟩ := Finset.mem_erase.mp hp
    exact ⟨hu p h, (hu p h).odd_of_ne_two h2⟩
  · by_cases h2 : 2 ∈ u
    · have h := Finset.sum_erase_add u (fun p : ℕ => (1 : ℝ)/p) h2
      simp only [Nat.cast_ofNat] at h
      linarith
    · rw [Finset.erase_eq_of_notMem h2]
      linarith

private lemma linear_bound (s : Finset ℕ) :
    (1 : ℝ) + (∑ p ∈ s, 1 / (p : ℝ)) ≤ ∏ p ∈ s, (1 + 1 / (p : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    have h := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 + 1 / (p : ℝ) by positivity)
    have hg : 0 ≤ (1 / (p : ℝ)) * ∑ q ∈ s, (1 : ℝ) / q := by positivity
    linarith

/-- The largest atom of a finite independent odd-prime block can be made arbitrarily small. -/
theorem smallPrimeBlock {ε : ℝ} (hε : 0 < ε) : ∃ s : Finset ℕ,
    (∀ p ∈ s, p.Prime ∧ Odd p) ∧ (∏ p ∈ s, ((p : ℝ) / (p+1))) < ε := by
  obtain ⟨s, hs, hbig⟩ := oddPrimeBlocks (1/ε)
  refine ⟨s, hs, ?_⟩
  have heq : (∏ p ∈ s, ((p : ℝ) / (p+1))) =
      1 / (∏ p ∈ s, (1 + 1 / (p : ℝ))) := by
    rw [one_div, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hpos : (0 : ℝ) < p := by exact_mod_cast (hs p hp).1.pos
    field_simp
  rw [heq]
  have hlow := linear_bound s
  exact (one_div_lt (by positivity) hε).mpr (by linarith)

end InfinitaryDensity

namespace InfinitaryDensity

open Filter Topology

/-- Positive integers through N with the specified valuations and a further multiple condition. -/
def valuationSet (N m : ℕ) (s : Finset ℕ) (e : ℕ → ℕ) : Finset ℕ := by
  classical exact (Finset.Ioc 0 N).filter (fun n => m ∣ n ∧ ∀ p ∈ s, n.factorization p = e p)

private theorem density_multiples {m : ℕ} (hm : m ≠ 0) :
    Tendsto (fun N : ℕ => ((N / m : ℕ) : ℝ) / N) atTop (𝓝 (1 / (m : ℝ))) := by
  have hpos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have htop : Tendsto (fun N : ℕ => (N : ℝ) / m) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hpos
  have hfloor := (tendsto_nat_floor_div_atTop (R := ℝ)).comp htop
  convert (hfloor.div_const (m : ℝ)) using 1
  ext N
  simp only [Function.comp_apply, Nat.floor_div_natCast, Nat.floor_natCast]
  by_cases hN : (N : ℝ) = 0 <;> field_simp

private theorem valuationSet_insert {N m p : ℕ} {s : Finset ℕ} (e : ℕ → ℕ)
    (hp : p.Prime) (hc : m.Coprime p) :
    valuationSet N m (insert p s) e =
    valuationSet N (m * p ^ e p) s e \ valuationSet N (m * p ^ (e p + 1)) s e := by
  classical
  ext k
  simp only [valuationSet, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc,
    Finset.forall_mem_insert]
  by_cases hk : 0 < k
  · have aux (a : ℕ) : m * p ^ a ∣ k ↔ m ∣ k ∧ a ≤ k.factorization p := by
      rw [← hp.pow_dvd_iff_le_factorization hk.ne']
      exact ⟨fun h => ⟨(dvd_mul_right m _).trans h, (dvd_mul_left _ m).trans h⟩,
        fun h => (hc.pow_right a).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    rw [aux, aux]
    by_cases ht : k ≤ N <;> by_cases hM : m ∣ k <;>
      by_cases hS : ∀ q ∈ s, k.factorization q = e q <;> simp [hk, ht, hM, hS]
    grind
  · simp [hk]

private theorem valuationSet_monotone_power {N m p : ℕ} {s : Finset ℕ} (e : ℕ → ℕ) :
    valuationSet N (m * p ^ (e p + 1)) s e ⊆ valuationSet N (m * p ^ e p) s e := by
  classical
  intro k h
  simp only [valuationSet,Finset.mem_filter] at h ⊢
  exact ⟨h.1, ((by simp [pow_succ, ← mul_assoc] : m * p ^ e p ∣ m * p ^ (e p + 1))).trans h.2.1,
    h.2.2⟩

/-- Joint limiting frequencies for exact prime exponents, with an independent multiple condition. -/
theorem valuationSet_density {s : Finset ℕ} (e : ℕ → ℕ) (hs : ∀ p ∈ s, p.Prime)
    {m : ℕ} (hm : m ≠ 0) (hc : ∀ p ∈ s, m.Coprime p) :
    Tendsto (fun N : ℕ => ((valuationSet N m s e).card : ℝ) / N) atTop
      (𝓝 ((1 / (m : ℝ)) * ∏ p ∈ s, (1 - 1/(p : ℝ)) / (p : ℝ) ^ e p)) := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty => simpa [valuationSet, Nat.Ioc_filter_dvd_card_eq_div] using density_multiples hm
  | @insert p s hps ih =>
    have hp := hs p (Finset.mem_insert_self ..)
    have hc₀ := hc p (Finset.mem_insert_self ..)
    have hD (a : ℕ) := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
      (m := m*p^a) (mul_ne_zero hm (pow_ne_zero _ hp.ne_zero))
      (fun q hq => (hc q (Finset.mem_insert_of_mem hq)).mul_left
        (((Nat.coprime_primes hp (hs q (Finset.mem_insert_of_mem hq))).mpr
          (by intro h; subst q; exact hps hq)).pow_left a))
    convert (hD (e p)).sub (hD (e p + 1)) using 1
    · ext N
      rw [valuationSet_insert e hp hc₀, Finset.card_sdiff_of_subset (valuationSet_monotone_power e),
        Nat.cast_sub (Finset.card_le_card (valuationSet_monotone_power e)), sub_div]
    · congr 1
      rw [Finset.prod_insert hps]
      push_cast
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      rw [pow_succ]
      field_simp

theorem joint_valuation_density (s : Finset ℕ) (e : ℕ → ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Tendsto (fun N : ℕ => (((Finset.Ioc 0 N).filter (fun n =>
      ∀ p ∈ s, n.factorization p = e p)).card : ℝ) / N) atTop
      (𝓝 (∏ p ∈ s, (1 - 1/(p : ℝ)) / (p : ℝ)^e p)) := by
  classical
  simpa [valuationSet] using valuationSet_density e hs (m := 1) (by decide) (by simp)


/-- A predicate on finitely many exponents bounded at each coordinate is a finite union
of atoms of the joint geometric law. Its density is the sum of their masses. -/
theorem finite_valuation_patterns_density (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (T : Finset (s → ℕ)) :
    Tendsto (fun N : ℕ => (((Finset.Ioc 0 N).filter (fun n =>
      (fun p : s => n.factorization p.val) ∈ T)).card : ℝ) / N) atTop
      (𝓝 (∑ a ∈ T, ∏ p : s, (1 - 1/(p.val : ℝ)) / (p.val : ℝ) ^ a p)) := by
  classical
  let val (n : ℕ) := fun p : s => n.factorization p.val
  let freq (N : ℕ) (a : s → ℕ) := (((Finset.Ioc 0 N).filter (fun n => val n = a)).card : ℝ) / N
  have atom (a : s → ℕ) : Tendsto (fun N => freq N a) atTop
      (𝓝 (∏ p : s, (1 - 1/(p.val : ℝ)) / (p.val : ℝ)^a p)) := by
    let ae (p : ℕ) := if h : p ∈ s then a ⟨p,h⟩ else 0
    have hv (n : ℕ) : (∀ p ∈ s, n.factorization p = ae p) ↔ val n = a := by
      constructor
      · intro h; funext p; simpa [val,ae,p.prop] using h p p.prop
      · intro h p hp
        simpa [val,ae,hp] using congrFun h ⟨p,hp⟩
    have h := joint_valuation_density s ae hs
    simp_rw [hv] at h
    convert h using 2
    conv_rhs => rw [← Finset.prod_coe_sort]
    apply Finset.prod_congr rfl
    intro p hp
    simp [ae,p.prop]
  have h := tendsto_finsetSum T (fun a _ => atom a)
  refine h.congr' (Filter.Eventually.of_forall (fun N => ?_))
  let E := (Finset.Ioc 0 N).filter (fun n => val n ∈ T)
  have hmaps : (E : Set ℕ).MapsTo val T := fun n hn => (Finset.mem_filter.mp hn).2
  have hfib (a) (ha : a ∈ T) : E.filter (fun n => val n = a) =
      (Finset.Ioc 0 N).filter (fun n => val n = a) := by
    ext n
    simp only [E,Finset.mem_filter]
    constructor
    · tauto
    · rintro ⟨hn, hv⟩; exact ⟨⟨hn, hv ▸ ha⟩,hv⟩
  change (∑ a ∈ T, freq N a) = (E.card : ℝ) / N
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_congr rfl (fun a ha => by simp [freq,hfib a ha])


/-- A uniform truncation bound for unrestricted prime exponents. -/
theorem valuation_tail_bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (K N : ℕ) :
    ((((Finset.Ioc 0 N).filter (fun n => ∃ p ∈ s, K ≤ n.factorization p)).card : ℝ) / N) ≤
      ∑ p ∈ s, 1 / (p : ℝ)^K := by
  classical
  let P (p : ℕ) := (Finset.Ioc 0 N).filter (fun n => p^K ∣ n)
  have he : (Finset.Ioc 0 N).filter (fun n => ∃ p ∈ s, K ≤ n.factorization p) = s.biUnion P := by
    ext n
    simp only [P, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ioc]
    constructor
    · rintro ⟨hn,p,hp,hv⟩
      exact ⟨p,hp,hn,((hs p hp).pow_dvd_iff_le_factorization hn.1.ne').mpr hv⟩
    · rintro ⟨p,hp,hn,hv⟩
      exact ⟨hn,p,hp,((hs p hp).pow_dvd_iff_le_factorization hn.1.ne').mp hv⟩
  rw [he]
  calc
    _ ≤ ((∑ p ∈ s, (P p).card : ℕ) : ℝ) / N := by gcongr; exact Finset.card_biUnion_le
    _ = ∑ p ∈ s, ((N / p^K : ℕ) : ℝ) / N := by
      simp [P, Nat.Ioc_filter_dvd_card_eq_div, Finset.sum_div]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      by_cases hN : N = 0
      · simp [hN]
      · have ha : ((N / p^K : ℕ) : ℝ) ≤ (N : ℝ) / (p^K : ℕ) := Nat.cast_div_le
        push_cast at ha
        have hN' : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
        calc
          _ ≤ ((N : ℝ)/p^K)/N := div_le_div_of_nonneg_right ha hN'.le
          _ = 1/(p : ℝ)^K := by field_simp

end InfinitaryDensity

namespace InfinitaryDensity

open Filter Topology

/-- A rectangle of exponent restrictions, with an auxiliary divisibility constraint. -/
noncomputable def exponentEvent (N m : ℕ) (s : Finset ℕ) (A : ℕ → Set ℕ) : Finset ℕ := by
  classical exact (Finset.Ioc 0 N).filter (fun n => m ∣ n ∧ ∀ p ∈ s, n.factorization p ∈ A p)

noncomputable def localMass (p : ℕ) (A : Set ℕ) : ℝ := by
  classical exact ∑' a : ℕ, if a ∈ A then (1-(p:ℝ)⁻¹) * ((p:ℝ)⁻¹)^a else 0

open Classical in
private theorem eventFiber {N m p a : ℕ} {s : Finset ℕ} (A : ℕ → Set ℕ)
    (hp : p.Prime) (hc : m.Coprime p) :
    (exponentEvent N m (insert p s) A).filter (fun n => n.factorization p = a) =
      if a ∈ A p then exponentEvent N (m*p^a) s A \ exponentEvent N (m*p^(a+1)) s A
      else ∅ := by
  classical
  ext k
  by_cases ha : a ∈ A p
  · simp only [if_pos ha, exponentEvent, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Ioc,
      Finset.forall_mem_insert]
    by_cases hk : 0 < k
    · have aux (b : ℕ) : m * p ^ b ∣ k ↔ m ∣ k ∧ b ≤ k.factorization p := by
        rw [← hp.pow_dvd_iff_le_factorization hk.ne']
        exact ⟨fun h => ⟨(dvd_mul_right m _).trans h, (dvd_mul_left _ m).trans h⟩,
          fun h => (hc.pow_right b).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      rw [aux, aux]
      grind
    · simp [hk]
  · simp only [if_neg ha, Finset.notMem_empty, iff_false, exponentEvent, Finset.mem_filter,
      Finset.forall_mem_insert]
    grind

private theorem eventFiberSubset (N m p a : ℕ) (s : Finset ℕ) (A : ℕ → Set ℕ) :
    exponentEvent N (m*p^(a+1)) s A ⊆ exponentEvent N (m*p^a) s A := by
  classical
  intro k h
  simp only [exponentEvent, Finset.mem_filter] at h ⊢
  exact ⟨h.1, ((by simp [pow_succ, ← mul_assoc] : m*p^a ∣ m*p^(a+1))).trans h.2.1, h.2.2⟩

private theorem fiber_total (s : Finset ℕ) (p N : ℕ) :
    (∑' a : ℕ, (((s.filter (fun n => n.factorization p = a)).card : ℝ) / N)) = (s.card : ℝ) / N := by
  classical
  let T := s.image (fun n => n.factorization p)
  rw [tsum_eq_sum (s := T) (fun a ha => ?_)]
  · rw [← Finset.sum_div]
    congr 1
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (s := s) (t := T)
      (f := fun n => n.factorization p) (fun n hn => Finset.mem_image_of_mem _ hn)).symm
  · have h0 : s.filter (fun n => n.factorization p = a) = ∅ := by
      apply Finset.filter_false_of_mem
      intro n hn he
      exact ha (he ▸ Finset.mem_image_of_mem _ hn)
    simp [h0]

/-- Arbitrary, possibly infinite, restrictions on finitely many prime exponents are independent. -/
theorem exponentEvent_density (s : Finset ℕ) (A : ℕ → Set ℕ) (hs : ∀ p ∈ s, p.Prime)
    {m : ℕ} (hm : m ≠ 0) (hc : ∀ p ∈ s, m.Coprime p) :
    Tendsto (fun N : ℕ => ((exponentEvent N m s A).card : ℝ) / N) atTop
      (𝓝 ((m:ℝ)⁻¹ * ∏ p ∈ s, localMass p (A p))) := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    simpa [exponentEvent, valuationSet, one_div] using
      (valuationSet_density (s := ∅) (fun _ => 0) (by simp) hm (by simp))
  | @insert p s hps ih =>
    have hp := hs p (Finset.mem_insert_self ..)
    have hc₀ := hc p (Finset.mem_insert_self ..)
    have hD (a : ℕ) := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
      (m := m*p^a) (mul_ne_zero hm (pow_ne_zero _ hp.ne_zero))
      (fun q hq => (hc q (Finset.mem_insert_of_mem hq)).mul_left
        (((Nat.coprime_primes hp (hs q (Finset.mem_insert_of_mem hq))).mpr
          (by intro h; subst q; exact hps hq)).pow_left a))
    let U := (m:ℝ)⁻¹ * ∏ q ∈ s, localMass q (A q)
    let F (N a : ℕ) := (((exponentEvent N m (insert p s) A).filter
      (fun n => n.factorization p = a)).card : ℝ) / N
    let G (a : ℕ) := if a ∈ A p then (1-(p:ℝ)⁻¹) * ((p:ℝ)⁻¹)^a else 0
    have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have hsumm : Summable (fun a : ℕ => ((p:ℝ)⁻¹)^a) :=
      summable_geometric_of_lt_one (by positivity) (by simpa using inv_lt_one_of_one_lt₀ hp')
    have hlim (a : ℕ) : Tendsto (fun N => F N a) atTop (𝓝 (U*G a)) := by
      by_cases ha : a ∈ A p
      · convert (hD a).sub (hD (a+1)) using 1
        · ext N
          dsimp only [F]
          rw [eventFiber A hp hc₀, if_pos ha, Finset.card_sdiff_of_subset (eventFiberSubset ..),
            Nat.cast_sub (Finset.card_le_card (eventFiberSubset ..)), sub_div]
        · congr 1
          simp [U,G,ha,pow_succ]
          ring
      · simp [F,G,ha,eventFiber A hp hc₀]
    have hbound (N a : ℕ) : ‖F N a‖ ≤ ((p:ℝ)⁻¹)^a := by
      have hsub : (exponentEvent N m (insert p s) A).filter (fun n => n.factorization p = a) ⊆
          (Finset.Ioc 0 N).filter (fun n => p^a ∣ n) := by
        intro n hn
        simp only [exponentEvent,Finset.mem_filter] at hn ⊢
        exact ⟨hn.1.1,(hp.pow_dvd_iff_le_factorization (Finset.mem_Ioc.mp hn.1.1).1.ne').mpr hn.2.ge⟩
      have hcnt := Finset.card_le_card hsub
      rw [Nat.Ioc_filter_dvd_card_eq_div] at hcnt
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F N a by dsimp [F]; positivity)]
      by_cases hN : N = 0
      · simp [F,hN]
      · have hN' : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
        have hd : ((N / p^a : ℕ) : ℝ) ≤ (N : ℝ) / (p^a : ℕ) := Nat.cast_div_le
        push_cast at hd
        calc
          F N a ≤ (((N / p^a : ℕ) : ℝ) / N) := by dsimp [F]; gcongr
          _ ≤ ((N:ℝ)/(p:ℝ)^a)/N := div_le_div_of_nonneg_right hd hN'.le
          _ = _ := by rw [inv_pow]; field_simp
    have ht := tendsto_tsum_of_dominated_convergence hsumm hlim
      (Filter.Eventually.of_forall hbound)
    convert ht using 1
    · ext N
      exact (fiber_total (exponentEvent N m (insert p s) A) p N).symm
    · congr 1
      rw [tsum_mul_left, Finset.prod_insert hps]
      dsimp [U,G,localMass]
      ring


/-- A little-endian list of binary digit restrictions. A missing bit constraint accepts either value. -/
def exponentMatches : List (Option Bool) → ℕ → Prop
  | [], _ => True
  | o :: w, n => (o = none ∨ o = some (decide (n % 2 = 1))) ∧ exponentMatches w (n / 2)

/-- The probability of each accepted outcome of a bit with odds x. -/
noncomputable def acceptedWeight (o : Option Bool) (b : Bool) (x : ℝ) : ℝ :=
  if o = none ∨ o = some b then (if b then x else 1)/(1+x) else 0

noncomputable def wordProbability : List (Option Bool) → ℝ → ℝ
  | [], _ => 1
  | o :: w, x => (acceptedWeight o false x + acceptedWeight o true x) * wordProbability w (x^2)

open Classical in
theorem word_hasSum (w : List (Option Bool)) {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1) :
    HasSum (fun n : ℕ => if exponentMatches w n then (1-x)*x^n else 0) (wordProbability w x) := by
  induction w generalizing x with
  | nil =>
    have h := (hasSum_geometric_of_lt_one hx0 hx).mul_left (1-x)
    simpa [exponentMatches,wordProbability,ne_of_gt (sub_pos.mpr hx)] using h
  | cons o w ih =>
    have hx2 : x^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hx) (by linarith : 0 < 1+x)]
    have h := ih (sq_nonneg x) hx2
    let f (n : ℕ) := if exponentMatches (o :: w) n then (1-x)*x^n else 0
    have hEven : HasSum (fun k => f (2*k))
        (acceptedWeight o false x * wordProbability w (x^2)) := by
      have heq : (fun k : ℕ => f (2*k)) = fun k : ℕ => acceptedWeight o false x *
          (if exponentMatches w k then (1-x^2)*(x^2)^k else 0) := by
        funext k
        have hh : 2*k/2 = k := by omega
        have hmod : 2*k%2 = 0 := by omega
        by_cases ho : o = none ∨ o = some false <;> by_cases hw : exponentMatches w k <;>
          simp [f,exponentMatches,acceptedWeight,hmod,hh,ho,hw,pow_mul]
        have hxpos : 0 < 1+x := by linarith
        field_simp
        ring
      rw [heq]
      exact h.mul_left _
    have hOdd : HasSum (fun k => f (2*k+1))
        (acceptedWeight o true x * wordProbability w (x^2)) := by
      have heq : (fun k : ℕ => f (2*k+1)) = fun k : ℕ => acceptedWeight o true x *
          (if exponentMatches w k then (1-x^2)*(x^2)^k else 0) := by
        funext k
        have hh : (2*k+1)/2 = k := by omega
        have hmod : (2*k+1)%2 = 1 := by omega
        by_cases ho : o = none ∨ o = some true <;> by_cases hw : exponentMatches w k <;>
          simp [f,exponentMatches,acceptedWeight,hmod,hh,ho,hw,pow_add,pow_mul]
        have hxpos : 0 < 1+x := by linarith
        field_simp
        ring
      rw [heq]
      exact h.mul_left _
    simpa [f,wordProbability,add_mul] using hEven.even_add_odd hOdd

theorem finite_exponent_bits_density (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (words : ℕ → List (Option Bool)) :
    Tendsto (fun N : ℕ => ((exponentEvent N 1 s (fun p => {a | exponentMatches (words p) a})).card : ℝ) / N)
      atTop (𝓝 (∏ p ∈ s, wordProbability (words p) (p:ℝ)⁻¹)) := by
  classical
  have h := exponentEvent_density s (fun p => {a | exponentMatches (words p) a}) hs
    (m := 1) (by decide) (by simp)
  simp only [Nat.cast_one, inv_one, one_mul] at h
  convert h using 2
  apply Finset.prod_congr rfl
  intro p hp
  have hlt : 1 < (p:ℝ) := by exact_mod_cast (hs p hp).one_lt
  exact (word_hasSum (words p) (x := (p:ℝ)⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ hlt)).tsum_eq.symm


theorem exponentMatches_iff_testBit (w : List (Option Bool)) (n : ℕ) :
    exponentMatches w n ↔ ∀ j b, w[j]? = some (some b) → n.testBit j = b := by
  induction w generalizing n with
  | nil => simp [exponentMatches]
  | cons o w ih =>
    rw [exponentMatches, ih]
    constructor
    · rintro ⟨ho,hw⟩ j b h
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst o
        simpa [Nat.testBit_zero, eq_comm] using ho
      | succ j =>
        exact (Nat.testBit_succ n j).trans (hw j b (by simpa using h))
    · intro h
      constructor
      · cases o with
        | none => simp
        | some b =>
          have hh := h 0 b (by simp)
          simpa [Nat.testBit_zero,eq_comm] using hh
      · intro j b hj
        exact (Nat.testBit_succ n j).symm.trans (h (j+1) b (by simpa using hj))

@[simp] theorem wordProbability_unconstrained (w : List (Option Bool)) {x : ℝ} (hx : 0 ≤ x) :
    wordProbability (none :: w) x = wordProbability w (x^2) := by
  have hn : 1+x ≠ 0 := by linarith
  simp [wordProbability,acceptedWeight]
  field_simp

@[simp] theorem wordProbability_false (w : List (Option Bool)) (x : ℝ) :
    wordProbability (some false :: w) x = (1/(1+x)) * wordProbability w (x^2) := by
  simp [wordProbability,acceptedWeight]

@[simp] theorem wordProbability_true (w : List (Option Bool)) (x : ℝ) :
    wordProbability (some true :: w) x = (x/(1+x)) * wordProbability w (x^2) := by
  simp [wordProbability,acceptedWeight]

open Classical in
/-- A disjoint finite union of binary configurations has the sum of the product probabilities.
In particular, on any fixed finite list of bits, a Boolean event is the disjoint union of
its accepted complete configurations. -/
theorem finite_binary_events_density {ι : Type*} (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (T : Finset ι) (words : ι → ℕ → List (Option Bool))
    (exclusive : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ n : ℕ,
      (∀ p ∈ s, exponentMatches (words i p) (n.factorization p)) →
      ¬ (∀ p ∈ s, exponentMatches (words j p) (n.factorization p))) :
    Tendsto (fun N : ℕ => (((Finset.Ioc 0 N).filter (fun n =>
      ∃ i ∈ T, ∀ p ∈ s, exponentMatches (words i p) (n.factorization p))).card : ℝ) / N) atTop
      (𝓝 (∑ i ∈ T, ∏ p ∈ s, wordProbability (words i p) (p:ℝ)⁻¹)) := by
  classical
  let E (N : ℕ) (i : ι) := exponentEvent N 1 s (fun p => {a | exponentMatches (words i p) a})
  have hd (N : ℕ) : (T : Set ι).PairwiseDisjoint (E N) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro n hni hnj
    have hi' := (Finset.mem_filter.mp hni).2.2
    have hj' := (Finset.mem_filter.mp hnj).2.2
    exact exclusive i hi j hj hij n hi' hj'
  have he (N : ℕ) : (Finset.Ioc 0 N).filter (fun n =>
      ∃ i ∈ T, ∀ p ∈ s, exponentMatches (words i p) (n.factorization p)) = T.biUnion (E N) := by
    ext n
    simp only [E,exponentEvent,Finset.mem_biUnion,Finset.mem_filter,one_dvd,true_and,Set.mem_ofPred_eq]
    aesop
  have h := tendsto_finsetSum T (fun i _ => finite_exponent_bits_density s hs (words i))
  refine h.congr' (Filter.Eventually.of_forall (fun N => ?_))
  refine Eq.trans ?_ (congrArg (fun b : Finset ℕ => (b.card : ℝ) / N) (he N).symm)
  rw [Finset.card_biUnion (hd N), Nat.cast_sum, Finset.sum_div]


/-- The coordinate-wise factorization. Bit position j has odds x^(2^j). -/
theorem wordProbability_eq_prod (w : List (Option Bool)) (x : ℝ) :
    wordProbability w x = ∏ j ∈ Finset.range w.length,
      (acceptedWeight (w.getD j none) false (x ^ (2 ^ j)) +
       acceptedWeight (w.getD j none) true (x ^ (2 ^ j))) := by
  induction w generalizing x with
  | nil => simp [wordProbability]
  | cons o w ih =>
    rw [wordProbability, ih, List.length_cons, Finset.prod_range_succ']
    have hh (j : ℕ) : (x^2)^(2^j) = x^(2^(j+1)) := by
      rw [← pow_mul, Nat.pow_succ, mul_comm 2]
    simp [hh,mul_comm]

end InfinitaryDensity

namespace InfinitaryDensity

/-- The same predicate as the registered A307820 statement. -/
def infDiv (d k : ℕ) : Prop :=
  d ∣ k ∧ ∀ p : ℕ, (d.factorization p &&& k.factorization p) = d.factorization p

/-- The sum in the registered A307820 statement. -/
noncomputable def sigmaInf (k : ℕ) : ℕ := by
  classical exact ∑ d ∈ k.divisors.filter (fun d => infDiv d k), d

def bitSet (n : ℕ) : Finset ℕ := n.bitIndices.toFinset

def bitValue (s : Finset ℕ) : ℕ := ∑ j ∈ s, 2 ^ j

@[simp] theorem bitValue_bitSet (n : ℕ) : bitValue (bitSet n) = n := by
  simp [bitValue, bitSet, List.sum_toFinset _ Nat.bitIndices_nodup]

@[simp] theorem bitSet_bitValue (s : Finset ℕ) : bitSet (bitValue s) = s := by
  have hs : bitValue s = (s.sort.map (fun i => 2 ^ i)).sum := by
    simpa [bitValue] using List.sum_toFinset (fun i : ℕ => 2 ^ i) (s.sort_nodup (· ≤ ·))
  rw [hs, bitSet, Nat.bitIndices_sum_map_two_pow s.sortedLT_sort]
  simp

theorem and_eq_iff_bitSet_subset (a b : ℕ) : a &&& b = a ↔ bitSet a ⊆ bitSet b := by
  constructor
  · intro h i hi
    have hab := congrArg (fun n : ℕ => n.testBit i) h
    simp only [Nat.testBit_and] at hab
    simp only [bitSet, List.mem_toFinset, Nat.mem_bitIndices] at hi ⊢
    simp [hi] at hab
    exact hab
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : a.testBit i = true
    · have hb := h (x := i) (by simpa [bitSet] using hi)
      simpa [bitSet, hi] using hb
    · simp [Bool.eq_false_iff.mpr hi]

theorem infDiv_prime_pow {p i e : ℕ} (hp : p.Prime) (hi : i ≤ e) :
    infDiv (p ^ i) (p ^ e) ↔ i &&& e = i := by
  constructor
  · rintro ⟨_, h⟩
    simpa [hp.factorization_pow] using h p
  · intro h
    refine ⟨pow_dvd_pow p hi, fun q => ?_⟩
    by_cases he : q = p
    · subst q
      simpa [hp.factorization_pow] using h
    · simp [hp.factorization_pow, Ne.symm he]

theorem sigmaInf_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigmaInf (p ^ e) = ∏ j ∈ bitSet e, (1 + p ^ (2 ^ j)) := by
  classical
  rw [sigmaInf, Finset.sum_filter, Nat.sum_divisors_prime_pow hp, Finset.prod_one_add]
  calc
    _ = ∑ i ∈ (Finset.range (e+1)).filter (fun i => i &&& e = i), p ^ i := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      rw [infDiv_prime_pow hp (by simpa using hi)]
      split_ifs <;> rfl
    _ = _ := by
      apply Finset.sum_bij (fun i _ => bitSet i)
      · intro i hi
        exact Finset.mem_powerset.mpr ((and_eq_iff_bitSet_subset i e).mp (Finset.mem_filter.mp hi).2)
      · intro a ha b hb h
        simpa using congrArg bitValue h
      · intro s hs
        have h : bitValue s &&& e = bitValue s :=
          (and_eq_iff_bitSet_subset _ _).mpr (by simpa using Finset.mem_powerset.mp hs)
        exact ⟨bitValue s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
          have := Nat.and_le_right (n := bitValue s) (m := e); omega), h⟩, by simp⟩
      · intro i hi
        rw [Finset.prod_pow_eq_pow_sum]
        exact congrArg (fun j => p ^ j) (bitValue_bitSet i).symm


/-- On relatively prime factors the registered divisor predicate separates. -/
theorem infDiv_mul_iff {a b m n : ℕ} (hmn : m.Coprime n) (hm : m ≠ 0) (hn : n ≠ 0)
    (ha : a ∣ m) (hb : b ∣ n) :
    infDiv (a*b) (m*n) ↔ infDiv a m ∧ infDiv b n := by
  have ha0 : a ≠ 0 := fun he => hm (by simpa [he] using ha)
  have hb0 : b ≠ 0 := fun he => hn (by simpa [he] using hb)
  have atFactor (q : ℕ) :
      ((a*b).factorization q &&& (m*n).factorization q = (a*b).factorization q) ↔
      (a.factorization q &&& m.factorization q = a.factorization q) ∧
      (b.factorization q &&& n.factorization q = b.factorization q) := by
    rw [Nat.factorization_mul ha0 hb0, Nat.factorization_mul hm hn]
    simp only [Finsupp.add_apply]
    by_cases hq : q.Prime
    · have disj : ¬ q ∣ m ∨ ¬ q ∣ n := by
        by_contra! h
        have hg := Nat.dvd_gcd h.1 h.2
        rw [hmn.gcd_eq_one, Nat.dvd_one] at hg
        exact hq.ne_one hg
      rcases disj with h | h
      · have h' : ¬ q ∣ a := fun hh => h (hh.trans ha)
        simp [Nat.factorization_eq_zero_of_not_dvd h, Nat.factorization_eq_zero_of_not_dvd h']
      · have h' : ¬ q ∣ b := fun hh => h (hh.trans hb)
        simp [Nat.factorization_eq_zero_of_not_dvd h, Nat.factorization_eq_zero_of_not_dvd h']
    · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
  simp only [infDiv, Nat.mul_dvd_mul ha hb, ha, hb, true_and]
  exact ⟨fun h => ⟨fun q => ((atFactor q).mp (h q)).1, fun q => ((atFactor q).mp (h q)).2⟩,
         fun h q => (atFactor q).mpr ⟨h.1 q, h.2 q⟩⟩

noncomputable def infDivWeight (m d : ℕ) : ℕ := by
  classical exact if infDiv d m then d else 0

theorem sigmaInf_eq_sum (m : ℕ) : sigmaInf m = ∑ d ∈ m.divisors, infDivWeight m d := by
  classical simp only [sigmaInf, Finset.sum_filter, infDivWeight]

theorem sigmaInf_mul {m n : ℕ} (h : m.Coprime n) :
    sigmaInf (m*n) = sigmaInf m * sigmaInf n := by
  classical
  by_cases hm : m = 0
  · simp [hm, sigmaInf]
  by_cases hn : n = 0
  · simp [hn, sigmaInf]
  rw [sigmaInf_eq_sum, h.divisors_mul, Finset.sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach,
    infDivWeight (m*n) (x.val.1*x.val.2)) = _
  rw [Finset.sum_attach _ (fun x : ℕ × ℕ => infDivWeight (m*n) (x.1*x.2)), Finset.sum_product, sigmaInf_eq_sum, sigmaInf_eq_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have hab := infDiv_mul_iff h hm hn (Nat.mem_divisors.mp ha).1 (Nat.mem_divisors.mp hb).1
  by_cases h₁ : infDiv a m <;> by_cases h₂ : infDiv b n <;>
    simp [infDivWeight, hab, h₁, h₂]


theorem sigmaInf_eq_prod {n : ℕ} (hn : n ≠ 0) :
    sigmaInf n = ∏ p ∈ n.primeFactors, ∏ j ∈ bitSet (n.factorization p), (1 + p ^ (2 ^ j)) := by
  rw [Nat.multiplicative_factorization sigmaInf (fun _ _ h => sigmaInf_mul h)
      (by simpa [bitSet] using sigmaInf_prime_pow Nat.prime_two 0) hn]
  exact Finset.prod_congr n.support_factorization (fun p hp =>
    sigmaInf_prime_pow (Nat.prime_of_mem_primeFactors hp) _)

theorem nat_eq_prod_bits {n : ℕ} (hn : n ≠ 0) :
    n = ∏ p ∈ n.primeFactors, ∏ j ∈ bitSet (n.factorization p), p ^ (2 ^ j) := by
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := Nat.prod_primeFactors_pow_factorization hn
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [Finset.prod_pow_eq_pow_sum]
      exact congrArg (fun i => p ^ i) (bitValue_bitSet _).symm

theorem sigmaInf_ratio_eq_prod {n : ℕ} (hn : n ≠ 0) :
    (sigmaInf n : ℝ) / n = ∏ p ∈ n.primeFactors, ∏ j ∈ bitSet (n.factorization p),
        (1 + 1 / (p : ℝ) ^ (2 ^ j)) := by
  rw [sigmaInf_eq_prod hn]
  conv_lhs => enter [2]; rw [nat_eq_prod_bits hn]
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  have h : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  field_simp
  ring

theorem log_sigmaInf_ratio {n : ℕ} (hn : n ≠ 0) :
    Real.log ((sigmaInf n : ℝ) / n) =
      ∑ p ∈ n.primeFactors, ∑ j ∈ bitSet (n.factorization p),
        Real.log (1 + 1 / (p : ℝ) ^ (2 ^ j)) := by
  rw [sigmaInf_ratio_eq_prod hn, Real.log_prod (fun p hp => ?_)]
  · apply Finset.sum_congr rfl
    intro p hp
    exact Real.log_prod (fun j hj => by positivity)
  · exact Finset.prod_ne_zero_iff.mpr (fun j hj => by positivity)

end InfinitaryDensity

namespace InfinitaryDensity

private theorem exp_chord {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x - 1 ≤ (Real.exp 1 - 1) * x := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr h1) hx (show 1-x+x=1 by ring)
  simp [smul_eq_mul] at h
  linarith

/-- Product of exponential moments for independent Bernoulli contributions of size at most one. -/
theorem bernoulliMoment {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1)
    (hm : (∑ i ∈ s, p i * x i) ≤ 1) :
    (∏ i ∈ s, (1 + p i * (Real.exp (x i) - 1))) ≤ Real.exp (Real.exp 1 - 1) := by
  let c := Real.exp 1 - 1
  have hc : 0 ≤ c := by dsimp [c]; linarith [Real.exp_one_gt_two]
  calc
    _ ≤ ∏ i ∈ s, Real.exp (c * (p i * x i)) := by
      apply Finset.prod_le_prod
      · intro i hi
        have := Real.one_le_exp (hx i hi).1
        exact add_nonneg zero_le_one (mul_nonneg (hp i hi) (sub_nonneg.mpr this))
      · intro i hi
        have a := mul_le_mul_of_nonneg_left (exp_chord (hx i hi).1 (hx i hi).2) (hp i hi)
        calc
          _ ≤ c * (p i * x i) + 1 := by dsimp [c]; linarith
          _ ≤ _ := Real.add_one_le_exp _
    _ = Real.exp (c * ∑ i ∈ s, p i * x i) := by rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.mpr (by simpa [c] using mul_le_mul_of_nonneg_left hm hc)

/-- The exponential Markov bound used for the omitted factors is below two parts per million. -/
theorem tailException : Real.exp (Real.exp 1 - 16) < 1 / 500000 := by
  have ha : (2.7 : ℝ)^13 ≤ (Real.exp 1)^13 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  have hb : (1.25 : ℝ) ≤ Real.exp (1/4) := by linarith [Real.add_one_le_exp (1/4)]
  have h : (500000 : ℝ) < Real.exp (16 - Real.exp 1) := by
    calc
      _ < (2.7 : ℝ)^13 * 1.25 := by norm_num
      _ ≤ Real.exp 1 ^ 13 * Real.exp (1/4) := mul_le_mul ha hb (by norm_num) (by positivity)
      _ = Real.exp (13 + 1/4) := by rw [Real.exp_add, ← Real.exp_nat_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [Real.exp_one_lt_d9])
  rw [show Real.exp 1 - 16 = -(16 - Real.exp 1) by ring, Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) h

private theorem reciprocal_sum (B n : ℕ) (hB : 0 < B) :
    (∑ r ∈ Finset.Ico B (B+n), (1 : ℝ) / ((r : ℝ) * (r+1))) =
      1 / (B : ℝ) - 1 / (B+n : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
    push_cast
    have h : (0 : ℝ) < B + n := by positivity
    field_simp
    ring

/-- Uniform exponential moment bound for every finite selection of omitted prime-power bits. -/
theorem tailProduct (B n : ℕ) (hB : 0 < B) (s : Finset ℕ) (hs : s ⊆ Finset.Ico B (B+n)) :
    (∏ r ∈ s, (1 + (1 / ((r : ℝ)+1)) * (Real.exp (B * Real.log (1 + 1 / (r : ℝ))) - 1))) ≤
        Real.exp (Real.exp 1 - 1) := by
  have bounds {r : ℕ} (hr : r ∈ s) :
      0 ≤ (B : ℝ) * Real.log (1 + 1 / (r : ℝ)) ∧
      (B : ℝ) * Real.log (1 + 1 / (r : ℝ)) ≤ B / (r : ℝ) := by
    have hr0 : 0 < r := lt_of_lt_of_le hB (Finset.mem_Ico.mp (hs hr)).1
    have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1+1/(r : ℝ) by positivity)
    constructor
    · exact mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    · rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa using hlog) (by positivity)
  apply bernoulliMoment
  · intros; positivity
  · intro r hr
    refine ⟨(bounds hr).1, (bounds hr).2.trans ?_⟩
    have hr0 := lt_of_lt_of_le hB (Finset.mem_Ico.mp (hs hr)).1
    apply (div_le_one (by exact_mod_cast hr0)).mpr
    exact_mod_cast (Finset.mem_Ico.mp (hs hr)).1
  · calc
      _ ≤ ∑ r ∈ s, ((B : ℝ) * (1 / ((r : ℝ)*(r+1)))) := by
        apply Finset.sum_le_sum
        intro r hr
        have h := mul_le_mul_of_nonneg_left (bounds hr).2 (show 0 ≤ 1 / ((r : ℝ)+1) by positivity)
        convert h using 1
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ ∑ r ∈ Finset.Ico B (B+n), ((B : ℝ) * (1 / ((r : ℝ)*(r+1)))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
      _ ≤ 1 := by
        rw [← Finset.mul_sum, reciprocal_sum B n hB, mul_sub]
        have h0 : (B : ℝ) ≠ 0 := by positivity
        simp [h0]
        positivity

/-- Empirical total beyond B over integers 1 through N. A retained bit of weight r
requires r to divide the sampled integer. The bound is uniform in the upper cutoff. -/
theorem empiricalTail (B M N : ℕ) (hB : 0 < B) (active : ℕ → ℕ → Prop)
    [DecidableRel active] (hd : ∀ k r, active k r → r ∣ k) :
    (∑ k ∈ Finset.Ioc 0 N, ∑ j ∈ Finset.Ico B (B+M),
      if active k (j+1) then Real.log (1 + 1 / ((j : ℝ)+1)) else 0) ≤ N / (B : ℝ) := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j ∈ Finset.Ico B (B+M), (N : ℝ) * (1 / ((j : ℝ)*(j+1))) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj0 : (0 : ℝ) < j := by exact_mod_cast lt_of_lt_of_le hB (Finset.mem_Ico.mp hj).1
      let x := (j : ℝ)+1
      have hx : 0 < x := by dsimp [x]; positivity
      have hw : Real.log (1+1/x) ≤ 1/x := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1+1/x by positivity)
        linarith
      have hc : ((N / (j+1) : ℕ) : ℝ) * x ≤ N := by
        dsimp [x]
        exact_mod_cast Nat.div_mul_le_self N (j+1)
      calc
        _ ≤ ∑ k ∈ Finset.Ioc 0 N, (if (j+1) ∣ k then 1/x else 0) := by
          apply Finset.sum_le_sum
          intro k _
          by_cases ha : active k (j+1)
          · simpa [ha, hd k (j+1) ha] using hw
          · simp only [if_neg ha]
            split <;> positivity
        _ = ((N / (j+1) : ℕ) : ℝ) * (1/x) := by
          rw [← Finset.sum_filter]
          simp [Nat.Ioc_filter_dvd_card_eq_div]
        _ ≤ _ := by
          have hcast : 0 ≤ ((N / (j+1) : ℕ) : ℝ) := by positivity
          dsimp [x] at *
          field_simp
          nlinarith
    _ ≤ _ := by
      rw [← Finset.mul_sum, reciprocal_sum B M hB, mul_sub, mul_one_div]
      have hpos : 0 ≤ (N : ℝ) * (1 / (B+M : ℕ)) := by positivity
      linarith

/-- Outlier count for the empirical truncation, in the form used to pass from
finite prime-power observations to a limiting abundance frequency. -/
theorem empiricalTailCount (B M N : ℕ) (hB : 0 < B) (active : ℕ → ℕ → Prop)
    [DecidableRel active] (hd : ∀ k r, active k r → r ∣ k) (η : ℝ) (hη : 0 < η) :
    let T := fun k : ℕ => ∑ j ∈ Finset.Ico B (B+M),
      if active k (j+1) then Real.log (1 + 1 / ((j : ℝ)+1)) else 0
    (((Finset.Ioc 0 N).filter (fun k => η ≤ T k)).card : ℝ) / N ≤ 1 / ((B : ℝ) * η) := by
  classical
  intro T
  let I := Finset.Ioc 0 N
  let A := I.filter (fun k => η ≤ T k)
  have hT (k : ℕ) : 0 ≤ T k := by
    dsimp [T]
    apply Finset.sum_nonneg
    intro j hj
    split
    · exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    · exact le_rfl
  have hsum : (A.card : ℝ)*η ≤ (N : ℝ)/B := calc
    _ = ∑ _k ∈ A, η := by simp
    _ ≤ ∑ k ∈ A, T k := Finset.sum_le_sum (fun k hk => (Finset.mem_filter.mp hk).2)
    _ ≤ ∑ k ∈ I, T k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _ => hT k)
    _ ≤ _ := empiricalTail B M N hB active hd
  change (A.card : ℝ) / N ≤ _
  by_cases hz : N = 0
  · rw [hz]
    simp only [Nat.cast_zero, div_zero]
    positivity
  · have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hB' : (0 : ℝ) < B := by exact_mod_cast hB
    field_simp at hsum ⊢
    linarith

end InfinitaryDensity

namespace InfinitaryDensity

open Filter Topology

def bitPrimes (B : ℕ) := (Finset.range (B+1)).filter Nat.Prime

def bitPower (c : ℕ × ℕ) : ℕ := c.1 ^ (2 ^ c.2)

def bitCoordinates (B : ℕ) : Finset (ℕ × ℕ) :=
  (bitPrimes B ×ˢ Finset.range B).filter (fun c => bitPower c ≤ B)

theorem mem_bitCoordinates {B p j : ℕ} :
    (p,j) ∈ bitCoordinates B ↔ p ∈ bitPrimes B ∧ j < B ∧ bitPower (p,j) ≤ B := by
  simp [bitCoordinates,and_assoc]

def retainedBits (B n : ℕ) :=
  (bitCoordinates B).filter fun c => (n.factorization c.1).testBit c.2

noncomputable def logWeight (c : ℕ × ℕ) : ℝ := Real.log (1 + 1 / (bitPower c : ℝ))

noncomputable def truncatedLog (B n : ℕ) : ℝ := ∑ c ∈ retainedBits B n, logWeight c

def bitWord (B : ℕ) (t : Finset (ℕ × ℕ)) (p : ℕ) : List (Option Bool) :=
  List.ofFn fun j : Fin B =>
    if (p,j.val) ∈ bitCoordinates B then some (decide ((p,j.val) ∈ t)) else none

theorem matches_bitWord (B p v : ℕ) (t : Finset (ℕ × ℕ)) :
    exponentMatches (bitWord B t p) v ↔
      ∀ j, (p,j) ∈ bitCoordinates B → v.testBit j = decide ((p,j) ∈ t) := by
  rw [exponentMatches_iff_testBit]
  constructor
  · intro h j hj
    apply h j
    have hj' := (mem_bitCoordinates.mp hj).2.1
    simp [bitWord,hj',hj]
  · intro h j b hb
    by_cases hj : j < B
    · by_cases hc : (p,j) ∈ bitCoordinates B
      · exact (h j hc).trans (by simpa [bitWord,hj,hc] using hb)
      · simp [bitWord,hj,hc] at hb
    · simp [bitWord,hj] at hb

theorem bitWord_configuration {B n : ℕ} {t : Finset (ℕ × ℕ)} (ht : t ⊆ bitCoordinates B) :
    (∀ p ∈ bitPrimes B, exponentMatches (bitWord B t p) (n.factorization p)) ↔
      t = retainedBits B n := by
  constructor
  · intro h
    ext c
    rcases c with ⟨p,j⟩
    by_cases hc : (p,j) ∈ bitCoordinates B
    · have hv := (matches_bitWord ..).mp (h p (mem_bitCoordinates.mp hc).1) j hc
      simp [retainedBits,hc,hv]
    · simpa [retainedBits,hc] using mt (@ht (p,j)) hc
  · rintro rfl p hp
    apply (matches_bitWord ..).mpr
    intro j hj
    simp [retainedBits,hj]

noncomputable def coordinateMass (B : ℕ) (t : Finset (ℕ × ℕ)) : ℝ :=
  ∏ c ∈ bitCoordinates B, if c ∈ t then 1 / ((bitPower c : ℝ) + 1)
                              else (bitPower c : ℝ) / ((bitPower c : ℝ) + 1)

private theorem word_local {B p j : ℕ} (t : Finset (ℕ × ℕ)) (hp : p.Prime) (hj : j<B) :
    let w := bitWord B t p
    let x := (p:ℝ)⁻¹ ^ (2 ^ j)
    acceptedWeight (w.getD j none) false x + acceptedWeight (w.getD j none) true x =
      if (p,j) ∈ bitCoordinates B then
        (if (p,j) ∈ t then 1/((bitPower (p,j):ℝ)+1)
                       else (bitPower (p,j):ℝ)/((bitPower (p,j):ℝ)+1)) else 1 := by
  dsimp only
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hpow : 0 < (p:ℝ)^(2^j) := by positivity
  by_cases hc : (p,j) ∈ bitCoordinates B <;> by_cases ht : (p,j) ∈ t <;>
    simp [List.getD,bitWord,hj,hc,ht,acceptedWeight,bitPower] <;>
    field_simp

theorem coordinateMass_eq (B : ℕ) (t : Finset (ℕ × ℕ)) :
    (∏ p ∈ bitPrimes B, wordProbability (bitWord B t p) (p:ℝ)⁻¹) = coordinateMass B t := by
  unfold coordinateMass bitCoordinates
  rw [Finset.prod_filter, Finset.prod_product]
  apply Finset.prod_congr rfl
  intro p hp
  rw [wordProbability_eq_prod]
  simp only [bitWord,List.length_ofFn]
  apply Finset.prod_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have h := word_local t (Finset.mem_filter.mp hp).2 hj'
  simpa [bitWord,mem_bitCoordinates,hp,hj'] using h

open Classical in
/-- The frequency of every event determined by the prime powers up to B converges to its
explicit product-Bernoulli mass. Apply this to a strict or non-strict log threshold. -/
theorem retainedBits_density (B : ℕ) (P : Finset (ℕ × ℕ) → Prop) :
    Tendsto (fun N : ℕ => (((Finset.Ioc 0 N).filter (fun n => P (retainedBits B n))).card : ℝ)/N)
      atTop (𝓝 (∑ t ∈ (bitCoordinates B).powerset.filter P, coordinateMass B t)) := by
  classical
  let T := (bitCoordinates B).powerset.filter P
  have sub {t} (ht : t ∈ T) : t ⊆ bitCoordinates B := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
  have h := finite_binary_events_density (bitPrimes B) (fun p hp => (Finset.mem_filter.mp hp).2)
    T (bitWord B) (by
      intro t ht u hu htu n h1 h2
      exact htu (((bitWord_configuration (sub ht)).mp h1).trans ((bitWord_configuration (sub hu)).mp h2).symm))
  simp_rw [coordinateMass_eq] at h
  refine h.congr' (Filter.Eventually.of_forall fun N => ?_)
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ)/N)
  ext n
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨t,ht,hw⟩
    rw [← (bitWord_configuration (sub ht)).mp hw]
    exact (Finset.mem_filter.mp ht).2
  · intro hP
    have hsub := Finset.filter_subset (fun c : ℕ × ℕ => (n.factorization c.1).testBit c.2 = true) (bitCoordinates B)
    exact ⟨retainedBits B n, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,hP⟩,
      (bitWord_configuration hsub).mpr rfl⟩

open Classical in
theorem truncatedLog_threshold_density (B : ℕ) (x : ℝ) :
    Tendsto (fun N : ℕ => (((Finset.Ioc 0 N).filter (fun n => x < truncatedLog B n)).card : ℝ)/N)
      atTop (𝓝 (∑ t ∈ (bitCoordinates B).powerset.filter (fun t => x < ∑ c ∈ t, logWeight c), coordinateMass B t)) :=
  retainedBits_density B (fun t => x < ∑ c ∈ t, logWeight c)

end InfinitaryDensity

namespace InfinitaryDensity

open Filter Topology

def primePowerBits (B : ℕ) : Finset ℕ := (bitCoordinates B).image bitPower

noncomputable def powerLog (t : Finset ℕ) : ℝ :=
  ∑ r ∈ t, Real.log (1 + 1/(r:ℝ))

theorem bitPower_inj_prime {a b : ℕ × ℕ} (ha : a.1.Prime) (hb : b.1.Prime)
    (he : bitPower a = bitPower b) : a = b := by
  have h := ha.pow_inj' hb (by positivity : (2:ℕ)^a.2 ≠ 0) (by positivity : (2:ℕ)^b.2 ≠ 0) he
  exact Prod.ext h.1 (Nat.pow_right_injective (by decide : 2 ≤ 2) h.2)

theorem bitCoordinates_injOn (B : ℕ) : Set.InjOn bitPower (bitCoordinates B : Set (ℕ × ℕ)) := by
  intro a ha b hb he
  exact bitPower_inj_prime (Finset.mem_filter.mp (mem_bitCoordinates.mp ha).1).2
    (Finset.mem_filter.mp (mem_bitCoordinates.mp hb).1).2 he

theorem mem_bitCoordinates_prime {p j B : ℕ} :
    (p,j) ∈ bitCoordinates B ↔ Nat.Prime p ∧ p ^ (2 ^ j) ≤ B := by
  rw [mem_bitCoordinates]
  constructor
  · intro h
    exact ⟨(Finset.mem_filter.mp h.1).2,h.2.2⟩
  · rintro ⟨hp,hB⟩
    have h1 := (le_self_pow hp.one_le (by positivity : (2:ℕ)^j ≠ 0)).trans hB
    have h2 : j < p^(2^j) := calc
      j < 2^j := Nat.lt_two_pow_self
      _ < 2^(2^j) := Nat.lt_two_pow_self
      _ ≤ p^(2^j) := Nat.pow_le_pow_left hp.two_le _
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩,by omega,hB⟩

theorem mem_primePowerBits {r B : ℕ} :
    r ∈ primePowerBits B ↔ r ≤ B ∧ ∃ p j : ℕ, Nat.Prime p ∧ r = p^(2^j) := by
  constructor
  · rintro hr
    obtain ⟨⟨p,j⟩,hc,rfl⟩ := Finset.mem_image.mp hr
    have h := mem_bitCoordinates_prime.mp hc
    exact ⟨h.2,p,j,h.1,rfl⟩
  · rintro ⟨h,p,j,hp,rfl⟩
    exact Finset.mem_image.mpr ⟨(p,j),mem_bitCoordinates_prime.mpr ⟨hp,h⟩,rfl⟩

theorem coordinateMass_image {B : ℕ} {t : Finset (ℕ × ℕ)} (ht : t ⊆ bitCoordinates B) :
    coordinateMass B t = configMass (primePowerBits B) (t.image bitPower) := by
  unfold coordinateMass configMass primePowerBits
  rw [Finset.prod_image (bitCoordinates_injOn B)]
  apply Finset.prod_congr rfl
  intro c hc
  have h : bitPower c ∈ t.image bitPower ↔ c ∈ t := by
    constructor
    · intro h
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp h
      exact (bitCoordinates_injOn B (ht ha) hc he) ▸ ha
    · exact fun hh => Finset.mem_image.mpr ⟨c,hh,rfl⟩
  simp [h]

theorem powerLog_image {B : ℕ} {t : Finset (ℕ × ℕ)} (ht : t ⊆ bitCoordinates B) :
    powerLog (t.image bitPower) = ∑ c ∈ t, logWeight c := by
  unfold powerLog logWeight
  rw [Finset.sum_image (fun _ hu _ hv => bitCoordinates_injOn B (ht hu) (ht hv))]

open Classical in
theorem primePower_event_density (B : ℕ) (P : Finset ℕ → Prop) :
    Tendsto (fun N : ℕ => (((Finset.Ioc 0 N).filter (fun n => P ((retainedBits B n).image bitPower))).card : ℝ)/N)
      atTop (𝓝 (∑ t ∈ (primePowerBits B).powerset.filter P, configMass (primePowerBits B) t)) := by
  classical
  have h := retainedBits_density B (fun t => P (t.image bitPower))
  convert h using 2
  symm
  apply Finset.sum_bij (fun t _ => t.image bitPower)
  · intro t ht
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp h₁)),h₂⟩
  · intro a ha b hb he
    have ha' := Finset.mem_powerset.mp (Finset.mem_filter.mp ha).1
    have hb' := Finset.mem_powerset.mp (Finset.mem_filter.mp hb).1
    apply Finset.Subset.antisymm
    · exact (Finset.image_subset_image_iff_of_injOn (bitCoordinates_injOn B) ha' hb').mp he.le
    · exact (Finset.image_subset_image_iff_of_injOn (bitCoordinates_injOn B) hb' ha').mp he.ge
  · intro u hu
    let t := (bitCoordinates B).filter (fun c => bitPower c ∈ u)
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1
    have he : t.image bitPower = u := by
      ext r
      constructor
      · intro hr
        obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hr
        exact (Finset.mem_filter.mp hc).2
      · intro hr
        obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp (hsub hr)
        exact Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨hc,hr⟩,rfl⟩
    exact ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),he ▸ (Finset.mem_filter.mp hu).2⟩,he⟩
  · intro t ht
    exact coordinateMass_image (Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1)

open Classical in
theorem truncatedLog_power_threshold_density (B : ℕ) (x : ℝ) :
    Tendsto (fun N : ℕ => (((Finset.Ioc 0 N).filter (fun n => x < truncatedLog B n)).card : ℝ)/N)
      atTop (𝓝 (∑ t ∈ (primePowerBits B).powerset.filter (fun t => x < powerLog t),
        configMass (primePowerBits B) t)) := by
  have h := primePower_event_density B (fun t => x < powerLog t)
  have he (n : ℕ) : powerLog ((retainedBits B n).image bitPower) = truncatedLog B n :=
    powerLog_image (Finset.filter_subset _ _ : retainedBits B n ⊆ bitCoordinates B)
  simpa only [he] using h

end InfinitaryDensity

namespace InfinitaryDensity

/-- A finite Bernoulli expectation, with the mass already used by the bit-count theorem. -/
noncomputable def blockMean (s : Finset ℕ) (g : ℕ → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, configMass s t * f (∑ p ∈ t, g p)

theorem blockMean_insert (s : Finset ℕ) {p : ℕ} (hp : p ∉ s) (g : ℕ → ℝ) (f : ℝ → ℝ) :
    blockMean (insert p s) g f =
      (p : ℝ)/(p+1) * blockMean s g f +
      1/((p : ℝ)+1) * blockMean s g (fun v => f (g p + v)) := by
  classical
  simp only [blockMean, Finset.sum_powerset_insert hp, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro t ht
    have hpt : p ∉ t := fun h => hp (Finset.mem_powerset.mp ht h)
    simp [configMass, Finset.prod_insert hp, hpt, mul_assoc]
  · apply Finset.sum_congr rfl
    intro t ht
    have hpt : p ∉ t := fun h => hp (Finset.mem_powerset.mp ht h)
    rw [Finset.sum_insert hpt]
    have hm : configMass (insert p s) (insert p t) = 1/((p : ℝ)+1) * configMass s t := by
      unfold configMass
      rw [Finset.prod_insert hp, if_pos (Finset.mem_insert_self _ _)]
      congr 1
      apply Finset.prod_congr rfl
      intro q hq
      have hn : q ≠ p := fun he => hp (he ▸ hq)
      simp [hn]
    rw [hm, mul_assoc]

private theorem extend_window (b u : Finset ℕ) (g : ℕ → ℝ) (δ c : ℝ)
    (base : ∀ x, blockMean b g (fun v => if v ∈ Set.Ico x (x+δ) then 1 else 0) ≤ c) :
    ∀ x, blockMean (b ∪ u) g (fun v => if v ∈ Set.Ico x (x+δ) then 1 else 0) ≤ c := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using base
  | @insert p u hp ih =>
    intro x
    by_cases hpb : p ∈ b ∪ u
    · simpa [Finset.union_insert, Finset.insert_eq_of_mem hpb] using ih x
    · rw [Finset.union_insert, blockMean_insert _ hpb]
      have hshift : (fun v : ℝ => if g p + v ∈ Set.Ico x (x+δ) then (1:ℝ) else 0) =
          (fun v => if v ∈ Set.Ico (x-g p) (x-g p+δ) then 1 else 0) := by
        funext v
        have eq : g p + v ∈ Set.Ico x (x+δ) ↔ v ∈ Set.Ico (x-g p) (x-g p+δ) := by
          simp only [Set.mem_Ico]; constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
        simp_rw [eq]
      rw [hshift]
      have h₁ := mul_le_mul_of_nonneg_left (ih x) (show 0 ≤ (p : ℝ)/(p+1) by positivity)
      have h₂ := mul_le_mul_of_nonneg_left (ih (x-g p)) (show 0 ≤ 1/((p : ℝ)+1) by positivity)
      have hsum : (p : ℝ)/(p+1)*c + 1/((p : ℝ)+1)*c = c := by field_simp
      linarith

private lemma log_ratio_eq {s : Finset ℕ} (hp : ∀ p ∈ s, 0 < p) :
    Real.log (ratio s : ℝ) = powerLog s := by
  unfold ratio powerLog
  push_cast
  rw [Real.log_prod]
  · apply Finset.sum_congr rfl
    intro p h
    congr 1
    have pos : (0 : ℝ) < p := by exact_mod_cast hp p h
    field_simp
  · intro p h
    have pos : (0 : ℝ) < p := by exact_mod_cast hp p h
    positivity

noncomputable def modelTail (B : ℕ) (t : ℝ) : ℝ :=
  blockMean (primePowerBits B) (fun p => Real.log (1+1/(p:ℝ))) (fun v => if t < v then 1 else 0)

theorem modelTail_eq (B : ℕ) (x : ℝ) :
    modelTail B x = ∑ t ∈ (primePowerBits B).powerset.filter (fun t => x < powerLog t),
        configMass (primePowerBits B) t := by
  classical
  rw [Finset.sum_filter]
  unfold modelTail blockMean powerLog
  apply Finset.sum_congr rfl
  intro t _
  simp only [mul_ite, mul_one, mul_zero]

theorem modelTail_windows (t : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ B : ℕ in Filter.atTop, modelTail B (t-η) ≤ modelTail B t + ε := by
  classical
  obtain ⟨b,hb,hm⟩ := smallPrimeBlock hε
  obtain ⟨δ,hδ,hw⟩ := smallWindows b hb
  let g := fun p : ℕ => Real.log (1 + 1/(p:ℝ))
  have hbnd (x : ℝ) :
      blockMean b g (fun v => if v ∈ Set.Ico x (x+δ) then 1 else 0) ≤ ε := by
    apply le_trans _ (le_trans (hw x) hm.le)
    rw [Finset.sum_filter]
    unfold blockMean
    apply Finset.sum_le_sum
    intro u hu
    have hlog := log_ratio_eq (s := u) (fun p h => (hb p (Finset.mem_powerset.mp hu h)).1.pos)
    rw [hlog]
    change configMass b u * (if powerLog u ∈ Set.Ico x (x+δ) then 1 else 0) ≤
      (if powerLog u ∈ Set.Ico x (x+δ) then configMass b u else 0)
    simp only [mul_ite, mul_one, mul_zero, le_refl]
  refine ⟨δ/2,by positivity, Filter.eventually_atTop.mpr ⟨b.sup id, ?_⟩⟩
  intro B hB
  let s := primePowerBits B
  have hs : b ⊆ s := by
    intro p hp
    exact mem_primePowerBits.mpr ⟨(Finset.le_sup (f := id) hp).trans hB,
      p,0,(hb p hp).1,by simp⟩
  have ext := extend_window b s g δ ε hbnd (t-δ/2)
  rw [Finset.union_eq_right.mpr hs] at ext
  refine le_trans ?_ (show modelTail B t +
    blockMean s g (fun v => if v ∈ Set.Ico (t-δ/2) (t-δ/2+δ) then 1 else 0) ≤
    modelTail B t + ε by linarith only [ext])
  dsimp only [modelTail, blockMean, s, g]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u hu
  change configMass s u * (if t-δ/2 < powerLog u then 1 else 0) ≤
    configMass s u * (if t < powerLog u then 1 else 0) +
    configMass s u * (if powerLog u ∈ Set.Ico (t-δ/2) (t-δ/2+δ) then 1 else 0)
  rw [← mul_add]
  have hmass : 0 ≤ configMass s u := by
    apply Finset.prod_nonneg; intro p _; split <;> positivity
  apply mul_le_mul_of_nonneg_left _ hmass
  simp only [Set.mem_Ico]
  split_ifs <;> grind

end InfinitaryDensity

namespace InfinitaryDensity

def fullBits (n : ℕ) : Finset (ℕ × ℕ) :=
  n.primeFactors.biUnion fun p => (bitSet (n.factorization p)).image (fun j => (p,j))

def fullPowerBits (n : ℕ) : Finset ℕ := (fullBits n).image bitPower

theorem mem_fullBits {p j n : ℕ} :
    (p,j) ∈ fullBits n ↔ p ∈ n.primeFactors ∧ (n.factorization p).testBit j := by
  simp [fullBits,bitSet]

theorem fullPowerBits_dvd (n r : ℕ) (hr : r ∈ fullPowerBits n) : r ∣ n := by
  obtain ⟨⟨p,j⟩,hc,rfl⟩ := Finset.mem_image.mp hr
  have h := mem_fullBits.mp hc
  have hp := Nat.prime_of_mem_primeFactors h.1
  apply (hp.pow_dvd_iff_le_factorization (Nat.mem_primeFactors.mp h.1).2.2).mpr
  exact Nat.two_pow_le_of_mem_bitIndices (Nat.mem_bitIndices.mpr h.2)

theorem log_fullPowerBits {n : ℕ} (hn : n ≠ 0) :
    Real.log ((sigmaInf n : ℝ)/n) = powerLog (fullPowerBits n) := by
  rw [log_sigmaInf_ratio hn]
  unfold fullPowerBits powerLog
  rw [Finset.sum_image (fun a ha b hb => bitPower_inj_prime
    (Nat.prime_of_mem_primeFactors (mem_fullBits.mp ha).1)
    (Nat.prime_of_mem_primeFactors (mem_fullBits.mp hb).1))]
  unfold fullBits
  rw [Finset.sum_biUnion (by
    intro p hp q hq hne
    apply Finset.disjoint_left.mpr
    intro c hc hd
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hd
    exact hne (congrArg Prod.fst he).symm)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_image (fun a _ b _ he => congrArg Prod.snd he)]
  simp [bitPower]

theorem retained_power_filter (B n : ℕ) :
    (retainedBits B n).image bitPower = (fullPowerBits n).filter (fun r => r ≤ B) := by
  ext r
  constructor
  · intro hr
    obtain ⟨⟨p,j⟩,hc,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hc,hv⟩ := Finset.mem_filter.mp hc
    obtain ⟨hp,hB⟩ := mem_bitCoordinates_prime.mp hc
    have hv' : n.factorization p ≠ 0 := by intro h; simp [h] at hv
    have hm : p ∈ n.primeFactors := by simpa only [← Nat.support_factorization,Finsupp.mem_support_iff] using hv'
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(p,j),mem_fullBits.mpr ⟨hm,hv⟩,rfl⟩,hB⟩
  · intro hr
    obtain ⟨hr,hB⟩ := Finset.mem_filter.mp hr
    obtain ⟨⟨p,j⟩,hc,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hp,hv⟩ := mem_fullBits.mp hc
    exact Finset.mem_image.mpr ⟨(p,j),Finset.mem_filter.mpr ⟨mem_bitCoordinates_prime.mpr
      ⟨Nat.prime_of_mem_primeFactors hp,hB⟩,hv⟩,rfl⟩

theorem truncatedLog_power_filter (B n : ℕ) :
    truncatedLog B n = powerLog ((fullPowerBits n).filter (fun r => r ≤ B)) := by
  rw [← retained_power_filter]
  exact (powerLog_image (Finset.filter_subset _ _ : retainedBits B n ⊆ bitCoordinates B)).symm

theorem logRatio_sub_truncatedLog {n : ℕ} (hn : n ≠ 0) (B : ℕ) :
    Real.log ((sigmaInf n : ℝ)/n) - truncatedLog B n =
      powerLog ((fullPowerBits n).filter (fun r => B < r)) := by
  rw [log_fullPowerBits hn,truncatedLog_power_filter]
  unfold powerLog
  have h := Finset.sum_filter_add_sum_filter_not (fullPowerBits n) (fun r => r ≤ B)
    (fun r : ℕ => Real.log (1 + 1/(r:ℝ)))
  simp only [not_le] at h
  linarith

theorem truncatedLog_le_ratio (B n : ℕ) :
    truncatedLog B n ≤ Real.log ((sigmaInf n : ℝ)/n) := by
  by_cases hn : n = 0
  · subst n
    simp [truncatedLog,retainedBits]
  · apply sub_nonneg.mp
    rw [logRatio_sub_truncatedLog hn]
    apply Finset.sum_nonneg
    intro r _
    exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))

theorem omittedLog_interval {B N n : ℕ} (hn : 0 < n) (hN : n ≤ N) :
    powerLog ((fullPowerBits n).filter (fun r => B < r)) =
      ∑ j ∈ Finset.Ico B (B+N), if j+1 ∈ fullPowerBits n then
        Real.log (1 + 1/((j:ℝ)+1)) else 0 := by
  unfold powerLog
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun r _ => r-1)
  · intro r hr
    obtain ⟨hr,hB⟩ := Finset.mem_filter.mp hr
    have hbound := (Nat.le_of_dvd hn (fullPowerBits_dvd n r hr)).trans hN
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),by simpa [show r-1+1=r by omega] using hr⟩
  · intro a ha b hb he
    have := (Finset.mem_filter.mp ha).2
    have := (Finset.mem_filter.mp hb).2
    omega
  · intro j hj
    obtain ⟨hJ,ha⟩ := Finset.mem_filter.mp hj
    exact ⟨j+1,Finset.mem_filter.mpr ⟨ha,by have := (Finset.mem_Ico.mp hJ).1; omega⟩,by omega⟩
  · intro r hr
    have hB := (Finset.mem_filter.mp hr).2
    have he : ((r-1 : ℕ):ℝ)+1 = r := by exact_mod_cast (show r-1+1=r by omega)
    rw [he]

open Classical in
/-- Uniform bound for the actual difference between the registered infinitary-divisor
log ratio and its finite prime-power approximation. -/
theorem registered_empirical_tail (B N : ℕ) (hB : 0 < B) (η : ℝ) (hη : 0 < η) :
    (((Finset.Ioc 0 N).filter (fun n => η ≤ Real.log ((sigmaInf n : ℝ)/n) - truncatedLog B n)).card : ℝ)/N
      ≤ 1/((B:ℝ)*η) := by
  classical
  have h := empiricalTailCount B N N hB (fun n r => r ∈ fullPowerBits n) fullPowerBits_dvd η hη
  convert h using 3
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro n hn
  have hI := Finset.mem_Ioc.mp hn
  rw [logRatio_sub_truncatedLog (Nat.ne_of_gt hI.1),omittedLog_interval hI.1 hI.2]

end InfinitaryDensity

namespace InfinitaryDensity
open Filter Topology

noncomputable def proportion (P : ℕ → Prop) (N : ℕ) : ℝ := by
  classical exact (((Finset.Ioc 0 N).filter P).card : ℝ) / N

private lemma lower_frequency {x y : ℕ → ℝ} (h : ∀ n, y n ≤ x n) (t : ℝ) (N : ℕ) :
    proportion (fun n => t < y n) N ≤ proportion (fun n => t < x n) N := by
  classical
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : ((Finset.Ioc 0 N).filter fun n => t < y n) ⊆
      ((Finset.Ioc 0 N).filter fun n => t < x n) := by
    intro n hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1,
      (Finset.mem_filter.mp hn).2.trans_le (h n)⟩
  exact_mod_cast Finset.card_le_card hsub

private lemma upper_frequency (x y : ℕ → ℝ) (t η : ℝ) (N : ℕ) :
    proportion (fun n => t < x n) N ≤ proportion (fun n => t-η < y n) N +
      proportion (fun n => η ≤ x n-y n) N := by
  classical
  let I := Finset.Ioc 0 N
  let a := I.filter (fun n => t < x n)
  let b := I.filter (fun n => t-η < y n)
  let c := I.filter (fun n => η ≤ x n-y n)
  have sub : a ⊆ b ∪ c := by
    intro n hn
    obtain ⟨hin, hxn⟩ := Finset.mem_filter.mp hn
    by_cases h : t-η < y n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hin,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hin,by linarith⟩)
  change (a.card : ℝ) / N ≤ (b.card : ℝ) / N + (c.card : ℝ) / N
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Finset.card_le_card sub).trans (Finset.card_union_le b c)

/-- Existence of the strict-threshold density from exact finite laws, uniform control
of omitted weights and small concentration windows of the finite laws. -/
theorem density_from_truncations (x : ℕ → ℝ) (y : ℕ → ℕ → ℝ) (D : ℕ → ℝ → ℝ) (t : ℝ)
    (hy : ∀ B n, y B n ≤ x n)
    (hD : ∀ B z, Tendsto (proportion (fun n => z < y B n)) atTop (𝓝 (D B z)))
    (htail : ∀ B, 0 < B → ∀ η : ℝ, 0 < η → ∀ N,
      proportion (fun n => η ≤ x n-y B n) N ≤ 1 / ((B : ℝ)*η))
    (hwindow : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ᶠ B : ℕ in atTop, D B (t-η) ≤ D B t + ε) :
    ∃ d : ℝ, Tendsto (proportion (fun n => t < x n)) atTop (𝓝 d) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let a := ε/5
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨η,hη,hw⟩ := hwindow a ha
  obtain ⟨B₀,hB₀⟩ := eventually_atTop.mp hw
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(a*η))
  let B := max B₀ m
  have hbig : 1/(a*η) < (B : ℝ) := hm.trans_le (by exact_mod_cast le_max_right B₀ m)
  have hB' : (0 : ℝ) < B := lt_trans (by positivity) hbig
  have hB : 0 < B := by exact_mod_cast hB'
  have herr : 1 / ((B : ℝ)*η) ≤ a := by
    apply (div_le_iff₀ (mul_pos hB' hη)).mpr
    have := (div_lt_iff₀ (mul_pos ha hη)).mp hbig
    nlinarith only [this]
  have hclose := hB₀ B (le_max_left _ _)
  obtain ⟨Nl,hNl⟩ := Metric.tendsto_atTop.mp (hD B t) a ha
  obtain ⟨Nu,hNu⟩ := Metric.tendsto_atTop.mp (hD B (t-η)) a ha
  have bracket (N) (hN : max Nl Nu ≤ N) :
      D B t - a < proportion (fun n => t < x n) N ∧
      proportion (fun n => t < x n) N < D B t + 3*a := by
    have hl := hNl N ((le_max_left _ _).trans hN)
    have hu := hNu N ((le_max_right _ _).trans hN)
    rw [Real.dist_eq, abs_lt] at hl hu
    have l := lower_frequency (hy B) t N
    have u := upper_frequency x (y B) t η N
    have hbad := (htail B hB η hη N).trans herr
    constructor <;> linarith
  refine ⟨max Nl Nu, ?_⟩
  intro i hi j hj
  have h₁ := bracket i hi
  have h₂ := bracket j hj
  rw [Real.dist_eq, abs_lt]
  dsimp [a] at h₁ h₂
  constructor <;> linarith

/-- The same windows identify the density as the limit of the finite threshold masses.
Consequently a uniform numerical enclosure for those masses bounds the registered limit. -/
theorem finite_laws_approach_density (x : ℕ → ℝ) (y : ℕ → ℕ → ℝ) (D : ℕ → ℝ → ℝ) (t d : ℝ)
    (hd : Tendsto (proportion (fun n => t < x n)) atTop (𝓝 d))
    (hy : ∀ B n, y B n ≤ x n)
    (hD : ∀ B z, Tendsto (proportion (fun n => z < y B n)) atTop (𝓝 (D B z)))
    (htail : ∀ B, 0 < B → ∀ η : ℝ, 0 < η → ∀ N,
      proportion (fun n => η ≤ x n-y B n) N ≤ 1 / ((B : ℝ)*η))
    (hwindow : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ᶠ B : ℕ in atTop, D B (t-η) ≤ D B t + ε) :
    Tendsto (fun B => D B t) atTop (𝓝 d) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η,hη,hw⟩ := hwindow (ε/3) (by positivity)
  obtain ⟨k,hk⟩ := exists_nat_gt (1/((ε/3)*η))
  filter_upwards [hw, eventually_ge_atTop k] with B hw hB
  have hbig : 1/((ε/3)*η) < (B : ℝ) := hk.trans_le (by exact_mod_cast hB)
  have hpos : (0 : ℝ) < B := lt_trans (by positivity) hbig
  have hsmall : 1/((B : ℝ)*η) ≤ ε/3 := by
    apply (div_le_iff₀ (mul_pos hpos hη)).mpr
    have := (div_lt_iff₀ (show 0 < ε/3*η by positivity)).mp hbig
    nlinarith only [this]
  have lower : D B t ≤ d := le_of_tendsto_of_tendsto' (hD B t) hd (lower_frequency (hy B) t)
  have upper : d ≤ D B (t-η) + 1/((B : ℝ)*η) := by
    apply le_of_tendsto_of_tendsto' hd ((hD B (t-η)).add_const _)
    intro N
    apply (upper_frequency x (y B) t η N).trans
    exact add_le_add_right (htail B (by exact_mod_cast hpos) η hη N) _
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr lower)]
  linarith

end InfinitaryDensity

namespace InfinitaryDensity
open Filter Topology

/-- For every positive threshold on the logarithmic scale the natural density exists.
The finite Bernoulli probabilities converge to that same density. -/
theorem threshold_density (t : ℝ) : ∃ d : ℝ,
    Tendsto (proportion (fun n => t < Real.log ((sigmaInf n : ℝ)/n))) atTop (𝓝 d) ∧
    Tendsto (fun B => modelTail B t) atTop (𝓝 d) := by
  let x := fun n : ℕ => Real.log ((sigmaInf n : ℝ)/n)
  have laws (B : ℕ) (z : ℝ) :
      Tendsto (proportion (fun n => z < truncatedLog B n)) atTop (𝓝 (modelTail B z)) := by
    rw [modelTail_eq]
    exact truncatedLog_power_threshold_density B z
  have tail (B : ℕ) (hB : 0 < B) (η : ℝ) (hη : 0 < η) (N : ℕ) :
      proportion (fun n => η ≤ x n - truncatedLog B n) N ≤ 1 / ((B : ℝ)*η) :=
    registered_empirical_tail B N hB η hη
  obtain ⟨d,hd⟩ := density_from_truncations x truncatedLog modelTail t
    truncatedLog_le_ratio laws tail (modelTail_windows t)
  exact ⟨d,hd,finite_laws_approach_density x truncatedLog modelTail t d hd
    truncatedLog_le_ratio laws tail (modelTail_windows t)⟩

end InfinitaryDensity

namespace InfinitaryDensity

open Filter Topology
open OMA.S_oeis_a307820

/-- The local divisor sum unfolds to the definition in the exact registered statement. -/
theorem sigmaInf_registered (n : ℕ) : sigmaInf n = isigma n := rfl

theorem log_ratio_gt_iff_abundant (n : ℕ) :
    Real.log 2 < Real.log ((sigmaInf n : ℝ)/n) ↔ 2*n < isigma n := by
  by_cases hn : n=0
  · subst n
    have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
    simp [isigma,hp.not_gt]
  · have hpos : 0 < (sigmaInf n : ℝ)/n := by
      rw [sigmaInf_ratio_eq_prod hn]
      exact Finset.prod_pos (fun p hp => Finset.prod_pos (fun j hj => by positivity))
    rw [Real.log_lt_log_iff (by norm_num) hpos,lt_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn),
      sigmaInf_registered]
    exact_mod_cast Iff.rfl

private theorem below_count_comparison (N : ℕ) (dl du : DecidablePred (fun k => 2*k < isigma k)) :
    let lower := (@Finset.filter ℕ (fun k => 2*k < isigma k) dl (Finset.range N)).card
    let upper := (@Finset.filter ℕ (fun k => 2*k < isigma k) du (Finset.Ioc 0 N)).card
    lower ≤ upper ∧ upper ≤ lower+1 := by
  classical
  have he : du = dl := Subsingleton.elim _ _
  subst du
  let P := fun k => 2*k < isigma k
  let A := @Finset.filter ℕ P dl (Finset.range N)
  let C := @Finset.filter ℕ P dl (Finset.Ioc 0 N)
  change A.card ≤ C.card ∧ C.card ≤ A.card+1
  constructor
  · apply Finset.card_le_card
    intro k hk
    obtain ⟨hk,hp⟩ := Finset.mem_filter.mp hk
    have hpos : 0 < k := by
      by_contra! hz
      have z := Nat.eq_zero_of_le_zero hz
      subst k
      simp [P,isigma] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpos,(Finset.mem_range.mp hk).le⟩,hp⟩
  · apply le_trans _ (Finset.card_insert_le N A)
    apply Finset.card_le_card
    intro k hk
    obtain ⟨hk,hp⟩ := Finset.mem_filter.mp hk
    by_cases he : k=N
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (lt_of_le_of_ne (Finset.mem_Ioc.mp hk).2 he),hp⟩))

/-- Passage from the natural density measured on 1 through N to the original
power-of-ten count, with the strict upper endpoint from the registered problem. -/
theorem registered_count_tendsto {d : ℝ}
    (h : Tendsto (proportion (fun n => Real.log 2 < Real.log ((sigmaInf n : ℝ)/n))) atTop (𝓝 d)) :
    Tendsto (fun j : ℕ => (a j : ℝ)/(10:ℝ)^j) atTop (𝓝 d) := by
  classical
  have hpow : Tendsto (fun j : ℕ => (10:ℕ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have he : (fun n : ℕ => Real.log 2 < Real.log ((sigmaInf n : ℝ)/n)) = (fun n => 2*n < isigma n) :=
    funext (fun n => propext (log_ratio_gt_iff_abundant n))
  rw [he] at h
  have hc := h.comp hpow
  have hrec : Tendsto (fun j : ℕ => 1/(10:ℝ)^j) atTop (𝓝 0) :=
    by simpa [one_div,Function.comp_def] using (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<10)))
  simp only [proportion,Function.comp_def,Nat.cast_pow,Nat.cast_ofNat] at hc
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hc.sub hrec) hc
  · intro j
    dsimp only [a]
    rw [← one_div ((10:ℝ)^j), ← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sub_le_iff_le_add.mpr
    norm_cast
    apply (below_count_comparison (10^j) _ _).2
  · intro j
    dsimp only [a]
    apply div_le_div_of_nonneg_right _ (by positivity)
    norm_cast
    apply (below_count_comparison (10^j) _ _).1

end InfinitaryDensity

namespace InfinitaryDensity
open Filter Topology

noncomputable def modelSurvival (B : ℕ) (z : ℝ) : ℝ :=
  blockMean (primePowerBits B) (fun r => Real.log (1+1/(r:ℝ))) (fun v => if z ≤ v then 1 else 0)

private lemma blockMean_mono (s : Finset ℕ) (g : ℕ → ℝ) (f h : ℝ → ℝ)
    (H : ∀ x, f x ≤ h x) :
    blockMean s g f ≤ blockMean s g h := by
  apply Finset.sum_le_sum
  intro a ha
  apply mul_le_mul_of_nonneg_left (H _)
  apply Finset.prod_nonneg
  intro p hp
  split <;> positivity

private lemma survival_bounds (B : ℕ) (t η : ℝ) (hη : 0 < η) :
    modelTail B t ≤ modelSurvival B t ∧ modelSurvival B t ≤ modelTail B (t-η) := by
  unfold modelTail modelSurvival
  constructor <;> apply blockMean_mono <;> intro x <;> split_ifs <;> grind

/-- The original OEIS count below powers of ten has a limit. Either strict or non-strict
survival in the finite Bernoulli model converges to that same real number. -/
theorem registered_density_exists : ∃ d : ℝ,
    Tendsto (fun j : ℕ => (OMA.S_oeis_a307820.a j : ℝ) / (10:ℝ)^j) atTop (𝓝 d) ∧
    Tendsto (fun B => modelSurvival B (Real.log 2)) atTop (𝓝 d) := by
  let t := Real.log 2
  obtain ⟨d, hd, hfinite⟩ := threshold_density t
  refine ⟨d, registered_count_tendsto hd, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨η,hη,hw⟩ := modelTail_windows t (ε/3) (by positivity)
  filter_upwards [hw, Metric.tendsto_nhds.mp hfinite (ε/3) (by positivity)] with B hw hB
  obtain ⟨h₁,h₂⟩ := survival_bounds B t η hη
  change dist (modelSurvival B t) d < ε
  rw [Real.dist_eq, abs_lt] at hB ⊢
  constructor <;> linarith

/-- To certify the conjectured digits it suffices to enclose the non-strict finite models
for all sufficiently large cutoffs; the original count itself uses strict abundance. -/
theorem registered_of_model_bounds (lo hi : ℝ) (hlo : (125:ℝ)/1000 ≤ lo)
    (hhi : hi < (126:ℝ)/1000)
    (h : ∀ᶠ B : ℕ in atTop, lo ≤ modelSurvival B (Real.log 2) ∧
        modelSurvival B (Real.log 2) ≤ hi) :
    ∃ d : ℝ, (125:ℝ)/1000 ≤ d ∧ d < (126:ℝ)/1000 ∧
      Tendsto (fun j : ℕ => (OMA.S_oeis_a307820.a j : ℝ) / (10:ℝ)^j) atTop (𝓝 d) := by
  obtain ⟨d, hd, hm⟩ := registered_density_exists
  exact ⟨d, hlo.trans (ge_of_tendsto hm (h.mono fun _ hv => hv.1)),
    lt_of_le_of_lt (le_of_tendsto hm (h.mono fun _ hv => hv.2)) hhi, hd⟩

end InfinitaryDensity

namespace InfinitaryDensity

noncomputable def rawMoment (s : Finset ℕ) (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  blockMean s g (fun v => v^k)

noncomputable def bitMomentSum (s : Finset ℕ) (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ s, (1/((r:ℝ)+1)) * (g r)^k

private theorem one_mass (s : Finset ℕ) (g : ℕ → ℝ) : blockMean s g (fun _ => 1) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [blockMean,configMass]
  | @insert r s hr ih =>
    rw [blockMean_insert _ hr]
    simp only [ih]
    field_simp

private theorem shifted_moments (s : Finset ℕ) (g : ℕ → ℝ) (z : ℝ) :
    blockMean s g (fun v => z+v) = z + rawMoment s g 1 ∧
    blockMean s g (fun v => (z+v)^2) = z^2 + 2*z*rawMoment s g 1 + rawMoment s g 2 ∧
    blockMean s g (fun v => (z+v)^3) =
      z^3+3*z^2*rawMoment s g 1+3*z*rawMoment s g 2+rawMoment s g 3 := by
  have norm : (∑ t ∈ s.powerset, configMass s t) = 1 := by simpa [blockMean] using one_mass s g
  unfold blockMean rawMoment
  simp only [blockMean]
  constructor
  · conv_rhs => rw [← mul_one z, ← norm]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros; ring
  constructor
  · conv_rhs => rw [← mul_one (z^2), ← norm]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros; ring
  · conv_rhs => rw [← mul_one (z^3), ← norm]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros; ring

private theorem moment_update (s : Finset ℕ) (g : ℕ → ℝ) (p : ℕ) (hp : p ∉ s) :
    let μ := rawMoment s g
    let ν := rawMoment (insert p s) g
    let a := g p
    let q := 1/((p:ℝ)+1)
    ν 1 = μ 1 + q*a ∧
    ν 2 = μ 2 + q*(2*a*μ 1 + a^2) ∧
    ν 3 = μ 3 + q*(3*a*μ 2 + 3*a^2*μ 1 + a^3) := by
  dsimp only
  obtain ⟨h1,h2,h3⟩ := shifted_moments s g (g p)
  have hcompl : (p:ℝ)/(p+1) = 1-1/((p:ℝ)+1) := by field_simp; ring
  constructor
  · rw [rawMoment, blockMean_insert _ hp, hcompl]
    simp_rw [pow_one]
    rw [h1]
    rw [show blockMean s g (fun v => v) = rawMoment s g 1 by simp [rawMoment]]
    ring
  constructor
  · rw [rawMoment, blockMean_insert _ hp, hcompl, h2]
    change (1-1/((p:ℝ)+1))*rawMoment s g 2 + _ = _
    ring
  · rw [rawMoment, blockMean_insert _ hp, hcompl, h3]
    change (1-1/((p:ℝ)+1))*rawMoment s g 3 + _ = _
    ring

/-- First three raw moments of a finite weighted sum of independent Bernoulli bits. -/
theorem bernoulli_moments (s : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ r ∈ s, 0 ≤ g r) :
    rawMoment s g 1 = bitMomentSum s g 1 ∧
    rawMoment s g 2 ≤ (bitMomentSum s g 1)^2 + bitMomentSum s g 2 ∧
    rawMoment s g 3 ≤ (bitMomentSum s g 1)^3 +
      3*bitMomentSum s g 1*bitMomentSum s g 2 + bitMomentSum s g 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [blockMean, rawMoment, bitMomentSum, configMass]
  | @insert p s hp ih =>
    obtain ⟨h1,h2,h3⟩ := ih (fun r hr => hg r (Finset.mem_insert_of_mem hr))
    obtain ⟨u1,u2,u3⟩ := moment_update s g p hp
    have pos := hg p (Finset.mem_insert_self _ _)
    have prob : 0 ≤ 1/((p:ℝ)+1) := by positivity
    have hM : 0 ≤ bitMomentSum s g 1 := Finset.sum_nonneg (fun r hr =>
      mul_nonneg (by positivity) (pow_nonneg (hg r (Finset.mem_insert_of_mem hr)) _))
    have addM (j : ℕ) : bitMomentSum (insert p s) g j =
        1/((p:ℝ)+1)*(g p)^j + bitMomentSum s g j := Finset.sum_insert hp
    rw [u1,u2,u3,h1,addM,addM,addM,pow_one]
    constructor
    · ring
    constructor
    · nlinarith only [h2, sq_nonneg (1/((p:ℝ)+1)*g p)]
    · have extra := mul_le_mul_of_nonneg_left h2
          (mul_nonneg prob (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) pos))
      have a := mul_nonneg prob pos
      have m := mul_nonneg hM (sq_nonneg (1/((p:ℝ)+1)*g p))
      have b := mul_nonneg a (mul_nonneg prob (sq_nonneg (g p)))
      nlinarith only [extra,h3,m,b,pow_nonneg a 3]

end InfinitaryDensity

namespace InfinitaryDensity

/-- A Bernoulli outcome at a given logarithmic threshold dominates the corresponding
indicator after scaling by the moment of the rational majorant. -/
theorem log_tail_markov (s : Finset ℕ) (i : ℝ) (hi : 0 < i) (j : ℕ) :
    blockMean s (fun r => Real.log (1+1/(r:ℝ)))
        (fun x => if i * Real.log (1801/1800) ≤ x then 1 else 0) ≤
    rawMoment s (fun r => 1801/(r:ℝ)) j / i^j := by
  classical
  let u := Real.log (1801/1800)
  have hu : 0 < u := Real.log_pos (by norm_num)
  have hlow : 1 ≤ 1801*u := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<1801/1800 by norm_num)
    norm_num at h
    dsimp [u]; linarith
  have bound (t : Finset ℕ) :
      (∑ r ∈ t, Real.log (1+1/(r:ℝ))) ≤ (∑ r ∈ t, 1801/(r:ℝ))*u := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro r _
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<1+1/(r:ℝ) by positivity)
    have h' := mul_le_mul_of_nonneg_left hlow (show 0 ≤ (r:ℝ)⁻¹ by positivity)
    simp only [div_eq_mul_inv] at h ⊢
    linarith
  apply (le_div_iff₀ (pow_pos hi j)).mpr
  unfold rawMoment blockMean
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro t _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left
  · dsimp only
    split
    · next hh =>
        rw [one_mul]
        exact pow_le_pow_left₀ hi.le ((mul_le_mul_iff_left₀ hu).mp (hh.trans (bound t))) _
    · simp; positivity
  · exact Finset.prod_nonneg (fun p _ => by split <;> positivity)

theorem compact_tail_bounds (s : Finset ℕ) (i : ℝ) (hi : 0 < i)
    (h1 : bitMomentSum s (fun r => 1801/(r:ℝ)) 1 ≤ 636/1000)
    (h2 : bitMomentSum s (fun r => 1801/(r:ℝ)) 2 ≤ 821/1000)
    (h3 : bitMomentSum s (fun r => 1801/(r:ℝ)) 3 ≤ 1375/1000) :
    let prob := blockMean s (fun r => Real.log (1+1/(r:ℝ)))
        (fun x => if i * Real.log (1801/1800) ≤ x then 1 else 0)
    prob ≤ 64/(100*i^1) ∧ prob ≤ 123/(100*i^2) ∧ prob ≤ 320/(100*i^3) := by
  dsimp only
  let g := fun r : ℕ => (1801:ℝ)/r
  obtain ⟨a,b,c⟩ := bernoulli_moments s g (fun _ _ => by dsimp [g]; positivity)
  have hpos (k) : 0 ≤ bitMomentSum s g k :=
    Finset.sum_nonneg (fun r _ => by dsimp [g]; positivity)
  have b' : rawMoment s g 2 ≤ 123/100 := calc
    _ ≤ _ := b
    _ ≤ (636/1000:ℝ)^2 + 821/1000 := by gcongr <;> apply hpos
    _ ≤ _ := by norm_num
  have c' : rawMoment s g 3 ≤ 320/100 := calc
    _ ≤ _ := c
    _ ≤ (636/1000:ℝ)^3 + 3*(636/1000)*(821/1000) + 1375/1000 := by
      gcongr <;> first | apply hpos | positivity
    _ ≤ _ := by norm_num
  have bound (k : ℕ) (v : ℝ) (h : rawMoment s g k ≤ v/100) := calc
    _ ≤ _ := log_tail_markov s i hi k
    _ ≤ (v/100) / i^k := div_le_div_of_nonneg_right h (pow_nonneg hi.le _)
    _ = v/(100*i^k) := div_div _ _ _
  exact ⟨bound 1 64 (by rw [a]; exact le_trans h1 (by norm_num)), bound 2 123 b', bound 3 320 c'⟩

end InfinitaryDensity

namespace A307820Compact


def q := 1000000000
def top := 396
abbrev Bounds := Nat × Nat
abbrev Row := List Bounds

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

def mix (r : Nat) (absent present : Bounds) : Bounds :=
  ((r * absent.1 + present.1) / (r + 1), ceilDiv (r * absent.2 + present.2) (r + 1))

def initial : Row := (q, q) :: ((List.range top).map fun k =>
  let i := k+1
  (0, min q (min (ceilDiv (q*64) (100*i))
          (min (ceilDiv (q*123) (100*i^2)) (ceilDiv (q*320) (100*i^3))))))

def search (num den : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if lo+1 >= hi then lo else
    let mid := (lo+hi)/2
    let (a, b) := (1801^mid, 1800^mid)
    if den*a <= num*b then search num den fuel mid hi
    else search num den fuel lo mid

def indices (num den : Nat) : Nat × Nat :=
  let lo := search num den 10 0 (top+1)
  let (a, b) := (1801^lo, 1800^lo)
  (lo, if den*a == num*b then lo else lo+1)

def stepList (r : Nat) : Row → Row → Row → Row
  | a::as, l::ls, u::us => mix r a (l.1,u.2) :: stepList r as ls us
  | _, _, _ => []

def mediumStep (old : Row) (r low high : Nat) : Row :=
  stepList r old (List.replicate low (q,q) ++ old) (List.replicate high (q,q) ++ old)

def prefixBounds (survival : Row) : List Nat → Nat → Nat → Bounds
  | [], num, den =>
    if num >= 2*den then (q,q) else
    let (low, high) := indices (2*den) num
    ((survival[high]?.getD (0,0)).1, survival[low]!.2)
  | r::rs, num, den =>
    if num >= 2*den then (q,q) else
    mix r (prefixBounds survival rs num den) (prefixBounds survival rs (num*(r+1)) (den*r))

-- Trial division using only the squares up to the candidate.
def trial (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel+1, d => if d*d > n then true else if n % d == 0 then false else trial n fuel (d+1)

def isPrime (n : Nat) : Bool := 2 <= n && trial n 91 2

def factorTest (n : Nat) : Nat → Bool
  | 0 => isPrime n
  | fuel+1 => isPrime n || (let s := Nat.sqrt n; s*s == n && factorTest s fuel)

def factors (limit : Nat) : List Nat := ((List.range (limit-1)).map (·+2)).filter (factorTest · 3)


def wheelMoment (j : Nat) : Nat :=
  let weight := 1000000 * 1801^j
  let residueBound := fun a => ceilDiv weight (a^(j+1)) + ceilDiv weight (210*j*a^j)
  let firstTerm := ceilDiv weight ((2*j+1)*27^(2*j+1))
  (List.range 210).foldl (fun m i =>
    let a := 751+i
    if Nat.gcd a 210 == 1 then m + residueBound a else m) firstTerm

def mediumFactors : List Nat := (factors 750).filter (16 < ·)
def update (row : Row) (r : Nat) : Row :=
  let (l,u) := indices (r+1) r
  mediumStep row r l u

def result : Bounds :=
  let grid := mediumFactors.foldl update initial
  prefixBounds grid (factors 16) 1 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wheelMoments : [wheelMoment 1, wheelMoment 2, wheelMoment 3] =
    [635994, 820389, 1374030] := by decide +kernel


def unpackBlock : Nat → Nat → Row
  | 0, _ => []
  | n+1, x => (x % 1073741824, (x >>> 30) % 1073741824) :: unpackBlock n (x >>> 60)
def unpackRow (blocks : List Nat) : Row := (blocks.flatMap (unpackBlock 16)).take 397
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prefixStep (s : Row) (r : Nat) (rs : List Nat) (n d : Nat) (a b v : Bounds)
    (h : n < 2*d) (ha : prefixBounds s rs n d = a)
    (hb : prefixBounds s rs (n*(r+1)) (d*r) = b) (hv : mix r a b = v) :
    prefixBounds s (r::rs) n d = v := by
  rw [prefixBounds, if_neg (Nat.not_le_of_lt h), ha, hb, hv]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallExact : factors 16 = [2,3,4,5,7,9,11,13,16] := by decide +kernel
def remaining136 : List Nat := []
def remaining135 : List Nat := 743 :: remaining136
def remaining134 : List Nat := 739 :: remaining135
def remaining133 : List Nat := 733 :: remaining134
def remaining132 : List Nat := 727 :: remaining133
def remaining131 : List Nat := 719 :: remaining132
def remaining130 : List Nat := 709 :: remaining131
def remaining129 : List Nat := 701 :: remaining130
def remaining128 : List Nat := 691 :: remaining129
def remaining127 : List Nat := 683 :: remaining128
def remaining126 : List Nat := 677 :: remaining127
def remaining125 : List Nat := 673 :: remaining126
def remaining124 : List Nat := 661 :: remaining125
def remaining123 : List Nat := 659 :: remaining124
def remaining122 : List Nat := 653 :: remaining123
def remaining121 : List Nat := 647 :: remaining122
def remaining120 : List Nat := 643 :: remaining121
def remaining119 : List Nat := 641 :: remaining120
def remaining118 : List Nat := 631 :: remaining119
def remaining117 : List Nat := 625 :: remaining118
def remaining116 : List Nat := 619 :: remaining117
def remaining115 : List Nat := 617 :: remaining116
def remaining114 : List Nat := 613 :: remaining115
def remaining113 : List Nat := 607 :: remaining114
def remaining112 : List Nat := 601 :: remaining113
def remaining111 : List Nat := 599 :: remaining112
def remaining110 : List Nat := 593 :: remaining111
def remaining109 : List Nat := 587 :: remaining110
def remaining108 : List Nat := 577 :: remaining109
def remaining107 : List Nat := 571 :: remaining108
def remaining106 : List Nat := 569 :: remaining107
def remaining105 : List Nat := 563 :: remaining106
def remaining104 : List Nat := 557 :: remaining105
def remaining103 : List Nat := 547 :: remaining104
def remaining102 : List Nat := 541 :: remaining103
def remaining101 : List Nat := 529 :: remaining102
def remaining100 : List Nat := 523 :: remaining101
def remaining99 : List Nat := 521 :: remaining100
def remaining98 : List Nat := 509 :: remaining99
def remaining97 : List Nat := 503 :: remaining98
def remaining96 : List Nat := 499 :: remaining97
def remaining95 : List Nat := 491 :: remaining96
def remaining94 : List Nat := 487 :: remaining95
def remaining93 : List Nat := 479 :: remaining94
def remaining92 : List Nat := 467 :: remaining93
def remaining91 : List Nat := 463 :: remaining92
def remaining90 : List Nat := 461 :: remaining91
def remaining89 : List Nat := 457 :: remaining90
def remaining88 : List Nat := 449 :: remaining89
def remaining87 : List Nat := 443 :: remaining88
def remaining86 : List Nat := 439 :: remaining87
def remaining85 : List Nat := 433 :: remaining86
def remaining84 : List Nat := 431 :: remaining85
def remaining83 : List Nat := 421 :: remaining84
def remaining82 : List Nat := 419 :: remaining83
def remaining81 : List Nat := 409 :: remaining82
def remaining80 : List Nat := 401 :: remaining81
def remaining79 : List Nat := 397 :: remaining80
def remaining78 : List Nat := 389 :: remaining79
def remaining77 : List Nat := 383 :: remaining78
def remaining76 : List Nat := 379 :: remaining77
def remaining75 : List Nat := 373 :: remaining76
def remaining74 : List Nat := 367 :: remaining75
def remaining73 : List Nat := 361 :: remaining74
def remaining72 : List Nat := 359 :: remaining73
def remaining71 : List Nat := 353 :: remaining72
def remaining70 : List Nat := 349 :: remaining71
def remaining69 : List Nat := 347 :: remaining70
def remaining68 : List Nat := 337 :: remaining69
def remaining67 : List Nat := 331 :: remaining68
def remaining66 : List Nat := 317 :: remaining67
def remaining65 : List Nat := 313 :: remaining66
def remaining64 : List Nat := 311 :: remaining65
def remaining63 : List Nat := 307 :: remaining64
def remaining62 : List Nat := 293 :: remaining63
def remaining61 : List Nat := 289 :: remaining62
def remaining60 : List Nat := 283 :: remaining61
def remaining59 : List Nat := 281 :: remaining60
def remaining58 : List Nat := 277 :: remaining59
def remaining57 : List Nat := 271 :: remaining58
def remaining56 : List Nat := 269 :: remaining57
def remaining55 : List Nat := 263 :: remaining56
def remaining54 : List Nat := 257 :: remaining55
def remaining53 : List Nat := 256 :: remaining54
def remaining52 : List Nat := 251 :: remaining53
def remaining51 : List Nat := 241 :: remaining52
def remaining50 : List Nat := 239 :: remaining51
def remaining49 : List Nat := 233 :: remaining50
def remaining48 : List Nat := 229 :: remaining49
def remaining47 : List Nat := 227 :: remaining48
def remaining46 : List Nat := 223 :: remaining47
def remaining45 : List Nat := 211 :: remaining46
def remaining44 : List Nat := 199 :: remaining45
def remaining43 : List Nat := 197 :: remaining44
def remaining42 : List Nat := 193 :: remaining43
def remaining41 : List Nat := 191 :: remaining42
def remaining40 : List Nat := 181 :: remaining41
def remaining39 : List Nat := 179 :: remaining40
def remaining38 : List Nat := 173 :: remaining39
def remaining37 : List Nat := 169 :: remaining38
def remaining36 : List Nat := 167 :: remaining37
def remaining35 : List Nat := 163 :: remaining36
def remaining34 : List Nat := 157 :: remaining35
def remaining33 : List Nat := 151 :: remaining34
def remaining32 : List Nat := 149 :: remaining33
def remaining31 : List Nat := 139 :: remaining32
def remaining30 : List Nat := 137 :: remaining31
def remaining29 : List Nat := 131 :: remaining30
def remaining28 : List Nat := 127 :: remaining29
def remaining27 : List Nat := 121 :: remaining28
def remaining26 : List Nat := 113 :: remaining27
def remaining25 : List Nat := 109 :: remaining26
def remaining24 : List Nat := 107 :: remaining25
def remaining23 : List Nat := 103 :: remaining24
def remaining22 : List Nat := 101 :: remaining23
def remaining21 : List Nat := 97 :: remaining22
def remaining20 : List Nat := 89 :: remaining21
def remaining19 : List Nat := 83 :: remaining20
def remaining18 : List Nat := 81 :: remaining19
def remaining17 : List Nat := 79 :: remaining18
def remaining16 : List Nat := 73 :: remaining17
def remaining15 : List Nat := 71 :: remaining16
def remaining14 : List Nat := 67 :: remaining15
def remaining13 : List Nat := 61 :: remaining14
def remaining12 : List Nat := 59 :: remaining13
def remaining11 : List Nat := 53 :: remaining12
def remaining10 : List Nat := 49 :: remaining11
def remaining9 : List Nat := 47 :: remaining10
def remaining8 : List Nat := 43 :: remaining9
def remaining7 : List Nat := 41 :: remaining8
def remaining6 : List Nat := 37 :: remaining7
def remaining5 : List Nat := 31 :: remaining6
def remaining4 : List Nat := 29 :: remaining5
def remaining3 : List Nat := 25 :: remaining4
def remaining2 : List Nat := 23 :: remaining3
def remaining1 : List Nat := 19 :: remaining2
def remaining0 : List Nat := 17 :: remaining1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mediumExact : mediumFactors = remaining0 := by decide +kernel
def row0 : Row := unpackRow [8605429655495004484332512944480973905837463124450900524932055885672648880547344840107747950827179983363251425266110638130190048329180363556901930397317510080540817794668311579808756919760000317681972299412595832074335212127795580357391881917461174040682598825437110344627632919623158272,974901862940314134785873444531392215465800059969836813890517196277423990777415140774823475356137201082376946257494868380714780940620099117826209385527479920526390957809678135567615748216642922344145470824053335335325714239429223038573019102484356816710678689906774470172278982541574144,279741425495008725610136359975624032877908833387439638335457205629843363427911156833478498931650342472041958726202816425455016783691163560320703901837570025582773432995863374139209983924560381672141413764848074640825675142471974850690605306841755052522773654987179437521735976291926016,116155043912955735199020391807857804289392631520899098746594472179229207618602112156304844067540017304748118574954547576903312445097571989249293377653657777056337385135463390681015639757094987332225386012961339158755499669934407293627886699625605806461025553882255331039918696123334656,58912516802546935237551944486201433576359126810188804000680332455403009028481869197816534305785866875253586373434832662290460051429569445184866493645220312570143951120295915938059418945317715713039734123390601683557883240644844943634191986047675892273402674704220276799234556202844160,33880823482345972768522312594009162020685405270185524378435344530109482236462748210671487863392202211129591511069525312903495365678839562595295761500552100053310558563841291176433649400189751936134550695624628248472856039608835293568622568172442297988684789596739435101472444437757952,21237912389148024719539739513516742126275495677714323351831242279041951621934108795977133827650654820964516923160049885697757505535796317146653106628326843534156547525226589960636296006491390893007699313927747938266259286668876099911666843628354495082892211382446731277414115007528960,14185836352238616511334363994488445714615161469218526057944477499701578067974401270011984426116936356313583779860671480955150079634262802618415786771146960069639112939156899984375547838977697883245343003694379691319758741849597839379278394558900241105186428443870717795296779719147520,9938253874409011567418543889818816571992601566041981954858475384429441137170776590279664615620003726146982509246762402550737440680553751146635870299372039610915491295490150704582927786961353549208830915566332726492429767243304295960813111232522190950783912140488101967934204221063168,7233596655620075086043447546335950466283737604996911941726904997451119716600090612064857820103336663793908504118445413405852006161831506885896675956702437675784559812337039128415145084636626064171798882825997825352393738898121249352261713992182309699300998652704835888152667838480384,5427466499448939650497000540454978245271165258294813619534723273546111568471174763192441196668171685791999772409293700761461573074246925231956294388317290681421489465792625907023063033336862318696032826910583102552353377883875096548047203903525790987350524784877864610059050756866048,4174974230345338192684550429757942768952722087943312937135016645519436566557672605528665347279776418028082909791444384159896886452851166591139474683468110753993662109163831340818415667841216724491512754865634237724466442074441646011966100089212971021877465722013200578802003161907200,3276447167727537146871645496088610318987255180800138729153742435477411941204728113724684025497742018304698985179870991911133414082636786979689349053351629910205255583405840033614246233466186881712844441504150908086445597087732082684367610987281034850561934314507614836658897862787072,2622972940369136386270422741826556715108893454319867565141658817010205269312152989135739151668596610092138051739263919253420821583750890973215384993914618632485867800275639226186389952183725351144430727185458688604993307137021296052945767021473668358987925065558588283066658783756288,2132867269850335815823441777113156870876000289480344592088063965032007789501596912073505444118539530693122014832097099971732819566171224179197067046854339905117766786759750011664044558328138642756341509975252982026515404718016669087614047931201751371018713075175324996992052867629056,1751673970557935372148579406087619772191809593544985508108523955507415500397449306026738712037495959979998125136482442319688623951641755687358763802379990370988641849517320023283053010730051721177479703454373604682795667863636713954221655284039361662781202661910469495738499631939584,1461240980620868367436050159530453646320553482185540612753022699602463638439005579973791100549751412254085730220220621869299450817458522601727333842611674619789043839716129729208258794553635074246578431610820963943687759961397924740408622320369304011404408677857967606897521945739264,1234340207232534770002664641477543703562191145685444069590105301883950255678612375677314591931224201217586387481087142179901421890872449446329043585333430792622604488352784339295312835689304268252365397289905045894297270301400677502542059704428072253324252992913944198130210877472768,1052819588521867892062253988608240323232809456450894092526078733677372160691865367678423679208123300423078804791766761625998638866661924313792328999761199094029805697372399062750657466071528925562819629858342038824555998661166196014101801994473794799689404314194222932134079842222080,898527062617801045812904933669332449958638860363905237186849282243727490127635400896565138592201917239061594238899014105347818802849859244666593181317845992770564424972267098928127883844613792998345265316821613650582182207527742318390560879995549965879118823024452893669327787524096,780538660455867575143765807338004535393808709336977297798722119117554965863762018595579964829872394199315235317996217440587457222101241591939527886795078826508632103629966464161588129626237390710069919971097908569071905018452493859465055299130090725312242910617959580620742782353408,671626289229467448387391617582703224555446807294803979329118878908011295317292663126711390328284562281942124423082246947382837140356856409743590203342464447059960776936733639732446915290740685364811686357542942267507685396440233837045916341304275862868700032374395304539927036821504,589942010809667353314206823791516703403469621410658555725810224621206725264463714371437780655989289116539838156281872376923279068186990556708147629745643059481313483120521217288300322855689125408100516718473260088122962659775437488275179456652849456223330045027561025822357364670464,517333763325400602138042562643795351274448164428546153213231659240668056763649612356445526248496873500531739070533471325607874033719986338384113601907095126795313427134681732354576083725941291752162719578855960113680327862498903391338958781149534583052067677960786307589335546855424,307964099119708498755530786596153568510640428584543004437456924338041724361648142117084672609894554726454917752395122465683249425657926534424588413510715232193469325177853890359994991838778602745381527949075511612227694721236992]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem initialExact : initial = row0 := by decide +kernel
def row4 : Row := unpackRow [1579380300489484314677682060705884702254675145850240907580821250176449254226297409706659037023479544577391461887668760787880369028038876472775749913058166298167661804371086910155420975358514761496224217518995604677288991712555517297019930516415683962464728760784398950633641628988507605504,1573071633070473507133611377465612583050678584993399293937039924810709301409004226676870731216686975631647702502840225421336715086792835431461246299376901089889434182538750127774482046417528257535766079236939884173608979424632394187296954834900879075201518711624034657020756795615339565654,1572496893411480858131273652420853438895421934794265228356568634089585002796673494952969561440746747734394694456654313900738786560906309312982855759191313042450147533553151545200516551469884570594596412047867296582976253839787260992743463989950396707221024924726968080689085469517340168790,1572361642398479540240510978989484242261690360332764153446556101504704811264218014761653722217709446678168100357722594651909161296749675395176519094812980028048448933450923243546975111219235151120671755151269533229651986931596144078828183070094637886563783625383737585837814613318051254870,1048111062541820138832836506224271965576893906814208477037035035925531286816164819630994580702798367476334033244283615427546401417847236325665558477234095356651277436915673244930990139590555754922623746711573970243714300290183331387393443932453224042987847889145523144435177298077729116758,672648341586210735483717032643689434049381875061024986214073158487796034914209041397876841083541863429020482276745737310427170708785283199088010697995526130089750017618588905810337396558672845780173964856294671957780993613294095472415627736971778167888875909949436251037823111933688427601,112565927581508065510782707065138838498493985629084106829585249438888994766451169918603202151762414937658344005059202734288726050209099813025349213664603454294521470193310826758847017061997481541457735929853540732959660150574563844639831842977309386384129084704765924764666826646487972733,109691239999172847363701712566390509832640246138758846483234697616934616477770268521075452260498045709071731704307960154388574296310339738137812402497402935416004861081710635468196472648689507903946747654179743976011332224711833147015364366188412095953359899900327775250826982042715563364,109577962057066455698509813360173900856566458500346966016507142979144959567848693738897872733147666597260854457219807645970991598478671228595427664899695258684192823860630573863652841341900613491499342262395097751999869184114240822109964506407060182195803073987441102760837992977347913060,96534434946220282468583404671086210546955369538213030660593476237578533099948603920665141225911157638388160937081280074871666687412130841054045256289257502687615816643280392542343112733180032158769860410940719871051729798892125001383930670364258161996133600096357375591536324510278493540,57648915514285799090974038905787158830529000453848071649753115421912897240786688209830775225736677182479925189822277413794941048498574281593452386901488370417487704273771613485110917335518935409957875996898298122442683624424917448890105345600014839518292490329557846733758984952666535108,26740501221484722116036271288237110830978569926096278233574327219095150537403754309321059275667586048261069892117103804387180929444451594541034876790715711949628895090603923445330557879957892226980046545220071320327527042005976068791112851101579148571207619460081323501046199563928279151,3502376809004122936952485303463803902274588120321052292450956886061205170673184321208491214432579108810738155834533301632703662117787157431303305387464575859502287786082975867671497005145210747991154639491270700377020015435270512269656548952569651011643333299959337253620019441605334193,3444144994521741002493032063184590784398706154556350047966787166808046225938483519123409107349950021762256000774113673789953293829295452752612555518472837748401986911233218230914134460008077904328029028415855162463377781527920490341470758564310521341191064073572230286071455892046726670,3439198557022199406344670952416426822097257913749088466558868515188421118753106277792321499835952833140559180745153159626467884157770692176094867145657529501676315977880038685530576686167692864193359763004858005340567975221172034460837284917389250539119506654086404323514456888349935118,2022221378559005186773073316224227235179905178222313092363832644537735424425821096530952573010652089141049439976519824293380358170469152946949244940608128822514701086646787547827810664072470347858147980918441865240208659965296604211433394858519271615724898504809440169438786029068000881,1099769896589004903418336630054476160901704080882571146997940769450358943905815345129246576684752040632273813508773851289051213939787925722385884714381494216745880538498198639024744278804616760328254508110228983191566342713868891849202034837301264335991163808274688516495401772155884558,43937065796539941135172439428425955079673254035765485125829107894532894883814609290219003210969335628286374064574878900717273311067628812997022132249094532736115001543961733258665718726268286633729277763923965253863836470801570722376903635291359431051161179646607595166093526108737891,42149087702239872387160250822944649523644571454681159891251019831711503093247383744666821261376045814867332534527460642673799798050598818055699434887163648765706967258242482420257519627933266126462409230454379999655936124727416141501814724572964835064090911612629267598799845449535843,41740666310140871911770710248089874765839658815305253829613354562700987248629534839437789182894861952236149372663852985408045897966268490443352022222375041460222825136166969931113740750900969876446211255886266999071837006029983500361888281601716478765257116866329643026667139250524515,41504689505817004970432431995427218936703170466472128980054520081693410776372213173340764392168998073584669445491252711582079522568499550676690690563174103764099356378907775364927751273591182130322469412922565703825650316089851239891429838560277695282551198371971288831169484296294755,1297872423781268177470741217172537103520089921514320896533984429600479438761915376703430233235723733352139089853798632889354310423296186994952540837321458134948023199659976491789472912548207221553606832782647644052220028438179888535671205938765541301437256109926497561240129945735523,798690722326934262945679074591215590781234357013500683732053754845486820933879159159594955278734816584550332355221735563260619730294851223517106876024881030576874552298258712214917369401292773212815017559190081605701246339761405864174942083789345334688881266589041745027899087388672,680702320165000792284412150226168393571574489417568029649113586102111484620056243385232541862104132792890496317362575614532665568307961107142199340677131341709687804578037709982753245385700813555760132951715997127207738990573063906747602179338726557503828270950658904975057707073536,396799896942701334935010821191197867118193770940955407153434265973281947995287423693162979793390995806268290924652312315358262489971958331702912610806806883597741739173749697531263612372405187580556021208474503770513600531136512]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition0 : [17,19,23,25].foldl update row0 = row4 := by decide +kernel
def row8 : Row := unpackRow [2403226096469151517908365558368010161536734664019415667210387133738089741638505085540450635233219155181014360729119128030136638142588218447086113942306892607852059341310319064363015080443938459731696463338617354997304744839908755703399507849472104466268380037947330263887976569376616401408,2397610710749182360371360698675611782781088201922420479263312479633507277393169921618548753167127405161560343338051219849419726397450273030325055145563413859483531710801972142020268914274497894704209876216849467458632189034408182495342572303476530821821095692842139047841360710958128673632,2253500701788374688085272592488503754711493467035556379923778512775230826793658767797072759008460732949939923716559400847975789371611723100567442418223093063947568516769289185522936051044655188898068070416688681137468662290023785208032626262718875977566502806484065976794967885743434609504,1760988430323431578025085778278812675004644931104196586775350931433894322536361423253726165150128602787712664419537752812094793618549514759209576562941717524229890003471966615796247550542062931485717945822935489150452305314965536734171288001832115923431623094993585380302094368910030393867,1141404619292804836409546135096977716274174340673885858210872330025348563648608751369354567639811126543202480111861726315567665272151856613556706902813564092675192287874310780263897531116923889338669631484102992135753578747462758628304694793753544172615307270941802740947658920536530936987,803940426331003802993499288535928676310949184637568821276727323321147016017282704669339921638274776085673469630917539625506645295868690978295948079029186922974372326704775177255249078073766921545411331567212318026611681249901286243924345010817378248467126117546774826077458782564456432156,287790403953116163598503324951730292845495741554264634982357000354638793492394101394772909372482131681552698795746655804755496530857150481512994394041070213799082167583841753965581336232474584836745717950195320152491238284352141585231278088319649317344607655383137261737630534364312836598,247727768702526562283023432001124797854730161859872049633276095878095345194454017907357624516255870727285593043105802897184111791299087685577278401610626724271026817157571478875710840103732471345691718370127360665539855941473201491777909846787399182547427139029017228470174695936935331936,193869475651745572646306167357468629841670214721934591612494150199285569268284432520292289044914323635552981467975932060275110879393497845708299035657806717669502815836488835209174100512847986289941181356721205931854179211099527071521966055529309591670166645380266537823036461147610471148,132303517621222771000214692496590493281005202599546103959283720953515699206913567477569315909236652097540755666603541069559574549286957766327517972455197837553016132637220447615776555460416365791564279957013522786684686217478639896170229973577760192827554915998603622994445908377230533894,69833786566467136815894584050135753338366923652865657517177554805434105273226012720228138102092694406450536710675444846802580412004388597887190508912237039826473452347094792025585417712178161944747035579441753418599495845159552104542769605710965331456951496933515437252999465357653026876,40291487373882430643665984720614198934169977837043413520061393928117718661606072082530800753420439392515173720107076310021923095114985884022328352469591512693505313321683914941719074721114896375302980037614290085099375786202313331352100219051387150715047507852513686308418484129757314402,16573222772006014939773101786582802883568016771476712802193090269751732726434060848223458083633508708846040159733666860124408043889090801143440813712653575835001730123039710318564370553417652903318973690309678724926456448020504769432935146046161813528913593892635044590731015191139618741,12283173540960421585066341315036959694199063208285918707155847060161219173311529824475975407168412131367392430860196377131666970053452859731495547319339260421678139965586189660706675177813031232154260453504762537954369321284214127916257196638771897979684239415713850003615289788973234971,7506748888177874624922793568840791837578963827375346628555936767726280155582340844681372100785646611191593696763056449577272217879532152279946645073948012385110302184883670193327798409372077594277584948804858759818691293439746243579291558316782761889388824810276045151476175575526218024,3861651493500984235161566522225885636403577010329130599215538382406850411953482448308852644908047190071106139696136768107902038071851788170355392267775463250117720844270328585299103802509668319265677305426331080492146915923722924381185010386594222615753881650611335253729985803217074780,1770288910720774054222676655671842767450786882740209297413985529843489425295038429433141170818367731498110468021273629061215716428150383351368965037541487741276717004471592679844353439314430683238116299785378324667987443626500763537948885520272173180523805216082905133277189683617752744,625892169846780550165514920718463937459440966940105103581302433515869632728930317724306957139341146086059633212913933654920535932929873999432497299903096298154012504371491405556154329320614579233473966720309869420137600589057099726523676206068572516640388533305878455152415458723972185,416671504552479420971978773847216177557870159171136934434366537295526817110882536850829374772212033742666859067534375538674562631056710837645341780524907430539843685365847581582171104231862792000489296623103011172983458303232351801486898544908094192525699372315675422686889730566578405,218578053187263802237607575968009376668648632122978289703277555298824186360452879311069746172010786421789577302193598747650990119727579095260346534748228788574863234698565381588051118673711193995159354033791606877358445312851175408433066060311978153414798899902376858309440493427134882,95906418951306713362739311154187375821593204465043895487607465500422610256758994098668643822057254312467088136137480931260679427724188790175500534573128417331903205543307767242103978023260736964393965581719119472615747821165666889477908700720793149083168418237276736338456766834560279,21519269365105699651661943383163406830703537867265757442940932267774580587661537211039746958138506969969999626096121000261913572730985749293051763084230791002710489175309968710673173317116038378441219862647473306559140197141866331246685768631271522015686103115355570180945400901409193,14930070900118383921083679155984414272268444187745027931340578616465194547725300286000124203406644071573514021268077637882670946659546085622100299644713209147150594938418195932860339765611079107776313608373110197011241224196459255365247054001727417736195005391917973233143513884919766,8486088930082696267751191335198445022613350644661569945363138139827242486541112660874849350613997501230593024054523601855210147201985441909237957795522469461852373977329848135761858775243595154318152113271738947535863993899554492096129690226173347446456992487582396719331173671634217,2499247113829811239872014056104234160343059436964688223647363454892588387772215960520763224389005437159595310835715844406502645764088790610322666117418518887106377641316317392882602160470539690089413049270316174822393195148608026]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition4 : [29,31,37,41].foldl update row4 = row8 := by decide +kernel
def row12 : Row := unpackRow [2934325167824517676220567015440115180531244700432609312940247860956549442464988795894530707267113829646974896588555219787631103956038147026064748052554750081295242243565347053026137960702936668534288857473951172704526681247148656155784576269890349007924719503593823896611334914045510339072,2929156722171937922670522445945042922853084138274022432016707432704073940304671865127131409937019347444737866636923945261153642213277289359591515155376145488747255839871840221387139250229029268727970607871877114789582425949340080240331614104442870450236401322924421653300629381456634540293,2286105507956769615432893589917159166599352990172583025121755380461931897047935834006828533369458635881791593386297258961136682570741934177782738501063711516090243579646918896043749351017107547219369496979355679550546716469658546510486687741269169343061966052621926682361086665115150545157,1828102820215717307747983520541712219346992426893515109013918410060076474437136776870168325971338975122477502169627898569420893797825032347020779826451710761804318978106870063895358645569762109386979187792310510547992057008358077095362249053331870230504407336116133666015670140704458091391,1247013642093189193966992385231665032666622371874914330914430923077078746330502624924140384785858171580042402683356950707013378905090892671905243411406327464420055115403302101510904714409249320377585071984287002802956124505301443768628988995553083721245803665392952661462995853486136232939,901442012206733608954568610044099202775626842939083947826436584628194302285972395236493999408745819263728948582319435557558923415195603049372520146611123293489483192941736782234751857615349051323646850833367100099732555777275435035084431881597257225896533278447835354583480863398122500792,382453288704213986138385065774316187744137414488603127862006152955559743498434748153814709997966793134128330945853282180719574610986597404811237202121302478110773274715221488347493527035383647524325368792766892484796972778733425116565158200510313167299537795245849830257056118853197356765,314358297216174338876870988025748290385666684342672836983626114703404465332266561971199640885097707178718217781217355136000442019832215147331349127671672237327817743613394095177508659358588784960054476688977756335054551877641798732941222967620357671848793078411392362888589812376765605104,217131624314540589795314022123331446897565936684097651703830760502115024446012489130636186505921387572637697141631985369900272123390046333868307316076241367605443683794790726468648419285936557788523873091399912579243440442899885983266056278507567740433928799329409224474642344915602733376,144796184109282207433487459062489597482829767993486315878224239437011297456207977326889243563916409297631712656104963206759653674061101325705324931606518060219068279846801987673286600384202375344935317380822090366163002075152465455380230634324996525413298336556006566555739030767379722117,82823583573323409487383760619554326734386623528384876118263621060199012193299437735717887879565258006056759685719697389267580922907815893219692472501817228833702554684832504725981389906013993364536751634047613766259076784386603870159500369964092114091016841930611675219773310375544266632,49756526078941448991862721051102288039242751928127830474276494677297814694225132830694534429214334553177943441760517099974191653606362732937673172536839634511870526104987774750071695224960049217409649400741326192780598660607092633453846993471798616448687389976835366798515609830858090249,23162974873908927956995777959347544364848385308222566316585514946417269465198222891638412408463719486807285306279787069030701094925855840853236845595337809331749503548726315995184300093922830682866734255247982601312899714168450930673191597498183123141956701126116466497702241344070607167,15172046962117617243440957377108423441967861802557732142512323806896674225675811346789911872075786331511029557879570216509038800268419341167466319274296038239898176063187238636867939609014242527081633294647154425133509627711100429921008585690808763140022889717299722181772372216052285152,8867064405772906374683463889041431065859882290374279570376883318240175155236154326569644193081013544971200558923575653194909148514857467455871248165364257497636100565545235418887746834550400689561155780056490161042764958462144558741894693401894036100034998163631500826484342991804011838,4747381353242456924133355176206640300645980351231382190431905343939606725940390838638018139298732515090307536691265945652150684463630086661091719994556403155011944853484427130865656835406557465976381197179805089538722979767622627832009173568322817328194922957573463351498269822385047355,2405266187577225295210337321707845872730837021350854886341833451321581296197545910062994992379925218434438120006130638235512455292232945630626622483157497035831021646013684053753950714149340305387899452326636130324262898860328221193595848663311299577982761864796906508675535919038975893,991302251628505806711469735493758448777669275127242046510884152692615840572492067041212182718603813884747975246425532617103002714010469758643149698513467169816364804125610189508398202082938271908644459252833783040822421569346033967553666575231500843446319044345924634873184935502558020,604145999691651578724050331906348670249165843663344610701090632919303247748243082742474747145309997553977633232806678497453516171535862015522068896312492155400916175301449899007689018820913547469703027804666314926331531082940177684892719514255816258506932248624173210772330936478556104,272662121574429729999859912434210607491446364530027199545785290630489170600064010190481988952818326181631708482105733250215809264542225031698239820460532671654485020568043710655448412860769439585953384876439454012326568965190847185377715255472418148507852113976495161093838965735213341,134688299170039653666510769019338769288210486873476771710314850002533749642678081168909348027723996317577499295344262059928839072684760280801374762310784507709699930952143989747688504366219173068140808009728902926336426121506600899179209510404475904123013542870862568022546843764285419,46378518113887527270529659177535843281119128547277381841390228191778306207408006130112514530394364122784051449726156146847119061199049026836733972898370198773517663388068785053408918929844996878865892991516548512108245014059667325167047473074716236705666564590505104114688158037190515,26765215247010446749296714619390327177657043247500448393344635362521610007400001718703674582905317725824714705275346425428279281176485765477485176468606756201158906134810684090850033189625956257801649934388631060620943026339053225650422584207745151623957254048749347279627159932505905,12071121151258193332199610975388301081287257401548054478247860675330634857943724452459320722260175308607399888158106656228981344940757388298640956570433280489096085715008214889684255873505110833123794471351050200554462769204462409327636207817832529595784557428128600398356645444323355,3624500553720823409643959874402354160865587055672921746972153229355595220060535489802078427387627586571706716674569031907369110249156359686570628152113212712656511323069729257815234127303410811917278445980809622274551356946645724]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition8 : [43,47,49,53].foldl update row8 = row12 := by decide +kernel
def row16 : Row := unpackRow [3302790359664813928803060744316618785915346854749662031020449853518486551774814048750104703057793486187409153414862168437452939201354127538445417820837779364163193332867452461208256602735186668313414166118755659696328915412799216650858356376571352308633532943237134671746815012277346552320,3102584189649117906054459021609770432860120791327607911864136563145036504519357688345186910957296714355187656461566587920879772700781552632874512483944813523639840903179593198202467675297336911512415659746267461073266087937852637122086491024633141604085506243733877829284938511034037534705,2333343335615368882829692701362238838991212564757555255413382380462344032039947923437281876558774238787063546188655834508141819004884160624345322814016032352621357498521088947046149072449089505409838854258363704246634204356901020821743905993147680529256725710741597230074680802253726136889,1892344546466849618097712018730605362534057650426182467883824165078502544267973825080364747997392419157711390321925064127258359198705113998522884854696080776792323653133559997672163962887130806278191769784547306712496877261013673623436716301361351044996739541637863987786113581713737026463,1305159170803277724507901700829688862326003967497865284861988527159543114434367460502070780790149486974649711351767664735271879764487123969187672899098992006877849620169586478909551413685083586615569018391354420013310667302176382434366316260367263817830045358826825905478921085272347787034,951666480295538737029827057980273845481268308320529538514645742793095004334175297768043674136027385087208726567429525460617211751737556560310152718168360410703933925191242310592921951684084655804056455973528934649503666274711665506266665758749374581923015126166807240384363218331969365315,430916552983174553612348580212319604919713128991138183259088042488044714387112308069774699684598025437205166572351539483815955780496334707590438685558442562304747026535918226189191613612455688734159919182420416385328669482670706805730568054133471313546110499657573621258415294176903226507,345098814022285163499023396528223587175380855033678900213722527255998217345535947617373785841511538811941555917860873322733692791435194496594499641674387854065756491640891570390121202674739721317352337986055028036897319292240199725268346031788313478342656421065879249028757845955887164141,227015748749219279458962008045545094568043325955696444507062556292401804030015359813822179858515286830260765247405975409118300984403665384197639359997954764851137631406476437278392711643420657021772184514992030274619018266237842488684435176290443853142883033980242803448234319307528028614,154612056790188695087786203761005139247571752402076588604472753002595307954404629072799673718947858105449871964659100413390689616293583662538334877927645999199509132614086972413034914497350873206223209299040401339999652170532500403751629623553686405580178589838923691474722737363298844364,90186450144017274097039561400329627531564137946567255176623571186944252319007227091586261018672554395943265579344627864054444404204075441114208293259425600733716362423722183623027184919144213662000406740923292529350268482609621556660953926342238978784680705593598722588023303452796585465,55215377497465189108716568090007008613545530193549356080259928150686681492101357276691794851663591716848013969092490965852991154658598730368146707814251131720567761968804918525742772947924692838564245466965591999030771746666022428293706316228222970714261137763818793816376672944713209125,26259671251381822766443239646543971604167499552108811087424072892739453867392354724904632886104100959765926847833338245847569280958468553145463412252344316742641766763798836067775046428241138209740654098075605882367838510947122479554552161544994972321194543559533220617357401033595611951,17169418167533173608987856574259019855989092877881890469652373434720407481910032129880086400448015475377382091498843074967182691043357798453706153112321311108648350693120657007877175830954807985428704176371037879789310283825463617726616092110779858770561664172243875793368633287528250482,9662188248614961232058251936676732352885568746657801566601954043460437236225974068445610051982655861595627047543317908179138692250062937551049081674501908857578394295272734148690011244659067776654792341310257738693235327090957964240732715018171533703281547923312002566951877499908758509,5313571391541793468026479784897727330954338840667418454677081185775012490985858110042905695575983049393814262569719795804861464677621138031029145693579526634767776919764260966839921034293677346173383065875823747406775608818334403244305083089978517123762178878674149054210171759516974907,2728817614673924649611298001154388044075753424656824663650376318087409007041899309840776613350810784546363351919978932848552352041366025661465475407563248487509533667333299430559518381690559055245366170540002424897099788914450008476729042253000905247275914351464535755084516980290920794,1186609361478178755471558848002722059618405589717351724200024497175063802611212879661974829764118984618529944127588067495779507390052595251650951104717619700284253116071194084276045542918849880614059261340892784253039861841727429281063868436307583886027282492671275620552612696561987444,688480479188108163309793353313517086309642050413669008530653272509922122358963808842092910910851346419252404579780751754671982825457558821961080895532616086646345406112993600207458907587648784825476657145071180850823370320003048985274810010078450914626166945053669640358104916711023582,314248495352893332429642416937914023379275506714051818388881460720184514687999847833489560442128948726975665288826970978040511259240026324508950354452527195084225000822456221701717755953627671781394326350313301169263782377150722294368352220345977165453172557089629374335737869275028794,159756296632206797657168646992933972234720847855407822464948637757690727111725868098699717499734132963520913181874537070507706498434198729476363469283875137516627307288035373085130909233283051927866024012917107580949677470463241845045524260223650502902844762242577882266773307965599279,59311862206447316759559074276855882429855144124042261562055930588482673984795239658085419427126125166936891670915151966974006950792910421186980881207125926918404106893799868960886007039091367963056941667285192605673894927472436739039783268989223443594570669468798155597318103813336920,32110997471234711629288816444054898815390928734784861546907139225226247298219170683721390178737855489209252355800823105602415461082207000663839552549307154656837698269682955505807594155311757223157931463132703770856895159135872714140760491571468232530584416817483246227790529281659693,14086000020425820364565265125119490319166604802328206030805850757948268570532541488224084751621467425349793354819070630160142384730473893099776236803771947100152402706235005571171639676045197409939955835498827844667004219582338332869942749951998354944803496881537645091539877923654028,4524703305528835752475934584104811693333031784680156894620239674767835084518352136184023849671929989945478397354279173938517662649714585365669220807198909883571265887560672478246419260019897073046445574833839218465494896077702023]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition12 : [59,61,67,71].foldl update row12 = row16 := by decide +kernel
def row20 : Row := unpackRow [3586719493326251093070433039958194730294541721722514272350718131299360636032001784132929606607653859588862567975998591754958281230778974604596770367557181115150928485987310279239886870163383488203162891555762989390842522302203775907095096978942758620966897363448764364938072419948075600384,3119772867161985316700278420151205858243332495751902380214799727934630352765879372100858399340903426593672458723298014167494274110489373991209128071159287656703276588068879342449404662002554240434408243405576227891811813411500385531306544391841935726671238434753015017644350776700156857523,2384711728484182474775702062257967037407976869658157304677758921755042034831454247860708741504324930198972692618778535998721873580660100741610692528248462782673650551404838242647127135612932400760510232070449560015950403853281281340603266339446617584351870851989995884232190429386301801100,1931458500511750517894543249447831037565787072175355935050021921727550034493971159258993909534761255313052061931760628427805907357229744498892386627747304377738193666691194743714055116366592455625160977268592646289168695067065139420022045009925981562010725738443736500760128309469889798369,1347876163917160475796276463334489449024571931222921079344593952396381399305265991983422725067963364346750687567202984156412973833178882440109749783859414483310676905882829186309142610197499120023309963495313993327808944959386857191303183571920473075749015183680568193258895161218985156284,986956067177812685494030808984731831419530809594179939781095209775005206654080549836905068719102477881360364461370938692286553775910183606260514905250589122663800872857740100694524197799829808946256836634672062727764400423592870067347439415619540423114873886228846020649440037713638409057,469098425877026515289797330558272034884274930180334491209969788792613998875369259722416544324758860269900499754925875421882629885442417714196342302719629124383353484825486302591283632701611809997957586933279862477983364733930761648261483146062119760571568538842361058224420831158569875468,363050041486805117693899313258190075827685630381749765388236503394117074959088241647118713798260760044854997751150232992862445773493397148020869492619014918198891527463014321164572937427782160136279574680864385617969285842481974794234658590051932528023422037891182699447561793826313923971,235405767893382161712997766726490601046574419635815310102766083793730948690247998076252454324410991667905562401759459736886533364200386699007128628072680767762679120551640996377738082760703829093409046323854790873383327232225845731021503307597671928273177419585771382534191404187186919869,161050874497532940715884863564817878276689054061811832563449338798117120435661441633974414546111442697596945682701494593697280286397918807418095899945706563518960172940514783607048040555639539776966957011273045675695090128440335332334454527326795730074435070510720320076268007402508987757,94987579752621888096797673912797635049353971616980637953064344504982767425250953694727979796478926403058110229940579404080272438739725092210934897757159523356980346501218806974711061557201797175441093437893962692789409880557238348777463490116845842061916182371444342225434819813354744562,58385272064275618681151863796527165778951406189904970335427383457611070438920390647244208030613996797681726557754079415327599486681616925826026025798400370873701662228232747490246659134026132869941640042379740165722765770590712984830145188733987064155097685627632025570273498333891293089,28085478244208419486369146718633880014332532563626295837873117511436413215839800451329180400295324645419430961975940065023668259837751676603673520883025034622864852036336032315100226793233419834305749969307171049684208783559411717827817260534921573963736018178437342515282054938818706072,18004512850562859779223743807090139921322122579068006357264367465754622391277050327128990741045470573000826840580395816490646491235688006380175143586144626385096399225302011009760899565634845238940225251084235941257896081670071639161510424158346251114924544884473306218589687953433844956,10210580190284389915227478830775740770114978144344002066091005314272095960682089939061501229420948749765229149176501724069487554915891205741898999221414980608001315211709019209043946455008721811204748678305013302760952627088693469627146133580022410829432346865909873416417391857005804476,5689264616361796354531492631883857422804900857663423423413989347916145304092143712598911757854123856951878540388917271431172611833810168834335303313735853175666068003503787063211247611206705818774085931305079999691116585043645856871348108141481963185859407377052582452657925663537030140,2930695770964945466037241097450404082347621501752059879774564351048523727364531513007441488363092322677272372713449699548200915375361173002938509104272387180963146348842419166320387957235059238199193241552387820513240317172716874692328724054569100460735226713406668056749615354491643409,1321388420962670728211602497605583656474383992943016852044119952637599569593634255348692524145936332446069880122619414548932765313448302117119310754164364183210499138585690482572298141569299901047035702945978135417151659198729797152270808808996144613947470611053737141958037105153345536,731827602969231708780904316356573923723218068810595614276186019093946070406975552996164711435460298778510542485763399818783528106364232013749365896835168584867676210975037680951844641818363868886072692283239844234279807706814903725481427797618015558539351664864639053702708761653792202,345152380709778183732434028966073483367311724803235450436852309996171004174845577839726869650493009200806480467995398141997365904812693886161368622054530776709738633910753152275038198386967928858376970742780546535703970982234681376830748002117900360475524791269042240218366024460856415,175457830161143940672638984498146476333245427086843358860697866478702521397352760834598604281059916292450136887650616300718081703373943759187835322945939718490410865394908282273125707038728118534556644616393481892193039909371696392385944440645200055922395171897849680797600322456418217,68424197271343847843742438749792328132482270871192738917415705436577513675156822241578706316497889439638564515460630091827560935212374811324523480364612232583330281312939970073185034037082527018954687823899532920395206914806825766530979321778749586432694114260802287613697485548041178,35904778404012002728043398897885853541026532324495776757312226577575249906271956221829643690975405701710276275123072923687508205891417758028168995269528128688186429371364478553561737781373384395225693112059288513539787624264226025598596770353660275447226057075971374669035793675195801,15647077342377239152167146955372084158267418856333362487957315896794758723818956561984864998069314917720418966923893101386668017741435317734133622490736442597072826192388394173678079324352562468478184171421047839860340893438971873330935369568497962993328563378558233157407717579557458,5140631504093676233530560814093717335543758117193912678997174340236882292965329880531657918103386890220604996892775244952470263199822120981557322090713028578989284124746811625621894700319161931213033501899372121039302355429884927]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition16 : [73,79,81,83].foldl update row16 = row20 := by decide +kernel
def row24 : Row := unpackRow [3806934907912911708992312815516016383035965966096706256901225339530623266602721632041353942508627707230419673501315590342797076204945753169982774706131206533473067586594552800313951164802166397205104858430078167056972281705289165645774326575214319572823940812227529844820518753415733103104,3142106556020429364676567587309388939296150589337801455968113275261016118589523848140748573197374911091234629201519655958989250599835313231479575420529942083812740982475951769909884265518919830099767434283431266347215821143163031083960767281933788059700132137158875528241106859290426597776,2419589917034016260571398597792007172340079379549719656545573790956936025565053308366297343092141075942261941950194386210977479168196871966122949631507077675944642966295582401801969266819647036864167018172174525557792107554818154052828850391430269813175377094078409935090044738042431805073,1956165880041716589859717070291847862639183893676493543183589990767905157804163472608858578175778621205098114697680835366418565036659185791359247641941830293492005192199647656961565793669614822815405144571891335083666212172079405849456109914770125184373357056191378701003181767380380935323,1377605383973201924120210755235709851906538552109202479537937613631321602683475850766416766394871706292336163107479810256472247433574305178165773439609421812716395499575900357245093260343973674003329836059190333468954809499447308814894197402729149426050603072218364340723126550534448778615,1009280289727156213993357865883470945388796475512696259669051912992862279933995834313086463532711189604254212113794027105432454058006091843831349924823512763910269611426347976024502666947365447442844705952236212158816371717380282259497259314063826969475243708827283097310678577859427973381,498901933241564362231300672819078427554564157064440952231401758190126512983125602556769858869356534402157313602158047413809206095193166809398523857306901058006586170305846059867195636778195560136586226498786688000463990038114050529538123595587861141853943445928804429795136696302022734253,369030837293171942255015870105610474593283002042802920331176273119311720638247514694005182970943510983262674461177883152895996638797972763334484404616922190414235543697417567131672889716435696826201417623615981950585189065943706858677358466103652509038479215357764627821552940970920781418,241464790010374766081385242798175069702735023042634451543142157698778358091392258457294676561140186652537872701101427080261752960254892859034577849226479094039720311414106346531223093662108125339020693757036413872200084774678894485435699762176971484677771707685456679709595610696676920247,165028699186684514154147649053347043461821982223010766613682511723115550967317734941875595582722921547465719911717816001319447473835086637632275045288850133231453142976949234396144019862542207412990368143456230046929462701973511366725811651406801523121349643828378003488698273195080432422,98089649140867372711035962925444525973256876265520506258270303307722960740695259715573880112029082087004855601289155732661819990040389690718368472943806103426235898832768034613383986469613550422285325155447747413680825108565184568804682068186995025932050839695574278808628329907689703882,60410216251555984790553795720903708569803745050748869564776257213118626547294762885468786586776599159021178424135769273324094991533175952824498858439645450307093265713262535476497483499636913700073078585733815531955136590958396374040992383732447027595371032704455617025375297465448507176,29447863097077656026820672940894374106816497807821780417240647752838582828202297376629796768032424003770065548908893514690829623185735361327439487750941750000632431424479568783851746431805749662481851404905101925288748544361965921009979098166113993099136246307805163304945413526900261832,18531857476428901036842171545144147656026155192754366630244807847659996474051424284091402870580239315395536151418011767859810326486509761208969782514342445579685206774641621006927800463250413731994635716198922461030361644106831572133282536951260506346346827493832700596676391657693415061,10596819763087761589381694771592040983517767013491266548043729548909490580387144471057791173774943005116289545688598028124542581397717164093436276130284132449652275285200124174091539248394469384327620471406329588296892683505715243627715912867437424042532441513925435897210846332449292224,5925432017505293544417673157919746798118895096135289827739778098221458683035816401894699343303652832594125766897821280786072072845388145615220842496556537411274441720070163734562711541079421685828277405246992018340898069908564482935108565253195193181714622093007276875187132811340248473,3074868522503680741392967681741146697631041960101893559047787056012176435181296659751083993294391605335970547248517850767489764458817768651994822661632797209230519888925057990896379117927526392876766628418747700837250735884865954642668048410451054547333018008404305048118918277314868423,1410705641460697132658350868955365729613418501409339486153539232135742945653699054265080425103589972976770395384545411184056522007037638589777990607551650141524488594459268091482832323927349297072643143814396313437921024422648521865460586562313919632868576120086740671167731651552952366,762767792452293074658883111204415389994184224997931919063633959760450438212162073305052277197301997999290500997265628000592754750459828939133564014958177381159891136871736354533823692990168487205068549426378394068648967783549441213720929155989962200102685896665726254718724795919360974,365528070173177603291589016374409408472132129003479848380949122737110631387046220184393712537931987640580536293766069485333866687891260484818141857515934050681184678114442097113621425626269164052105787658889855258966972192185628088412331005074698642525714104900711750224288608262616888,185405160073698649345271973903534101656839377474997957994447502720402636697692218682019226290977844182129414063768283891523486092276242111480574044563301815428697233725327196298665681007286538725300785082261844280331379238797403279084568972742093561850890982414696199549613192255667562,74123944702180703823277495228071080900300106649820402169734325766955830390963824483009356213413885164713877886054524225240642018214193367185439799848334957704144716829523056345762598889660933258415187782595780620408996626427647361127965982032942331318473633460418231754149230498821887,37756288716086448195443519373033422895004664974641093132587187136069221530501571723695105051563216453297645593231517174048390306856621923517753039091428631736652043282086764106613228892325888517385751364720903122169930303803872890129976174227201652787759497539612715924275661297948412,16699896931558418619110327777906079878016101691068529967730177808810459878538166414824035787648415453399726681640572016026534060114479726822295255699765274543948002825173882731978648664461937933847907346603160887746372426574535709226762080163327785540172864072463730126947691643538141,5525586628186359686193817555904136882584084348471563890144040696354367104239892706047165434242182855107583177190040154220884982108457014823070842787710097821760486788255807559642006944473266677794297691505356790097947690350412875]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition20 : [89,97,101,103].foldl update row20 = row24 := by decide +kernel
def row28 : Row := unpackRow [3990584563940394280149304381192435396453202677150449511152749775047630664556593480403850497195043377997987494603593066160911954712650229937912577976318952709377847595424348783140692870090447929039854096366345408383596654705293966391025657394271667047033778649261797875151515833138065099264,3167726303564611151119785549100309479888548985039613856312642329827468960603419498108144959949019692647576712409442983825437461551838969145654333305954027864019644887343174430042428334055051439527666350788950389030693457166932880076142076430324310905027059357576598914783784512132195448905,2445291884334627606433514643782119490947542900282943411567564036657518739629188593216785057411840441554562757200422765801643256120253845691251579864847397432885607367055519331809055611254598829048976449026125194876754879069387993112506536399258013701129037321237252987508528855623941431780,1973108733252894850231693456760340851827180902528444101364574764894495406875212516942199327546151206956948326493201962358246398246224368294566172472144223633658132448360679416958281019205775257330456979256843435619917277736115647797735820963220046920559188480455273409451572312744628228235,1398805158897748087534093784490449712138166386358289741511411430441799407892694601232678242671308207139321601138689811611506444640521418456756781573519567903815084309634559669464803370138629083888000082415287124037635932287902302038085620314816331252517387330794724316070774959550001750948,1023458592986425325884916871474420402206053879086744044720277848343693632225644112670132782235300501920224371902626105236932571688804167354525629501809878211509430565298942504462535317684990211375618130569461167360134463679684973488098210270760504222960533434254900886669048842346185995999,518190604632462022452271343736782719360297106637328474135679924160021239460822043271330316068739223001251301361031051973302103649893954606627361851976131990231585310211632295570371729943048145284439612707637194188073200468110163090368886607080958744430054255206295744815930536672495627111,373854611599170322312317757398456493106118994146705761282723754322298398307020652470750100250137160882887636370741070033443276458152050412149147990558291201741565448854818889192442288050174181958614342386026921009778093783142694473220797967945086030743430015486330887454239471175027323370,246069332788430618229355866301848945042088086120944959248590702652511875188095929226136957388310547382496197501616841256105526089815973081949812394674107091784143550312337704581845197784454718806997810013595230279071803057279749947990669756699654958027392577380348259798412546003374024549,167851617090712518448399300028785921214737419108140279695688354225596649862739173866151409477104318257295422438412344821810897761514561272589662106194240001697930777914065930885658331748075839609456697928235226505025701429277156346635701637625711490486484559435936354529783913089234138997,100485939134838432776502385464222373113879199407947939150772449901993175186541887116290686506567875868288374018783259224687798241513505863593148807778095408660674693382002375717502663286300060725088002338111550682779473492448525116951745528618599399100411379560799711961982962926362652811,61818816253708190055410968595286796998114456613481596067730853505121328133556040235551963761202918875016265219529842818034957371332892285584029724655858831174207899110152592613288202786085563261333939466002401450040960000588285498559622829701730462623346546226308619687712367622126397195,30555892182741564998824511154758925992004745399797820157799343606275488196591265254159751753909806977336177836932895680135927806843036937817409957269678403289946975339998881896179867398910255827463714461377199818382989069658952270410981743227109996861611386351888293458646721219992155490,18935196291531815935736698233979509066829641207874519171038560860886978813118547117867038842222677928340197899292766302369110697801049562818971591842983598836962433560851321675268212870146528638947392746041606047762435348096219973057240836464427868038545983634586498647172107563426399520,10882896258404511441930674957084872242974882848455355858394484273068039001647814056571745077792716777278526854419356695520551350506843126173920734566431595814358444216222793910137139163685912382385923393258441743772794386683956655022419631275015251191713191735145444573113221655530444383,6097713236829221026362468391077379657839621815723971369051788494418974416353495283377945510813889152326232521491195316463059713826371955187582269007936443918292265114200368393501910139229543413003946160139447371976397892515180074842736483033897664484703606904049393683243286766027660882,3179932656704602592779172841934635827985354738304093389240779883706014268396418521699472996978455903866283610923708812962638704028382973828684909706553828361854094263197007112583831033421848735921106455397198155107526728022338435642808565646969261239414047706149088790464886819439225445,1471505972724046864884310020777604497336182603254715692895642278560916775016280969650453805187416638149264964008604067102195954779754845353012971280774213971919283956374668909335133258715491623204021168252165282729303351530078160241188124580346291872423443134087130475040636255217083748,786737590170440770925316830975092295446971328553697033014984630572064707569689142191811607627926242999922734755336846109245729272708214531027110404116439331210348182369888965199710898063815189183171329584502856607967041445492813233227908283661113714729374399135800311956014572241022874,379958959370480766586201942375999311629531526106980077437408254852102833161011275160654767563331070952157108490558849740099678799950116138933586173946712036081721337699016600563778470668099583772165588733423259019471388827899590459420498581740073400642367990253143160748115695767715625,192166803125987746710381810087104858084858652864717879620755568071010305436029315260939306580769530551015779347088040888103259498118406629872149846778757302294277321370433539162085082807190494211770902146961997557718559845424903813288686007619236823144955815812549069106247056027058577,78126474347193742394047415678224828994590883429362149986064331539009874480040714725934973445026723463157399926623647921919993106396059367512252708703802686277035111643709433511403156054218019478871837193454140862741472681847605425705613442445389497448403260930122246529262325017360732,39135845419217314842620899977091841010728702300986623173571962317726116599711945456490076798097399157527227597953752533396080344900583147300709021966317256881838518739435675419524745387721707095379681298300409707550570162842899391145165078872055023809144021973453445017104208520812566,17489511623414718725574116140994349631210126274380088273553280931168660990931914812545151625404025290650001050305475922465153688556243952757659961303017900290578289979341151170934311500034114623573651926034255232834311435189785303526765683437014328782594480682993343747329178996837189,5803938794836295212810678383170159397623463132153407933680283955245764882123974905053982914121786312273190236894119185448688624451214060518477966846615470785630862322530273537089856713408912156013675272885666174573653491764429953]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition24 : [107,109,113,121].foldl update row24 = row28 := by decide +kernel
def row32 : Row := unpackRow [4089162848357907748357865640774420113164346682994731972427201538959161274018394387159631259405913636672548684572637836551485918760142481051879023380894389179716607113335907716744251214446667462909048400585437460693906267928930258077714211898828614850115053930937276381567026446273691175424,3190705252835352004474389737300269756581291235927456833622099278059937860097123940784308669843629257469587004317789218247719460759470470045713809682105800379512029603459262491430500934259363086348680760914204104023966160696402068539456442220682272876511477974489435472345952664784965048653,2463790877502967363662522095461282434560670448053552862603398894375085847972578625231696485061456089073668915022093592301402411779428067470704657366156185537299142843994528545680877283884233489574622884867390693020342812305457736528433786181958606837315760116958220519229649654710753262174,1986194708960059783525253219716276027202665010329418748548170334341247746204486651000091770723772254227752184449585170465139860072793864121534839176873132307848270580412346798227453997709187915834670297354839193845910865823309274751268105819312832608777137032652484450100142647740886950544,1412893890809169504594758532939277597633759704577632712714937872120837208110506329006375969647091421424664717724232471267969566348546365522631983378052854595153738103043671821959763022663827673411415303406372391165662001252904105138136995126292029658079464307441681287717937200470150090115,1032606905442789624290813031304853723491322102660555196843532952747746822511983779225572950268679922901553326661245104480834263039111849800267640351621228533341350346046008949537410901914125652995244962910253717411446551336605637730923449385080573684461791324415517521202687564858837655217,530693772088461446872302834094361065513598617992619888267381819043222549339163858509805375054125324758296014377167920847113071002334607810035749414517948580139282888307322482674035875069723082441731544161556119128118591346995134454785371968506002714376583580506017198269381000964048299217,377688163701014526554493756001466045283033996992700131052284856705182567055071479890456201367541677342623299159322009380182192170821544918814966092150599702389676972955844784638032506780863655270370881056198319099402804929314205126378336147267967981203023186701362035803932811052766384245,249391232721530527232177777637241005742735204555557397360067336157293315321006033689529026640225272188977233077866463572677431442298836330060371360940479109666165856668497346920564896599390358631093235228338122366224480881270274777516282107779777633119808617822272086408739286090054870581,169915297778198877779622822877209070018542745179728707425160312361949158265679497375225721689476688287271313823812830693169025060700351350724495176132342993697745987180392927966413689643590003072179357342578395938287793943976364622062362376918973168809422354690694196362315534795726980349,102375695841642477660155595635879721909746083960843587828821718132117969521887843675810310271865200217302495114263983157311016845641701028922083505839844494296805070848714307583984394397241990368730952153855077364440954694978063521473109704083196009865888517455701247528908298005522693396,62738299872435963900426239331418987708560194716149353005344938533158662986147759111286405855103540564222247732688312571255136431388119958655635362720634572246184787738576101458416538263520094606755960280686433941063098993349284207420147728914484574608256520909489816450404945861497054670,31420747171227351085828527396024800415784769653221862081719353438391833776587511383005367657744591252757376457967705250921155457608631305025518308476521099434720287398667534117488387738963396890053342885452938518436678274903056691008762916663101126568849433076354847515824383998226847558,19238725994344071186376609047273161749778650528168173736415101291128428766080859853677008604139491531605684562441888137771004380158298580669953818373776281356049102587179829251662182320136041891159382824349420000854543519420293260407002716013909599386700508739008387816062830785145407081,11079365100227685221939745135585506335454636504185298651271166650386494670226127997336331002907146889882383004498369194388913927569448362390180790968944985419660122313167366982900205173193295125700761217907504394895655699891187771334021677819514338939050683151084900814941018969729564592,6215665334942785200997499490598868838532441655330349990939450103633220234547053485928609134501182218439777374549146130221351784438135533987869994746502259246572287482151827978926197259176456460229663506659637202702562563353268760148462207799452592066847538073043283426980146544785631709,3253121770232341686803469958049185525195483005991014012773928557514620016462670838313402063487357534307200180331387763486290376273036215539836157828454418509855310589228409549458703092005986345600843493795554880694697050542693271346398994750729152632065954244381200858116360290427195754,1515978524327542319740290983673780871215557592334398897219404038534545991281935398190693887141528599950660131210890559909283937287243434894684929910106763422900461373714838180215966104417174239445255240915549835399577362121716459322603489194655623673707330226040742949940340586438689434,804762587620725594015043591541597712115868290494850754434290620358466255811519411428481726817168754332212964100260528286226907845468730624665907214351378751641912787737584581788016835938874851959376976317453647557677861185439433218301185178180197164069445967188455325395415170822568063,390087809901357317361670559965390934624349132357333227888015101279785435177978726862593328884883210271799231510286038260698403867857335520826888961272828563786934219809992952883686971401665599834842626204625670692931349290535098559987458547829891855836023458684018260270046487951508691,197176772206188967740780570211466581247116876947804839113506538854454370046911981936982627119823032011897185394711740957868575205401059478822912408456217290551222961013103254753517011105968562132508996331675553794520006625335588294575840359396003012434334781699571290452764761882920039,80803903475061033730996692467692219271676865163882473940869356796410810235552830089937535163116188039504087373885817169333369396112320299529682670688072566167511598831025574794715442170958402157341059570665103722817945009574094118646753307679664416490231782002737189364286899592641286,40152360884664813646466297111049327451825757159721752578284960353606932093930127832341995200424243816615104009659355566905369862470563325807840643798922918967038402071859311021391136695546955657846264417241839410872637521217447083652313968736125684607979908809535653263730867414505712,18043149510795003065748299064256419943866282538334905899562397558836949072699700974944973230069795433892264482808651765107875364131893961497897272831125449218103435782570886784417722061409985898170153244101009087084503179779678627599503236386058885216270860864954195162787604005391247,6005299936656662744370738628055528375062932146001678920302143062982853373910077802444123010665794746864917133184063058604873418954094738853875285573526161345470375257574167229935178331673267148783132210579573510697727577781437604]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition28 : [127,131,137,139].foldl update row28 = row32 := by decide +kernel
def row36 : Row := unpackRow [4112406064407710812085877493930838664577012522679137333228610546445442757887951260719100175357580005894301057185509364293031660252328871889917534924675171911573314508941075344862356872008931359309277048488232309019881431458417813641071319417759103152217918880781829943208362176583374129664,3207299949497068805764012225575813888837645665439592476803769715119972694354660946211155274300316971446389027624527837117571114745501744486728367409308230749845154656200805883137874364791496250856043815525933806717207468135508961506119374196818450208698808369780753399556810062629281043801,2478148895250092346156768352979893293450571653505321204554214212504417116793204333412109208736094185073801943426833187622168915811966020032828234712920613246895226395516940118173742157281786185827470806582241814827560929705476883802602029414380246400771033733216048043786659823689417673039,1995445988986826413798298365345662723395422733006629344539087702532609360359897542005951541026314386165963888656210138120097935379896163316308005310046012049345751425089220064191143263093405532344719859099700504528981874072162937703058473946347088401890221194402854850086596482032249257188,1424136370340884742670766648610400832948608756561103223026508896464532871892561506054008511956376825141121596481780487428627145474990018371502743829103886017079743729011547651354858590950665533946541360702442542486966669294929378063579081265260249649677748288494986153011806740670235150684,1040011857571182125527756708668595574457098011538869378981188226144109409007205243019967812497215691421447460713123698180674620978644929595429406176129842076494986512599186261050117683471041984271047384202322461769812772732176063665942709877003699498185995996321600021822631232905962911687,540782134447709051773600000238468862353385574043058948010948488383352888084400469521552988080116811488174057948210633803976569557934265383360537525013604097756531887187417299352697697094616851231690862664809629359273536701872705595954487370748506623835821257641887640147676999794239315229,380856188605723796552292281290340655541511485493448730673473733106397679793002972047568304266053758783122301389706009767593034208780269501005849449421080209075431067144492788940615108872102645710794046452942356365850078513812913665400065475137531516555663464671188136706918528845375030034,251866429728029198912263940383017179671497611793758284697260068737581322359064559707674221756645951650098851164290378847683880557420645970626117650946532727601949814926476421000508477061914162910145949607246157264757205752635824959373626681135003700909941513745095132520267570924409086235,171520874879797885639987670760675050827168974786510012243666523094062379961686297377538938980202626443328951916014750976277421548246387592505380880523520460501579475048116258419539122656265834676757974053292748262220136368751108238042463853109800912909596918993507515643910284887208251762,103814464570616281156018931162881834483502209591429918033028706023054726963466210372352601874652898980541926032257613056635094361090242129133856889390233379642358252562302703807915944744911994420514273732126181738970947169143916698031361470701051728692324285252859862750269791300407686437,63459127325687568991140636150331450015289475405879784977921110616573384786854180133896131215592770186827251411213498746986225686817207822583222455584676323225352731521117245436542660319953125497744900231214685167371481623298033806405717487909815006884175128358845319532017177972392166187,32115036309929589306687057926853391281972747682293304204952799238381809686518488484712576065893864140478565917413800437512903115972380151510411406906160020270759538639989071161734361921208949586590030620304809990105198909297579852003144597215005562223572640627603881270389337595094000929,19473441230526463426656316009443400484847604800911476156708888304434507780514428866066947169118687018439433192580322829975167224187266991510855664473237092041971158365218094260580490169634111476158975582352603014943224799610968486551490099954686081043284714268279841419778500112730124485,11226478485782213251690778110436834547353350459573517458733200316038164441594942523875638102930789439252658025490599229766614708929460895982640706277301116424031552992382868771202591802095686130983201441467552607659109653598805984626211409122367080106253720807772296781289688733622913830,6296523694601599838043776482968642333852313031031815478330415322347308215216103020461064061953564090419626690729248830801096129386504194352136314214249893093785745116918256822621069583325589806025780413703229006664092476686439822324292181453063177399081693846246040309245262587109467421,3306706656927249831851033243832403321238681741135084255712291408062407286174028813183994841225450988583139313614000816127116712896269427808712624006000991840584880890791984415801751454939556995426528005561866848591847600959922064166209405443901354128362711961405805464939103511070109724,1542598523076980797542230861140289668114132797075729424893537792960689528973168197749199914112408483511559344272134135438255853617031049670993410265028550111495319606411306368534008635167561402179940447296541367094905846272820454713174487029924324861573297363566547036908638362734402109,818095277074102289423384568542198028934960713001820073169261561654063260763063656979995569220070262119851324385391067902824613159818006809500743625944491409859760268848586951030672925908318401904594011574938798817622269462496000698400240297660101579013416172388574455878191449471319935,397675371768120637446150472091063160414908953977699917948525143795175820410768932143157236788018148114813775438715527965748214858608862660094077802010931942324761201095636048557494770646649349498210082400444582167041696664638091452585397418701369634188219353966890356071618735666956515,201097617573255558116280395505383369545018237016803347305691793621466053718979897772993713055666155394087365472387293453702639918446259733582319961700937205141171956090632857387613416977291981223576188859553591199968780475113926267535907853829008945818911592782806908434210048446596722,82791554251430513444200944471329099546174801792599695124903997279143368279930299852446702948795151655512019431578055006585671760911168225752653380625952157712070098337068278546461607731404302693162099231963939347783963474447098213214491319300747241830014922979287511435762623146114139,40914747483731419146243237366078751966660114328527034414396058823593231539345793872453884735792389381633434669650196780157069779668266086110326903815380191303512809601906910756826091555592102294113904686958701817785376613123317321324210722650711519242244075170049972770883283992975716,18460646934049307409971552510487960771587320999942671197338839677212387024622096528744119443583871634626686559437220557397096335593768269370180399700714206561608701105475065036148623833984974317384506375930410573791201257082100387071096995856726812692108986132989774785643787661085636,6153359599750140660639362076886870044721152646246605295728632058620016341601484901655142290120926276222858153395725749997688628374115987429137333114361617958149879869239296206453517229779307296118938315357744885018164519784940734]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition32 : [149,151,157,163].foldl update row32 = row36 := by decide +kernel
def row40 : Row := unpackRow [4122253467219941516385842001590257410999071335800428462778081289388355906191114614288438819264370754555837292656509849604441556843314420922063321826500595106919747887650987301801056909439257805621933208455062718982635119994861939250102280523479148411940686199894870242642619515990888335872,3220004958806179085163274574228133610973373665575306239647272552501956193549545648519990010438976384723086570588751069002795605487642445582422554317157114838839608807281903567792894564734111758742687324405212450232894138292559800904676046777876864818818076243442727834702898482288470572459,2489956911342098511928197042376281799749197525394976815719058563260078750088257964416145417526219594741869945393159294317822475654231561476738392211224663876107348250929541436667058435980783151361943134280467417915119756438617339988911405122265673205638718522358969589677057720671509729242,2002806876985031465116476206477444022033050126642830183017233341398308011593032356157089122823846563585115504707427076265112079519933494948271619322206083793107394765712464211704438280204869893813960460070875707965185032876674162094181923696565811440639594007297084286377588818961731047329,1433971348069722829987700888991926537965227967194711301428241511281742088781705514465404994339836743869823179038603533283548929126497918720198154690302625931056098793587769295350651325723284915858814522201489925733803532707737934077190391175685806758196588333309109441407192721934622508308,1046510985506930599620519459848019030896186932427822317205289076685308695665093716498167510695468357677264320151559446475804788578554843364129588387860893680904203087663034168152300911625319548014937356375434171422778527771506510950036410409419257113745201310921995751699874626166144883381,549612223104959793310503724124773291946588220607299400359456302925676757360444731100857509960668827084794586413559396639810390590717448914811234271279114211262030576305085969426731862503612529265635400021243492448737724042565582004188095027272789742216773100112157525163545559105349295078,383511871563634597661330955232665855831323019290518642346667564605249499003685793679054279995563565388149053582131537601566054896457441297327223559281257656428888088690596120228087022642081775409163094817724382793698362840512536282730486662274168854802252811266306433200617441155623012687,253837199086813347688475718409129051438749395321853532536876242258504633739181289270644043572918610014102958399679559272319850380849280692180859007345362997875841922503910158197574176148184835677117277993373006811242175376961093487378689890267941668522475194842830221964010690324721832172,172824392595694237663715641540827067576456862633060348485183457227952158322855379667938999829218885399519196341621823238623984071201459765419645955485783592328141643172919925985830874582196659758432918148037006167941110889697479544163272445940621223725546879389871077400356890293236314478,105005639175487745550337737773386267606189113593031259011550739312016459531228970418111958490133258112949845695699674083676835438234404675304632078068967684582626217271214099777292008905735224533913140830355468426687060816565194806716732344187293593975849038582411678390362953726331981653,64068519271060069097470238332656098830658196754902169249524691087968497254641595434039358343492226864894301495159045902444983839098861527349942624564606999340910076695437663578092628483023470661455685719083282655629212841980327848076725331073934155785096336622013412939801406427608049841,32702682085098602473365115875957905521591392997963171336402373280226287357146011996408620136603435121949997728674793378913306588644324505089295926321494104167952100119239446515646065283289997973773202270607051973788028393743653403627483388682139098096939735521071131269105515518683569278,19659753993701483453177628423730290106111425191606241221465205058646391110974128927240920364910418659695961178314147334518769720300486906748434857408285526897179268271204830082120707892869166336930976898500089738610067809619429863368443373145591973997757365737212932875524862580236339853,11345020525934683910020192900145469950196031380190998155187005537028690287695813316845978992154073027850095020041721738413309901056213381143727488342788144942082435980696545790309520311561035526376136743593338836916177768457250593296238950365849982574377653523911993665717582699215653544,6358576518154179080183944759297727376024944918037034903140628310240835034436298013278124099435642254047385400266336380252229698942473255575629223932487133058710224674874026191140783468485070275475762293732655037323920615527819675642133029354009700511981884178030717070058558872714383707,3347085918603586196229956003279494154564077108950184300647483993729677446959575198932806988904506831231388235537716861702183037953920849499927212709560570871717544984462629307224625748790803431842088707067770021787030752999504009904241557823413637387637192940371636060435804183213902456,1561031941919787256734436294423068901465990248000624230620833604595399451533950882311575040625209864874888318068872042510591406704293762750282940490624824569125306252573230775195916099982258697425215338780091227025856936760807763916786355973976454256241677522057064375639640872203824770,828605320904381125905098733298265647405932586658287717669416522898168760050747629459165312875141580755524772849300742595806248475867110255537859459683417334916134013056811379660682204561982706351329392526873679544463379137870556241817118480503757805056548688741962891819593992461485343,403874300900944348227067903748622890085584557506390345257268489415728476655551418350654646310248967329182933655905038075997736573409336611758574734171958205563089055069018978417194726372143438729863984601362192801351083905431116710851926866128914074594369846607618518598197913279597629,204274228403160420529829365195184943236877083057047552211761772623444190341554046898518363848401117249916107165987543871340093284612722328164783239929370234792362056887339862733077050796480244948640116007545321234676386926534763603362506479887635660388894384478495739051207228437596168,84461543944261771146142076291872097940232195253214955116243460583936495280310148418260446042867873797611905094538136446779219416606186645297388062972478033665967104673276122270735624966289234286018020811214999495332364909670082659111836608918509107344224430034423859406367679605390663,41550069649590672568962055186842230337490464201982386509901846552694666816175201113890719880996807341019180915078198086085473602181262744474849381651859624656121133892916135541105286730064194096748032738254655177402245523307150933709880339061137579383750635248414971929415110411426227,18787384047897562040251321170530928927476133569014269435548677268619206865147463785379983659061082483962644873051019486173747116075605260335321714519940742682732890690699238683178847883172122133047291872023617007533431625169921400920889051584259245692953964901867793909697481910782956,6271807330224922993660425057707743128070422642771498211382519491033957734074036034285082727634939194576100030624353383004712194440525188090834555292994522353258771892577711733706091038563916575493406708070004395301771437779453138]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition36 : [167,169,173,179].foldl update row36 = row40 := by decide +kernel
def row44 : Row := unpackRow [4130672520588829704059803165074808028030816739709070261520474065344726367788625670791014742228429432419069063639294341282933955659134254854991144630473642825701082077046432925180384018008549474674524854223728528551870428867755490047825641286348729913453667151717067959572786284991117707776,3230630540513282715579813849133944301652888903011093189909348262688507636385633269174025411928254842613775908756915731573032372419644456726569751798279022986467737259523526036886942800250856905459489845418362536680063939193702391876642986302509651019998446270344576447387587098923852746958,2500105892508439458623829692732387046338553063002375018213668605448500677701476876910730837034202327935636897325517010489544302892976256396798942840955979140045520136752649736342292264533958892042526893888239663179039526746112008749925456496657682391604140803129597851418868040231612500654,2009159209196490530572099850830377654077079566799799442692971760107722312451483142155620372762375322045755685924339465360870919641792385845894450642891049915801328221901280105121804536126539952260794809385319628225721353970692765892205450019668176595040282908799567072557687126842711779661,1442663444753796560354211544079322372585096635563018159073069064249739381542937277265250557668547033128835065444809279933858159354204591001010455779811727860223487757155620046554312518407709702740185645058996550627591432971066929397806190322356587001214397924272310837334356538220280510260,1052209190015809232971058944450640367027931555660028689401580584963188663457774218059650051662344542673620600766860342822433060438259274946290011398528918136975953359396439675893791551171867866271907490519234345641758155912478829478996624619201965991493763634802186980923187689581154259637,557367301277142655146858553934742595831978693622910243033441209950957629245767609972173951092468550162981390380001009714925457106042288479645284084054966825693819557529648764059300776751978609547087068571117033397074191984979959692589936029948505497166537923058191441858625498481550866249,385644248729432044078271907309563336652133355312300620357449029428826849374308978722967751719712412389600392392112405345241053276045413857016819662907001703557415446216563378273750113353340091513115875700826703640436093223542508721781858152636879921251071206750027190983337138997814148760,255490271058325320704175377364229140329245105666503522857489649066383141512692863244553353697261083832622153885236981277836928277334118701585858450023484811978353624617003328876218651589181673847407018741870985701002775857426747951137872241506454427050643241653589391559733731591696330480,173850891695103319783905126540565941552037475263981536274167098491072212508154372566481154833063837304024202538026891006275048428797574610095517023504673640086920321820632932649888175674239849009450286071938221571071426955671401793039461302171255770594774849463811042747889922632830994928,105953557999127205114415640521400288877165044310144597411369806319368571721033613355212727559829993269525610995925003335685376556500865112263941611814173937807804233483346883645278793097825381101278855094439291954291154992514408974953856306373219846976046224374316704888973987584573518313,64506265319339646030574203542414117816010221813130553792725319342726825922237837619575033415114729388616913971321996031651413137878247250779215100453306862692542871735142039222233401632583588412966534116406782898348508827198321677116082897069931452004949898281598455856543119326485946531,33097434974769198290547906067384119858271243290819782706904953909935153742089087485603722945217538384979234237138232609206605811204255826047124266481115181737239412764490319462995575379563413943852175901906063097059271281666366688909034182890684308713331592734752820116160181282826960941,19810243662753954253565209717112106868015235500800705734483388282291624759625582042401637065701816671837272104639732914919798635479909040554041735983374183888068556946418759198609736494210395859187041700153484048514302043010413299612413704920438971455757914155105447982546335196374767319,11441952536402364320586730579582249083050287572940626682624073711348963728856660127536803438925582081492508349971070191642869881380153654419822644640797317353018105327002712083858110928330512026469449726365574584235734756540039034331294016511559176474636104887502688799217161109705015040,6410055765660268860933196585438944469454198020530836934539431032565093863867835566360456392652341854085714697605052573580006709586233469887358605773803097003178988703018221666896152960471844935664627845875212579829679578400589813839584713759959104852998747693382346680632582035347518785,3379750553978591001733489964281662380374678772444934624928276733077630564547587061387999608584030827710325029213761625821638166320660081326585192633706126591647661251365111991000061792818612292075172834563026481043548653291422549021823948230228141356849202564385406027478982379734311208,1575780492200442682365848535165652835594078936797404305888251982393734154001960199837801329253714837113923216986073816042495939995937070941343069902021179868175913835203641425784007460052573241293557694000774958266276682162961867288951497687830626916976759843995584058434050791793999822,837100485865940329116787310417602657612083706333274423205977852885581957005256097571301085575114603845826094810974824591927508670593692185222145283725954795068601003181264976186437447833256024854515590481685667030734043647726365861298129044562667746100660301426341900600162402747681231,409074866630005667216919119757208032453189258527355842698809158445263866746941977275844710523220644964600223086311568720912561522619844841275498592499548718205577268573237020465191964294194884826805345310912395308688670448329583589188532715676926646078463274038553987328381777050930919,206942581499923124272737147928134952099566898233059515862230215231281291647694112928216777629298253919275093379062136772184923888664148028685398955060120586761646305547664404205324172269357988175945255995201482756289435527228040547557799869169601467940964486418419744750595181903907172,85886480801715290587881392513298475630010518403978384078958943271300219972306216127707550901257769716810348322655004803905474287605022375324362541592011536051725649458684437547430639527723622970679673165250706453080667662307402500737265222054080291394965249384275659845085148406103569,42067403413195012683563345605722839385792665321205977697511962110888471392535097647792339737825947198945288322655764615902280063799067113558383040588528598766791256021663815034546772019241888546459540497136335264934661335502685219443171784807871546833365497623904443822703623631018482,19068741007034339101037560187628133819726791737494089331533207254118799466411968034056401055442570302977361242744650215852967795337431267083060718128705487614352038370411172891683962918340553470949439346781503307412216576505570967798715829794244835349057838324509431443081541883792396,6372487901135106759440455180143251518195016941642608520835530876346725535262412136453574103575564255034854621203541904024239492525899259881522795399409500554617912762080587439945310127718524150095513096532854582535464680465368290]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition40 : [181,191,193,197].foldl update row40 = row44 := by decide +kernel
def row48 : Row := unpackRow [4138892972249257705296305889657181933229765217803393474916558435703367524532329640974343967011122853453052035401587898878781163363897255282309883631355354400647202804241872620219345156735677401577603186026352822062766861221167164227489750216564426482599290723309601833861868881036969691648,3239396271034487228053347598720042047624427919765994912987745686242776123042668442713911756278881585045398482484261531999094001652281377504120863425092801151759659064287885162095440430222247857282702474529090357670780256843727471691658485841744209090212096253802255129979584316469095120491,2508104344448005200230160350362909317206469153954523860953138917314129601116014792887276259271358804979552320439584964158604723027759682833753280757842418498074014073462035712170630288735577315676196302689490083826690814338048320196470445241807781732689322331513931287795637175376372216714,2014600026543976484386089602383710173135822597481543141901273409285010886960650915616379828117823058945369757514652390223439505063910283449390732690464019895687279409558485306464970793406773606167073369724034788584480002594898663629825723509794444809166189277791766920301757843124017014485,1450174550136848840667693762521102667536258311466505182290348623798327703259512907170041069843341919777121856393250410504692199243406625990747953248866506226637628801246555493652291497548734399582777312486981876824780558751260937800003346240264192232968947179215971968478457572066176483400,1057099972659541536713783309298492099296148190459470684696216036907211825969245567881556335764552439892399260160641670426710570296922864375007135440893574959918482983338624905823157964557784186352321326547789568508769083503745639659657691249707219785380748198100192312553896492644695172117,564078772027717732831773018907926263880172483909744361094672739424781548111202006681095742737156282180852655900537934020431993930990423688392563022879387040351254244878269662901491663813589033484249001733918568793578206930102359632995585671328757188198398534535739312953521378600779285723,387353292583822424036487927671201283003273301095964938803911998583588725676901085897497234581653882837938016923360858825267510646808337439525348979104342901009498516210767446121806509311739903261153968937243221934277530246911750762856485079904231143460175462431141129304457028005915738064,256817077869578220226640300249659839538322266808376046259111713971747935676165311485150982755708434619349411511340168506826876861599659213238526532201734973009979232473441577614936194927371379269014096200500987492691990600849627082053357874785247028981277602389188106303742207857514821844,174667462198790759562796658500163773626131253770939856425640951873235600049046855232211570280294811165809369235708971570681084042519810382438780395561404997940290706916093133882125446198196275542473481410739905288286485261623690558280120431356281598308458202253666846042331729913178380370,106648455232249386856900571334113456597612285678352978028655920498503372815554727405704925629413193007859478142858677758993641627506497586011884507514030144365750269391630768331553813435011689980584732089828972499041761617969550896672921552837857887720385167150563130697343527919857052253,64813543422876334633996485978138229587585743762216937379012570604330282245488059487932451662713699088983571038533843287723949860108718561592622262172597125261424539608649048554464403187786418534338530325335901986073199687207081295520347764349718068049653415335260072049549974978510264265,33350511021508841706241370796719445111503190001673458069848203154506583943533958581311233277801238409462860869925030215942460619717453640621715072704578094634157414966799783640689733381086433509519489477813502547901876902732458847354937867531937215989601712080484391369901118567408046072,19927605818868542558346239095409341876437857746295062744819998598595337171116923546883106970874797802264209556025780336297713869038533660575569152605615963633275156259224759528916996445258900135118025759809253517890008274148862820799989911519911771666860194712263074598970567144579684013,11519343852249586875608827715475060140240784104103008037769248437971906574661955901741542435135892175953763984209380050416212843238379554844865823860180332229350733621794484309974402679184219342448742236408624212015497196131925112275056955334985696480446077284473834247282918532941833939,6450525787634980485212580836889854139306725756874258472218055882452087466066310510084180151557066954316910709481490940102577059363888882005983853502887141534201228207415783697596458568014639870121915499059660099217151347718158573981279722002565512058610037599937050291965208127620436498,3406706365889042475501095419065711902819016817561673850282920365252539604915670563752227862786500363625665577717979616873786197198904045672689658546116303067538809604107393044382447566286095481030888635655760459995980585208046321843573124484310743132072880826772108626921734522620359508,1587715472889096383951626232938720812289234864313655902589807775059988773253721114016818164339185348866215631713766628252142547524496249833894541626169922708729635713706550870461974179791096735717468464788339571592334458379940854101813387694150833178380398031945947585133880034210336077,843925661134042773901567789439278486303010813810958360564950272754435349098724751891996972668756674157020001626549522386168731278981615571461084070670100685376421903560635937984904957320983438559809681591031880598379522822663391033544457097265963922393195520179804732110567995722567055,413240764831866758690191880803353438485010176713338510560233128216898179853048355385162123455037690729647071170299593675103288236374388130199861341993543141769814428825076232107674222096636525920123984609938759543823576188276079424151849068597235872089019342848837840608782027768008950,209066372740198813456932020464287523756416236647251246071570339430247746249757913336209768853023895420129008861678054537082356375867340679492879586407048877352562587508956229542257474004178108120931188189429992881632679179052964388878948081989176792946908595989669041609040507843938918,87075440854701246975821401736917999954880072804599629406516361126316957045810364190617108707423269416747216860483582693917002921963445449819046330999954884934867740395301576774197004140043176751723067176486858880330802345962143129736821519046195536454152722018893175316083923518242459,42493976867393303084181790228554145937887926864017279391740551741280718527530785937258149782562037300040450385260904307862092550374570007214608386585797588260245999460302163297312824438312176197117705936423124001520673619260647166938100302889480934083234509012226800975334917158214180,19286565749588571904559845102391487262372550991429588640585768362052501537664888076790753386766455080927131433112268431990705583884891593271840388768515542006152267749060750652498065505694969482799529916128529720150966327597282724036214709393712576124482087132406280412273890289519654,6461323698980162204672343163957131058297612994070110379620347575585568740856980086755704836682379369300422716370345036855262493382150122383011678930375906210105250229184731990669750593871943170168413148629965469262168993214498030]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition44 : [199,211,223,227].foldl update row44 = row48 := by decide +kernel
def row52 : Row := unpackRow [4147063650955596621970135391878022014167553275880030216299601678086220697789391528091213511061939765629478953827250817528260183505013233365004346482819052513449348580980601684898346114268580215484991617994695259173616569694588122999163755509345652191877375124184887146901234184769173637632,3246624186100863029130142864001782786455608365494608456349096740211832019415422689501832673093933208756695885199330409173802734330382678076941851710595641369017067206433639585771209290900948289336447403566655610826311792655920124032782987083519882675942553987713658761056999174340067910630,2514181809059338543899743820185353911080710276623906430412479744452299351068631007577575857281249393485198289279357919709444903137155655691854591414866242080595882279589238077106343783803830793875135336974995454274184807690166251230493760453244360795598758524243383209129749705499019842887,2019335935795985026050860356730481285449560970504288505292582045483411176321047513486757576185486263523423056462538550364192612773569833959715533401616755804734866322499952087900980218858439036367263903942336487666711539593781441061965141023442033950405032960022041656321821388083717577800,1456800116256106121792520475302987298565593517754081560888260082908203249262067538901925622935016545764399959370432880197232324976588865054399382162140775105858140765730804732965615101813126368526282791093642073653404309781110321971907102554328187310322572851045410052096590232901763310795,1061359490122832458868584383571807821276508075510688958053638367205226214359771882137414890307372628829298225858107106742040329835698983863108369791845235132183583853645766168823586042714913458539921241436884447508511165929986208343510746872622518868005397513967222390993308816526456515853,569984173241326164831667599059808920880171472338146496977007905010153312163797842072005128159225470171115483514619803141164477746876288135639576739800088271850861023823897032060930576047444021506371543483599844304259666639721076838195732745512320736192564713682311658139933885396724554065,388741571352568911278106534104353977709101451997503000303747239811671016448800119330859390395314899535233661538751017191202788108108932025947650467821333924343851876160091197113697807902885425968116590585505221035846063939547320572308926371546284639694772108781676433986993907109669988121,257887613871097786049800795838560130889484621429144793120167522576039058633451261071082135981561263758131613713160211458500756272765919918139629435223205140470459544161339253579244144929482243445478397282830436243132414822753456460033812983720912657603053845059910859115739807542409848343,175334096671333471410020497142403399058496798801824661185401356913432192292558004990136211474162837111114609331956622239429895442631775395602596172958123500887403581707057358015854623340371599943006974425899144987223517918522040034023729827620028217363931217380403123779012499906830508305,107158255890397630321726671716316396538986123326945356754135899617813445651906803342634418190648650299946385860409123976183277547407852513782655306348466177971263194145732571521815406186656503456906726923838268832480604179332904981101879520776655327303990446675443308231109617235685474857,65027238571400020345379479205603422288971951842617955340579246090866801428094165360312315530407421257340501551006827382100421981362996298603458828749227596016562230276329329648348164750960293845137602674702808407534581736962816539109333982345593700489345567778911556723510508919184799086,33508025538507190384464530995053646273383250977150208488322936937856417143016164114451132738651149583747109605770199048099028579903216816987364525749881991665906303690324333248630726023291716412638541815297896529677244189562285006313357190737176702924664827459978675902223378415127482714,20017649121846373372540096785708451949383652400031901868010538841499394581581024838586682756573435736674706860224681131254210155644018871186951567392104773632363063176673699992047499876209522408010578274918864914608435137693848860168045491784007712349919425437960485661339121472597036013,11581451131988438629385826301074169764376774721225304812231507798917687880925818456329082821668828919298582015761151444587360964578314306374574665530902683809854595555549317598404945276175856099366325545500581178010754220381574944504770358569751277727206946030576590147468183535261287607,6482491568617822873661440923390281362369922896007796106939941766005030274274705234888540600127845724969182684789760712059146571162621931160633730968744349946802173948041599448322436748229315187302937210397524702769976463092912036077937288024722726004552655190800218007948930787478268525,3429314758976775201942464282066547005459133594062717484473685561218144373536236399753738134736439754511354762268101221456747419201173651178910735864814949342692492897115778742909202345938261314243622275141377083541058473667824301386872857437537953166258032837249630451986134366836768826,1597354217749335796181547525316586993984166477414499778758023393009601467028186897273030462220693375432417864081929588313248595922961307247727281341977837487789462312826109794311954942025058209111579917422664305877647424739063169772367683650115870752588285214463236136919988879508100524,849416659853615944346148838118637001810509422542892805002983264446299090881402079637218165507784890554836395089815183592286748535321420614788679789505261105417300523428569059129729805455099560145411552542861717503539578018275407105742622994847503547245893252136963427059570827839279219,416571668187143167062558215767459868084515315043114106917971350801970116841227297820918680834488582487475110736095582065030172987203922197670157912738544769516398197822946268193492821300388884952291792549497151972200037791195720956441447927479243295604485320561045062002322085924377202,210745438464185375027785587175664811730674314382623000455628593113539259537154975659074552635060527972823495291516895920924521907009444786979696462037920368152177751668279941277012540985840676947669791554979980897827262312154144279412348078632043556363020581463039125491038155853302541,88073804257948023304444102691578765215407599736566035050646115674890306226514326210954980167712227234257290831966548200962123405366746300049765796277399983100557043783048028066049728597328971180306693890339623371456112277466027810118585634831291203834306218820112342269815552311574277,42829790012193996483354920709123854135903367599853694052133087181436757968555919097237044873842315669527681888385806774149397184759951351430002174893806811887640116310137335875760392389178575339545014348625501764396326562671503721623210078453818111814622000046996574255684696028486220,19468086368366860482485620906852542610396283526896073657738938957816672023757415310016018245268438173706288827145497492534431207529193339071942257119259831702167300929387419732258265971707635784265477212525681518831508728955090714020730471843354969845076273673246567864098012442659898,6532392337238556473615927191652302760115910911866165904699128575447372043262061048969166014284415091874285084446707048949175704481750100149317256276542633078233726980263007780313258844981894776524790689245408029866978232860935414]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition48 : [229,233,239,241].foldl update row48 = row52 := by decide +kernel
def row56 : Row := unpackRow [4155429863671291944053050524722172428590802161821652951253702736231825442124184330754584386254861760613652453772994526910631896373487935034360467130212749706790089576152742569044963386412729080595311073368711336361830898694752368753557248937801226013095709064227099546807574837382493161984,3252688780901084994115869001869413504331070535826522318430190512787562078417504698150553010531846575335135480799645806497004184554164884378475169826527162509154153151088818246465528276223293161340510201844224526444311874737514694862391382880108464320882375297583970645950954916397140645368,2519312316906560831220249027942743260071993124452694616102879025295489988706096154444271335553627986975696329715578470490014961303882839622352022721361233449105603944341639011773135766043547305085970478601947730701317641757793198435069811340577558645092266739213189469612570804023365979814,2023577319349819501182919861436715544962319473837153006991546717359725252295287157833985090349729516350532716447182354867046609805477587488363766880153061819232531519520673984440157514382779451580829804121712114816276638127418892884394810915512002500933756224698128982739303888692248280220,1462257206924224692249396261351628545717122754176647731024220889302843252790429465372710700090080385852284880317896943035197714751554206430324999918837778525720012652283423220184083888626354453105901357928584730983471492693789438666155762921076872984437725193492904985014791847477677987143,1065143360032393554250519455122758815955426604694554209447284219527871375133271116508749645749826859227076370051291289624010231206954344717293875166510379467874146301203262625177733329609253284409547145709850454288408413863554307712154938613549481076055046479746824384408917095971286986480,574545178296485903749247304488443432157709799907936285022198934848370279924967699519476154260704407205430614266030196856827237244850734864191925110562740381117335451944653631919708394091796192943533977069586449314061529970881758565112920424397662179679926585575259624094175140142817527864,389939870641677324272186336291636944952949609544273435233520138081909208964366168519305127225617746632936647481479778846717185724571892395461995973110352903968893007663995924641389943040563355752711308891272917674816423067004835946813466754958048945433756165076644112050351351835595855152,258793492519324773351283107022689851771437562579268657932441092622133817871326548943547259328086533843089767290359086866454934270313508768396151299535241269990488414546929091836412980021914276776451470643984828582502883237403088486558695355953100343621985480143657443031597807331216973296,175903780981388295199902217440151677225041914868203831820208239576380056500603153479660045638132070903362558899438786673123266018975601334113431474339348033703140700391421848170020340129190175266308440222095745587782906073374690188564586946903643552205664569469285444044911554494160483144,107597599320268870699037936841570122446059323749527404083113471116258213877601403870933368355296550331178518633372829331034629079080479767384480722759914718486769201020324313292668734248748561096279525236827219357640394274131576616879553401273611462456899239842508283929884789835540440983,65209403588436478855543342609091900927412706346809969875977208502256698565633748511830820454443535264431670096359240509248342510968131136880739558863595680342932284002949855143584546063027604535026855401139812258625396398568656155375756318595845250429632002525418287420712632802648670852,33640263309337120691659143475294051163142485423234311300821168820023805712452608294696165331564844128157743360245477084489713996645583335238384409323378362398602657053397838103409015034389385491278441464425221117572830982484800112236509750215839797123961258946435828309597089394396891424,20094477723770698739707963735894277004360166148617238429639255490702679721913124491284726341516398596058525915210772025786987209044567789823562637522861646569257040982064381582854091395579775965094260789197872514887586828636646008656331770226892545740019752554651615303581258233246824958,11635716720993901041111207665037290527326506106913037168092851712909530773863876815333651997602838126965311034609932132730175494723708360628600438429412364050730321762724133809055832260030853137059692965510904292017021641700192083948456893777720584749906269556354674812719846335690022784,6510373135673082141607682930027296369675853527915221409161309105654810897834690628605394293278128348931790373820540671335559517570880843459895651495975264150702645023697953925269253089445680287830805381305306385589260027361699072779066747386238342387880737559302328263109628262930644723,3449272951024198102617470742652696929641800034598793695111957424300191467661459511067694365273093234403415360001863751178989715171102225890808431187124715427899929356825397641464441607502757564949265973609089020457673930314701394638347271698677453505524892108635143439431064183772826521,1605804002555929940448624265031133690315459386636860095186179276971829867197976803099150612918362843534874884868642494868226872488784274899741337374762671168404826937485616884991380997781667481731104695852282886610325159184052659180909003982784814190793439822847284256532282299996429590,854163424035773805453794550865719128874879235571726116071944134283830633572223047124579652842786228323885993419739868287705826079522698934715795083716873713548013222759061368806008404520447156808724974019642825106575941972522467829726165393029184970962419772380686810256754803631854293,419394313809598619839308314668128981849372012050613881770944648647648642768342960773282039109081391539728055081993191189669405893479762706124116838269117371184351893071681379713500099647051823458873845562003331727969412665972380706284218172342682320071869814241566353574297352452248509,212197603414665265026199890545691869761232470912258358289927415915498189853599252476022011777772435271035801225682641690373894135866553720319043624054784563528040414358254094249503862242820209401294256236229727579708459302047597836764963231321803452888601244958888148213046409403861909,88954179258999055312412854146056612616675730654375738523045762421824713139965635981531229001290110351893999909897849732260343737154885726175302936753385771949050319336087286481006205134878337830421570242203411625586247244207671131452683690915612243990114577293872871726772434598117216,43120223002283212313042393748728742906448911445445257043762123682130848312455965991392380634758068697611058144662032077297077273691302469126272544852499513220891171743981232586257513997715131066944974452630183354564712086084383125856511434845899136897164672370188057759822414342003310,19631454925274082372617355646026667620380932651337761603475462370942396606465696336830079161154950964939515836824569698930410093725897588979676590381856087091901032363779755856713246222756216202825278236348422252687544809765507994756541963447497687621613705356749236691787503827422283,6591616202453885031074050732858256257499150141414662814794630802790673235811083092969740911778581883790760182912437411893045999980405412838861019967657600523046449836679683715112820944943001246564078051888927517329970051021800702]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition52 : [251,256,257,263].foldl update row52 = row56 := by decide +kernel
def row60 : Row := unpackRow [4163719284088407630202294914863430482298961131177499495266543044403978157233997333723674168562071018325281100039028725417404035004292456694266392092186926335668247429275063752581030122228062596222254648109459830970162721589543478164233860480431277895799928641851076466384983901934209124864,3257821648516729759504701735750224728119810670707210231717935603322708760843504439320286722370874900166087269518801720857790974011684459157308366156929116200298095476359554122696207136253270624789110273567006791585884807465503414232562406560896341312052512345959530805427094197774355659464,2523686255890701964952931649487610798301814831615435084632576994972880734824545134186583760797646201700879148545451013588371288547297943592032380607907401697477977724284229891389279415520385759854198305677065786376748319369430499775676424574083791743251815903456196060142854978531444536682,2027446994056253073608962160914203309759312104083513245926366857436911754341682887984863119327135592029380957233149176719911924085076095319634110314401701488225367560903434717787539866036893254005354858503975639285604084688389670076578838470034585872581946281145816366269643227450407627887,1466781127319342118192192268439820189376819363497270902756334429992401597695097201030532281093197358171596317120064896377278989440572053683612948967046448966556359097601092282550959568272026514500705826257302133910874629513595395998568430121613167001246675847122924580852679025844338171852,1068561039321434889513118605854847790255951678073055114611179677801292941226201439670400859275414615226258798188944327786112782839269625276981853129077656477302811971904565112352098035827169312644547559882051247421369675252094522291858970693817716527890709920360492613247452019135552609148,578017540668947981913142144644874190638103984811474378179390987837433498532450323595322457179098861898023390100891104330748622353226120751472098462611625137619960141335102201076576115788795088214191347277499908743252723000521041888739672799237686581347365439944780301255181161887974542438,390988079607127547660587966579253554638292448682721536391394222035745156153562556136655044079876030184202682881048935102408355624663503814989568474602870621416894556319738286601318509617928055358596561722880959221250636742128974412253080826786053511342221896555704098136017307248871675117,259568295128734720817100937891217522446225693509138256943812018208138364969106476449004258169293539871089858790847139274396584917206687960450237303158424906495296259492436798272638568395136169830740585196900569370735460165970566871068210982708278004546933027588326478143314644059625958338,176396727449854360817522645204427203291134848420323127569177504341312086660301859622196614325469150316430472200243221841139403302411389630024598666739014222324557936793523613943402112903377198069922043245584494079704605326814581392745179775610847428633650878185239710320100365366429587875,107981796786073414319611857165890120421915163991431105444327260677193039050645669441496853698143982417072567036671187186090717734261028937519758686107166864099519245897178866058374473754688959992314108629171049896532144695683962020425009084652720301531997876342249266781907626040580645793,65365393332239635866688767476329315118071978039200883477936238680545636355053434234397286107300871012940351031841306265823602123152779942057871915365899685806734141773561394738654769688815680494512298863756419272757497793535195144988116019537926669451542756794366726404345762693573689761,33752007402302182768236674375182030560035105425397727411255166382047008497771672462308488866044106935722544905056413882722241677557769011530298407045083141517485888226054788238299682232899144209926885963760923984177013357573399263815081082168684554771259933144951690867595238744298502230,20160623837274662546347017670342214461275366523181655418281634506342356181382100005799648974325922163065563277789306727968856825377238020333085779159015396067204005773069191469643731990569124454828131897869726560134896271029919729731190325179525471873530764005219191065319561147410473297,11683710772618954042754045053234557799325279231613335769627932461736811233290479078274767848429083678489140522329506669052681346151002849685226768404217756097123420251018114704556548644523216469277762941203530667365882677041898406800626767683093038123278635983614060771317013371988719568,6534978255555204136407924935368524704115327940586399137283660236503120245837319421238372438727329377323411150309817403172082619177995190144371733771988179860505216055039668293485098040061206150480418597530163570393782747815252194483350727981716466665222757144106276820570619409500934249,3467134579919722692791026441298633403659908679320654530510581614668958738862080250581827945004240546106648936078582146073401898102167846005011502678485072236798959587808103823979383881310596987807818760904427038010457243246527695252113088610334590091295352526370457545845586333689992645,1613309880144357987563028443206392991622763076561714427408985593566463053744026962492980130403209598733991430214313100570700838135828202542260466881825401515218563180546281881517116774269159635309612867056213982765570449883703363059842596437077151167753508362211899773237529513438733253,858293018113740614726567263604603711433574283010533256012064915646747654326974678591442710590119189797500015964754062049303849776346917484915724227609522688190323106717232425031566451734656176538815040473579488333153422839256678412852180386988100152040536864418423480258609201786524879,421808538039583152790796597872096342729303316456557114220826153414570399420550988420368227616063791713683835907631836363055498310000869664066637734818477036433882914284857921137459173713526758517301824559213088336042116194827852811253417616920549386720462461766569217184367270537794784,213477323777277041653067310106038283522368400636261837266808648019551582915425749827848130817389426252090030817613141174367727005085449289886516739919260139018926928825858264787337342902819697954553270164010202628652340406665511235813465677091891964692254476817347832495971912097238019,89743793950660943031418717698303932343921753234276936916600734707988883166284743136359865912803181487273555148282864735870646990512900064252938051619646864309121527589604606657990579527761616201408250797112763454664654331155518829619029518185094157914367693219342711538494275093282737,43374351868613389342129698965929271574316500424463596415841067788968587488257801682028844924297132683873623242003743258612526219712241395312575305800844262641743848390462339181273754106411125615573116952241158581993295241602367579650149355871430800546954304861118790489730013837925006,19776671420284879437460537388066955304447944844203304922654995239576181164343107249528382296645287106334052481003355948267179078624890783741095058047008200598803527217756069868788244157177963265058743473359926617393358923025448855767393206827087331542585121105621289688428116829015127,6638995294626147877036440084642279883427634099103660833536880292657439201440034100912565696883018531464913339237289851760563668877224465756152733527381597030574687385746771932870994226395499168253541112608718306968736152414061827]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition56 : [269,271,277,281].foldl update row56 = row60 := by decide +kernel
def row64 : Row := unpackRow [4171592259901276080235568960224330719432038062995843879593099068153830457029746974485735275246708620524900656936492339677401581125129508395722519155514666830472229742743611622285499752733183529910707338784854214656932144123832543934014455450962618082241136845824384176907953633800662731264,3262460035814468706672506383603689657421889513972016876194598244097899787467680160110744375016292375312913239502655939426573789551935300389678966436975135001475532664733119148616760806416924233702750566565022007836129172285058845650257415479958089422344054484733589337671190040762628647244,2527682042045360221020182776969494559036362275620271598246249262185022787820466295560263615474650834821281495760590484731542459305764825467186166052618415093522001792686867507838723911211312520458499602932410782970209836962767209677130882401079231623088872069876613442809042455601733687984,2031022097101848970277022963690395619745952680583415512785479063480551928404148612710311639472053005183412791210289327338471588343900829973988480482529721926207591429146806912175001572535175116174250912433242982891213957350847763264410822902332081638583726717021898844415395785354991343171,1470769525584890343159610041156570258055752322722505684282903052120351543376361499746341843664210982709189058808237495014269196175925959037081776075783414992866483983112741463007272619576383621069507254799251282534935840355832250292549584997464927928339119533563785177521761694892325259689,1071695455684671801379281117612952229481033904037770276810097207841583092908015986456391445428127369954416028883036132372628604277754083075141016956822884505819717054349432017819831663369543776822861719698689600592254034470281534165568832427629631490398287499138886983519464643070001976798,580948998825693010671696336273566087719580480021244053509582406512011582332425188721143721250138010490277550352567276764004266553551964710687981254589842758962533844708447037138165777713110381750596618383773860675649152068394018744718939201998957094725348056194337739628805483493460163925,391927784622688299068235107069351368935467896882979213374770984164649549208944022662546517586761820202217552708998078203167791568050761571795264435694059657820136277799697179926633198877982228297580370344115422804457927075967233908290050352280551638147269049873862859171012680232381103130,260271061280553881885698849564232482061505157760934364312292088409350764589478655668619807933219611054476242084678378533534505231063403607424877940829889626696016299152406145993275960000574717814571569248234508618292026077005730280753464922509615048134998640839136459927813319140966291678,176835889358951436692446308147965199765013038650012785106757665900343341499151637108117654158648665532017521593791762784543563081230613195788357379413282777099158508443770628606033295019380014572539768542994169906921307259367482523662494887279823839007912683494222133132756013799204087729,108336152262140615017241769875770353543043935537717897572911259002701458788163695017696701465769817265152322816051398966763243059124518835135538632234706947175689213878689700311320900452608017553444748489352413350346243187346467964255299684080817716069312582490391626281045916871148738138,65508113918802955750182034132215196595358252461561054226458742341839081797453657473923992334886235772896908227721163011813646132517340959488176118152040196737925190181348010522410709556547093206192221908176454843569632525343122274187279114831329085553348259494370105581440969062529840646,33855074809683560078872764753706884844018035071885580938923404974378946990237563765105217946517091346837075886496143510724693280296621431272656662973713525930057340621522788116931750544187929533374091208629513245859269850710597466613327984159157158464831823905862531673422928722377466553,20220888682728935134015883198448849187120768665379048967952633548679888459238531963757748213738583209310011604397136060492888921833903731737259952921996798386339938973800721839936010311476759839602740228798768124722676313707916588184677625382049846786076862219889358412509074639415084255,11727030668308166975716326609047823440886366992154857329002795794795476782279866814463074256552699517122833795544746797555341146602606852547417838655133595856284444148086716108644766566065266061407134794296372553157050638928592125320893981681326525461838937007117041636027764701447048694,6557586648630114097988624267274997873968658097721431567712933631433244933721569212738141023131194187005227271074304882456405474162986506240015101872016828067750481560307744144623346678247163241431554574155116138450969576571817224682981672476044586574826665822510312262046402204679479440,3483534967833485298409924541658298094328105125257660357288746757440086506277834451707463505792146231020906526160287139208703143200593988995291580272906612859501559481754784279100221012536132940150349897432723662487523454703102772038205393788507894336545822784819394998579546374835560221,1620216739690508313092844515658398545029388842412077473414483540626356228091026763670656811040821926968488602585726995608668968442998508252721521735482928733250102660438361770427853389052925167729954683409814736824583072614922291130915244262886027924673970214271537570806167893052746219,862041418892203705743202975671654946326741877681121623073389020813710164884960643719044601630265631348302533640974525510414994837619379433978780604824519927277513597692606142511927925430766320338379406720647217014031214046405271422867917122529685363768264166127816510853742790172612253,424004937526988094801244467623495948551426588563927696795467274385388790984904169160684593489950752374766372006454179437506672776316967925161944870752663399795795173176693151005773098216375313480400445763936388746496113393334111733119416366896541793735431821693126869447381114513593832,214639055737667715821794140436335816272493670055171347338643028136840037701854945506641300382362142242521860380670270026243272100455483944897133433270057028809092638320177128065100001741108794680723287655372509013984979501344035019227192726017399244691784772735615971486663768228793447,90442648332933686461477437752267948950689579410404436444738037383361195015471058422784553378583436146599113308387201871476300389134967744010133448369319541522407995463474274589621071543791056262895246591580406741493622874054160961782581824951461072449760215630355155928586544641753084,43610328673064046970932664675860181625524726326550604180251496150809802616360873228419596980283654665757627233453927665579599691593160208357948751549531659732833891101903477848200682574205053118899344776951019476821838052893591435103721872892964646626280649869310237916860011088190121,19903735853416157102019379622837624371876078100468964432395844350637700014245412676991294149310061491948163587331989691567392328330579031644384285167774763000049168341893552114669219916086064179116107105077675635051187258483631123542357366411681046074039442180345715678919664374647906,6686374386798410722998829436426303509351662548372862661692044520419501068448272048292811166120418625899973015166645866812843189305361345300168214438898568201519871267002691420259514166507694977245154428727464885708469367000270087]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition60 : [283,289,293,307].foldl update row60 = row64 := by decide +kernel
def row68 : Row := unpackRow [4178052079543955135691217676239668289617523139938291746246949017633137474715778300136409129528531800166125476933185631507608587407246621215002819467055533476076800705231624583748475729508762354649879008280155472298523968620832380896410181954658793037434185298306527544339535063711080958464,3266190801865693079773943080035638523580496724295837390521867815149007196790186165005687605727870485025469786108789563038558971787403121078335542222435095757692605027804897257472472941673560792998789737162229413906969935253167750865947361676850105253497504609114658928622259944251953909113,2531043994502418511223214661750795283471147676636240343318758791440660910867196407810978589396568037215661363370283119883323659661750307486372759458035653252060669000964116704829480069216434204928255360762676148459546117394231597794423604353427996272190670095506698841450667706835111767911,2034179221693121372068895596223364074387533143431705315113562521467967659889006637761004091086829721965713465605214898972144908073168982377585613448175636648526819746069872832180213771824102668399025898003995487339596389452367453607521462753450257932177777381352769395649829875053331678063,1473772856832497885556112063234179129595382265711930143235473647113531145328182468553044778596174342721040241341351001400288011616898277858771344922280868561392838974934616568894876681867048631607249664187258971754717490806634537631294750458251823810142474448686972324301845647325024675470,1074434747040744740901925573871981743750236503812340231112529241600337504431736208741221097390343613793218891046107883869832555640465833626409362497771400452950772465591817136851434064943888627733705001787875562648832341019619603991184157363313802053118765488691709873912114268607383449998,582738946419471026826164468024117540767208224658855759068183307948505462291449875298609971203257937312050855862068511196511786148540311465659576282057641293705717953651280772396513145826271294157710939216643530115446396188921426843098921326797902404424657928105983626408292109385473715074,392661409279729336783430962681630010618785433190063600821170814558939782828811955007489996738653789126514810943532630428612071956714085593226874640749980938324408341772796958788559017579941212306926214794951525686700677455518537066464010946479631527263742150129174826894899075481514811443,260845474202771906891321231909755944294029914223368221708227695915248148267808972927316844623931276763241779471175407665247067672423333199033133720653576870518486796910954152723094563112729851625272553031658210451066485665399077266821834378295365105260839341441819181599363798469044029733,177171221474043614953996623837970823125917836651722719824095037810418885000275413773251596987768640433532960714620187417170815077385565509694453254266459610865343456181604614542534833059779969741403201194308937781111966352246169705883910700722679437997370943626799685602981836903143900795,108640408047407451783495887566262557610645071302137325321837745252859314981769401617198932168677513331689825666482157947632404666744402405444596660325378462717145032033694381451679018002634158843450772350268839818744607842698864697650043825508695056998548256457525432227965100459018483847,65624178202485783426186658416440717795199656920559856215846047280438222775538728196537301624439913360334973230516620694606152673048815683097368875621445134609026135824676314959823126309453481160937961906134738400867780461192206293162189348484852645503620568499593240251643076642147637561,33939636189970158273225040310574622645425322887051054336177097965268968337601535743930427353716907520870540438747915518509680778419422622528274941243625824753117233084335259246107485886157624504501748303732453958447461136776278007783420588775761404014999970894094994780607542065973330959,20270289519147736349802090039251260344751926986621513490122179955998245714359572818137111262319014926528605916589049061270638946836398072656362686490198683910785657778022915286227623142299153333539585362328342803633911689641645976381092981732443523894158148314529188010164183302369386953,11761900779188900809525777645883217955999849993699431660609673919776226382280238882198990159607515033674868485423947034733112232619073839756911912044024202750290989512668978154579856621218805525906782337226866906455225724808193590859943025708629223340306603916927812674198023905096753284,6576655389637799295949777389485918043382102532159741095618259225149341617994363152808035107392546041614620383788858857050549560820748345422542005480161052190947591836695376870215473974866028448793918908576127007514446545906135572286169318591433893440259752855705018313848475694018801346,3497593739764113684391234318996677174381638259774305375301030925078988071599411492648431754166227495760887406301043230991213177665158041702268617178812363700528485815004629692853688183540299772544722100893242033978829555764875670688202976332051317868287116352093401335316762094056531765,1625907411090249034190726037896375671672314279641200832144429234179090519322289384700407004854580118815432409005831001152706246090225101138350403145676707877457402928823972334480044236470522104468574052943166108408673216469358169653155556471106731612053235068424666693633320774921350966,865054661164516676554284132866429114923807742009296145414903475212671075554935927320057355520717210993874000466023065700407931304909796170613306932257039544731093678029456503782598231082282601273025436838643557879905807690173226180032266384299447575258107779660631300463838022399563803,425783839591062658054938314921186308649423161876464577185973581966713953380269344281489339096553007118258756995586436411739237505645146619454388830941619978005539367959114207367744255354658143498852411322051950388885840758836189136837194893166980343917568877384802932032058482520823488,215628343110173371193969873467213122553771157704500806887369836340640215014746484257911700195661436360874489916983017359581576810619124935475890105684411274911836476614488008531484068165802147814917780879057274669186846910091404002539183177783335541852537536401155147169496809045265594,90959982096453499451175743751307012094105629532427424869928097402180038500183963462772134828977256307129956876852518577623269824409974929671138202875416372081070662141798471778526389980325435344356721719294435397700189782894219809657655690688282866804676816941548489861469871416557627,43791849291859240973878398374125348676940687013949108250226855936536233220856765952403394701027949461272752626113015124997437445590736569139094044323572625399667521713803816037072351632905899147062787306252710288235779522347189273770852454476872075248772653548256065975735289334733502,20012648224676368078776308590355082383916785709058100556203361825954740052278021299046940962702614730907667478842673571532270329678891434755265033711160551330197604461672033331369395563052268447905770600297762905175892566544825006454932259074578464085085595685719440497349199604485226,6733753478970673568961218788210327135275690997629615943140565769291629187719546331809418175602564704511474661624378853296045488862806274318552972284413112345569855678419977166727662560241307425243780401812052162224746512972252427]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition64 : [311,313,317,331].foldl update row64 = row68 := by decide +kernel
def row72 : Row := unpackRow [4184001608422957518978626512105962502163467356767290321763508530771000239708553380167153273166414541839056035844288992653802995718244306450309010297286198980337153883305872560229805852693259910358997538780105493779533797162867723475752970008868273294450307900866974929561745077419523099136,3269620425210241614813526010651770432227716201749585785612893165882072112059364203081684556157976158406499350999390667206821568855818391012970655044457909585605693464560730977763119771543052211649880968754073165269123785324560567079812200196308167745823624876805684233243897377049928297314,2534131043058325121392395246007842895002451819010350490718847308235797853718296917091121632249529911239499457515547548400452780166501045118837239480594383961757568418273486237622363132292919758829986204092826220748222636102745369275402260480366462076643733981194989812228867442142229542503,2037056368881908988756081392709126464004870431256470324746131789007599600283317617850845969852125970782445954377748093309086675632458536246292385220575135684532097572813609036378937437088739976323983037903807177695574109759826734453071604759230801808217533990413435528978973106726862202838,1476522177202080654657027355253747388918593789187155119896361631302787585556958628957073432687384391662911953557616489074767721216931945006942342371573554913458207342791893947824576233605054643131656704831693890695637199406125508793565892574892251268514097751187937387182398343139195792559,1076929239690129424690591186973042144397261420692059496231825056917180697730551687833228871772974668334386822539195753535229921863088247359666938850923135780694839045289474420121113910271978715330129426897046239187423071048862262135937886560696083682817145694237977122320944764169687031923,584396175212846593227102041686230780271654056320920986536730129583142074185561091324831116475489526052136606363601661625676493067279161159387402832319889479852085073230725323155959257535726048444753779548637135107294273993493026032017938725745988387121581553023649935043425492326726571281,393336947338744306843426997720224543700313936449542016413487957731179639573049973185522731311266675752116564402581307553897818092941382737595170770161039003823647484980209037123953370690172720833551889999084087935476361076735794344786821728072083000038957423242943569361065708102406206802,261373172793738259427649416255999007994872441066829180083431184821345624014511408853286225141459841247338368187105106026329014437533565703718422070747239186063074236313213121084873507012198332317657850294947468382108800361090758108497273303254488965820683686240738970514210188707247433254,177480323859725339681681030569624320691175768987813249897075771212728514540757943792102069631689412427941091632023006909152488987394488118464220727381749739094757097015191714017294037041301565917346615863823438322394582411487468800319623700277291023981951762896098710497104532273250408571,108920448982120619419115033726471753330396629490430798469553948580656702415776899945379127454783459939295883413633415889109234755384756745248491322689687453807437356246876775793756709172873148191266083923453902523790523124529962187142267707506915045845279879448230767337194881840010842883,65732282807031741203519612351931665808440804542247523232115422496416720564380037277891895733143000119659903943502135032401970173438044105179826694661965556395559864011558271532832849966788757877634010635470807433185892127311674600272456405734779467535057399744888462307132453071009608775,34019033308649510063513280893896265624567371761624317453259563265855033786541682034560006879257303407660309798425570066270117738163264951669092524272576461791905820900951311112306766173434866804657011534182937941250076510689359758831834872423855306050632654262163599733926814139331814076,20315842118446862262126619297168953594196714389581601118511309376220079752886803043402023109978949806508601372192233160715123212228996147510189739368095812117947120185754383743065189902622842200484956352496146856153261831962196314242290895025928589718922940875334865699705479272898444372,11793930092384682623145906509322083803878339763105506973299792509384579687923830634563048801177412084895433866517844816215080577547718508134167526139063566223384392215351017914790481154590706534289338180308091777691228266041942341382523556072207110698216235339648017540741769027550704006,6594190281416398844142711563223282096086522972370666299001450698264646583109573317223223515061011161071600928493700862456368302752445947534784045938524947847672292423560351378211232554572307664057486862559110231476932183532060632032082182037926125553763472636090910924284378387426786237,3510472627672176031866191420383435086892136247427867409026703640317987152048545344308018588032419163012796597791448810331760171343240093564845965114298688248024474173443581139494450078839132880973493369821168343872488760233324393351236285316910993338263255756153317093937846342918893213,1631153356973886587350226008476330196033968374081051662031409487372383369260631448249326630216612842503509798126343204460280635489633557279391320781803668890653362015916718293635440142387256389110712092702932954097004227747958855547033555212008575886383222580417471348876533594446885907,867831926632370537024056281505349792196952114752846455904163673794923288688805874193977195190709111325766838790955802610784800443804352000952844371194079683429466391749340246754460964143579958323276781148575290435110136338353648555339413994020565535415718584410097180889844041130318202,427417525160117971531298682034853692784746099423768840320265845382516331416389579570305061022465143591321618555779012305081622055838278937383961110787653641083764429001688086016219822742281669293016942350438046308775375143506531579182546526928161604460172374168433873705145938705717127,216545022235152496252462844613257969509004012507795782710914875648523158720862824479902629170734485405493546142490592644455274253655531400023982075303903225453982899836267888926947005058856263790070964836634559045102156772623469019052049734186680039449973980387103475573706089465679111,91431935705270287583878690751349280969852147156416895803696937149712541194192454873188285535968947720505397295219227238908210276203402166058733276893895050670650053792303083441065903707084544926819481883998467688923511604674224423699067374786236684377430222156959569415946028011503734,43973369910637529551804174178586404024964419549441029723810203733993354833576016695805720586937531874705327155806102863141482892292797071557833261424726608559772753107869383589244840446595850398638001627253128798534811451163009176954926709041729627404727540978069671960976685854104274,20121560595936579055533237557872540395957493317647236680010879301271780090310629921102587776081801444620231345287151031489521483752219651801020054800030829588736017620882278492234756910945866829602793685864148592552522047529853035949398824823730695097170270078472728883385423619951730,6781132571142936414923608139994350761199719446886369224589087018163757306990820615316659939433762806420708460648237766071035230938828099655132236811080498223389948432781973978835812567417091165261270083762843712901931256155997455]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition68 : [337,347,349,353].foldl update row68 = row72 := by decide +kernel
def row76 : Row := unpackRow [4188908882212506698542399729712414960530249283564032713789109368332011884835621171569611756793386150546708951072360152957947355568330335682914253458280304025649607143884150361396051785309756087386521614376553023496790747858936701987829191577960099938836697995291179895864408803997768141312,3272426098655390301285028548228114669179302916049868343025436561501018661904100800245748259216022998432046664476702056906196584940649875840710637504147386261013071115901319946316261943912260034755185003578418645016561040440214478260814450847134930054549095868506793567307797338120257624776,2536900076566088476507648678430662846790528414440353837138591383839426280312497950227431980009043506495549330287495912460408091073234345902393525420068284624893591059400272381439514292089909359054957434746071774916587925637750712682250487030998991094795749542990090393156321813629627213302,2039659782977489271440897318000557823778594243406410684326247015753873421845629912099200166494615835165589366826404067356962952088764199377593460227088184889652013816047148322062197748669122377515676846904877234004478255587874945507878949468717040208668199088645483565614866157581490164349,1478781709562014569817221717972637255118855057111396224554380561510079789098449633479956907640287290013057333189653181915729646327202471086846192439988752151796947199631769492835234111880410256736729325614753159471343680030852240032365919776776064841960279038878773013920488888889645603233,1079172362586458035023599500390927136476248041894770848151510060387049422513498724336078955675917331416481687508344930935817956205428549952413574964148550093925992547890948268220621390498683963122274842356918851266060306686917312324076745498303808888770640415253398040298394664888688093696,585515422272408814345269260213017114968074476483081399296145967039974784083897739043339120766040402010257093817104496956735586948992723337415203658426032722274718845861663510406192366556024129702338033003294678312718720671548040238393398017153842999800271438745097556561070659833568545037,393863121156561095454816491847837826967565950003892805093018068731598617825839687081389812862362757356573559158795911450192525787060315344143618264543194302076895661931894000137626040195279082847422558915557930428289675339711573325037271340621737893207802121276583298903336523670865480897,261801960799495030840874540231837607043886603349981281235669724795274730957505416246479113352579854948655601629555962649844625662744143688733665043737681092065753465637573839850676137042387288628964102958238183150901174137549370269678168505537037427102613873362970375959864191871731425986,177726583807189221100626674750555009215300620737062711182659864093302637697233374517588132150915190793188769452488273342947345177998298495027323173191151442596291878964062453268690125946829696786847226612684277816105037518231887854380794159975304201209032047334355605889515059317404600358,109170366570134002344143939585808934790119918014498264972061535378682109668231134664455914893191372985670707603259249987260757709570247035157021275149523588089316146899178779269414356315267505788295243890525723571051684486446411544584146425395460084510823108304462073435297145536547233882,65823188332940535946481557635529328746584601136932143398313825539292085346989309307446432831791719512831439444945061644451039107129623668343314191222384006630837878903523632040486852970157998859532786231195879674646685202219336209805586838483686682902198814398780878225048073758408721752,34086949248185590121847373263567442082624703823935569121774301934960471461608005521173627833456757305039394819579719637021832664906785394296931583846408603744055550210573565492430336513408597865366992489024712851542375907586731647752468985588421642573181484808564513340040920191876643706,20354206501239948780447917784834631144173009303891003960413667779258005700823373425366155075132795639417038089390608239017430130736848422455905914518319578982816121788581749433866163566013686364577135344145629335149927252173257058008475390210935715817692468302437742310209021006656262454,11819814932634521832923469699149911403348072548388867926516131479489406039268814069593465245490025055568346108130399728648871935888174088635943954785543595859738634391908794603706156029795228526410594481822116317028119046808174295788211089780693837934223934727622408548258649264988356175,6609365405150280498235216919176215494094262946996429700757012086002800809532827907574222234402363587642226755818660304600513248479644980934100682450806739165900000767632759313907481499178938938771172624416215228898539839517985422615583357121523144207397091475087143707346245619385582873,3521772286196238386903314631958005209551400024690463684385963496590651616290959855781702530083732255449006218125287768246762538105615522499969236425791804537677271603272369487613052161761726830172503581412945297005316162181200616661554153232156509466729007084454856458229968895574832046,1635464471670690854188458924738500450226681019133387255144512511454696021134550229346994676664368161407507731219117756352019802812350100851640191746075423891917673349698130144624462581367454109665571777561741988887756210108250859234474738799046615034235322408573717557671333975650728042,870137238491297724098696497984696619510408113224861006400007818344095365538878017381581878251041164712648911885932219610390546234214961157966823590623358415703271415277355067338079264332627561337428439457507097596494210626399004978551631214605421691751227599302691475665574874694425246,428788005831941385484651661570445087360067814401554719018038857586610583210834366500999575232153919638036930356605477571972738948684203259680256765459100761523981136418118545940738634155266820407332833446183115262831547710545454048033342221290931344831185360634769514999375374470682649,217289256772288866076982165901241859747298668758137135414493099800704191481980376711122651945172441247112752396458467462212176225447710934184058643342434925775030756123484255759364174965477622928355209838130433506577318264499789742610655864086891934020757343352743486734583065108057416,91794976942835317452291390619950606400757392724810971766691388395026412427538574873822480723504158982500198218359270062473525749951358037468396434391724251407211166683165422831705565572011050276891053232192000163356159567011203451825320084126597813514580433168942812062588478802641046,44127662436583859960544376453277488437450689014516745644332710339434573573179526965594443193675118359364851283483047493019290251726264943446115480564341889905234732141818711644939911637456844666404325100031266361241955079520688227336053540390448944475469409107162279364473924735736544,20203244874390190000599104927437608222740429109644009684496926427215133172032389516760072345831335250157444874750477143826590425138755669258153725746206583644413298850931953116032326759609881333226226609191587522667437264340047268231103582788640677235892777512448613388248805051206775,6810744503750600693650101484859365527402237227671840025494412798708837381545422898456142989661664203554181252327916181805211909197197435775110026515564886411271379083945629990490684891062336494344719095955492525219602241180140819]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition72 : [359,361,367,373].foldl update row72 = row76 := by decide +kernel
def row80 : Row := unpackRow [4193298041699659473390358344387277874340331374184703463156912781219011402987366151944018657026979307353478120532375002025482559105196474983219185431416778369877163668291821344759221064273506294009407665434131727998517340462261351561634104756702079150585084688287194647649235799301408082432,3274930683849996525131500755852127456041922604240624506130950811279606854379685164875009911017354404744542887083216248738738721917346929481675654827493639504020615287755419210084184603873057752621538955115222014657839185982905791900279715032735530484325990964471027881484895862271987001537,2539458582460147570804843820664496950414257857293049227696515655243522088021609054904981029396668739505429916739554134824031452990525849711103022977323908159857298782323564657097827469500454290346293166075837895065066409158674384666842120604965762869826161366291543534813852706887165957953,2042062280976114873991114608474446905904252161594710358913485374904183094776961084070139090729017754608337993070539968746899712226648877668092282900371819846093503714045732507352179520711008424835063023553611992513213265200648215099325392970425620384725071587583371071469151856685107933169,1480802878121312730988504850295178906420635337319841428153739819820985407754413481270047625054108547639830062956556799025994541499073290140229902827921730441617173689584505595692196743253175499049802809706129446864199227815224079341575852524507424298639484855804530318171971433997906036639,1081238920376763500401611274446788436543624664488272320896154626968611764850657465948714954266994288106747468412138145142921973405069152217571211005197326622182837348945537965193321887074658280396015631588140425654432765742952689084221839231429157080357972334979457737308513919838772437208,586440941451586872013625667071244647553376889508895559053682401989446171614869339274058207411670748466655335933587150526909861034227105525567391855156579485754670456373438978835635440703272755927856473726878934812682873894404215160450259185278343939962045042470827804078230003757057712650,394323548206237932290810497000916860114099422428586026920377823604134788792129581022155080880510394981403165105800513989901415046122937469133359878637269269505267519695850955179579359515132285035140605649131495792230496419405623858996904183734373785451158270893821479073207394209832600406,262183725888943190854627971309157802375902325838643753607674400332560481965372712426965835319676648183800223186336917813242633835129755638605593967831292229556840046411941247235486570101632548596858133869344861972708345545577520976411469527218386194847669851507936336842806110086864407885,177944245181165617766124764236815674850356903524619741924667494511659127991343812768239260403725017248965235631540008268707698784774681213752847218990858432051042233461083901326852542563331216568207005957936713283294272642907847814575147563859952715710460605738027620544984561072978290941,109400906832085558988869682782691902822365067605027293970137058168159852994319562213626292499535492097060649492366003837294233780043105259299790766306611558925030108006780645290541720758210307811585152642485268583962898364311539740031616756216400778161612399919634297257175708037041219204,65905544237701397542043659838471596378891721900763833536346927705939243447113634100905618549466348383318466423961503722788501244336043253640411867315272416857657675421625190648772450141725377322067004699766892257109981437584560266893976644494406363297132230956272306361508244913789898772,34149011147763466938093844083187946455327031345695143454879582347082466445682308817713273912942330570103614228740914758864799940511638843243738361250595680061248710930934272440683766254749526721424565002994631999754943310521523504295921599085196036208337382889624485304902166060768350574,20388876939439551454378615629737581966710106776892289385749031000184341920266825826653628732666114800928246129067649597865893486187716355120369831644663600208088481660123365649578720350829731336394512568815175505095181298411206319624847498958722629997822118877034415957932770792234247053,11842813595045137085992177164836854384413256060126106512054308248469343011190492472233376117208741923731124910560725971067004628534988776727233310586371286816203406622275191935102332332915227918016178564479130896520518561093532900068789140085559698342979570943083078980165462038113159499,6623197276304874851606189746402648785752808457816516663689399033736329883846203721159073671537611296981564429897599598532167173470504955624739748931698585144135292876445504490880213996801874829745386986175797549247330788556877107566245574352637223119372477367586331472095732059981434106,3532100809409446382731135203632543463212036886381592724779914964895684722846361667670608552253063487380734314949451052367764575352924166916451403830852659801475301629646138944299820545018237108385723052386433739553945059465166865347370741977017760607410072168441176113689033764812388314,1639303632758602258481615569032556992147758833247490309613935275496865596325762578626195120166046844899820823536577023548787560960175003841375254953005755744069539085187374986440227099198344734883341018025880767776105359724244222764563534767193162189414278837482351447475981181331438700,872215649576701334175924726440840752228361877384423362960274686657957262131409771416904464845876771883013358944321988273999728334700278595940581071450443691850663569737705271425831274483330892325139348148845681632040362804679522476181526840884776581341918376989085708442115324847987620,430022346039681083004552437050709746588201765455635398895743707067040172820845752809150366395840126306982813543813056114638958715849912476745895097254613497050876039558873845008676345823353527608015786283764698395389370026189637015176094602594917321849735630901076227650585717672843413,217960883061915611012830810996216458526765834757230750459166931473893713443874174196974426888725028819630267344261383295014113935866758165272419232968821777115348551740569101037188032923661187877966201766014851371482140702543153719651849730703638679939622263423179426383221331035458947,92094485963834708488444349876089630650732798916945127540094809264998602753692396734554414614247070769332640105659609429590264158366656020565487179159068711027756713079493344037108731246907035556530072613231690811679246433796754710683875874153742875087773768682765703991692582969163950,44272878931586204312889387551368807125555907351622374425820771912657426434464193932669677797544166720867619759767934706949720137852475196962042308961584587969428650978024076055971608985528439174804759596879096144427391028591080867017006555148792214364008974570333546261488257221008108,20275853121891362176771610476468604447986779098034725201442660881303766583222057183666447927221503165172559861505823094726345545127075107590514687376175107783250381717566894674783694294889941554236099639115168953112830599471436762428658990905991723571378855531380613708199221924990075,6834434049836732116631296160751377340364251452300216666218673423144901441194467848139706468688466699095733708226201098525784232849682608822887324612654942035839922367376505735327797986864069019783487885308073769642000058974995732]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition76 : [379,383,389,397].foldl update row76 = row80 := by decide +kernel
def row84 : Row := unpackRow [4197422580428692810597690371641124853782327032229541776707061069526940734423595118809199395341079124078498733361840498187103209557918549287189771078370906672635142875810987463896729997852979950918485306862639637999411641567429858605053110202733157031612177409246621899605075041875213863424,3277284679539214923694897124774098741403352804762527894288120738715919287066975292720556075353949994398788745830666393076278723364149793106689947302077281092068111393217735753245221477397875402122456223541207897577707378299757552593980545616128896347286295401954415718154263553523243922999,2541857994607849573136371467790535968141008996880840540121192583085076638395725335936186535072964075907048278789825656009121649878891184618237488407449799114723875338737782810685086567618116318179848343948886137550353151264791151802378017710739647554938461021497748086893911583902690269082,2044300884007998640467820288091754165839924749325663100042660270313520766299673562002094379307454277244953480630036831339066627569497848915441246108716012216363536841736065611741889743334082878755640317140006174086161685842687422991912862345779941401746820571450474087921391446080066242544,1482700512823397007871528980456194944028300581653884168919471736429887975082032828525561022508753207895704674882975890192953597917260085984582914940059311444154859826978664512888118515059431221005492660832698370977117903187230490827790458933342038367363598625895801143863171097615973237513,1083165335173221585582315249091763226949787058708838918430271703271629414381051402175516473354875044022530276887531663997970487604796379185488595681378877910992800162859032626287994388482686350146893624052991199424010371528069428199551384109218259940670445107974487234562191600713086423418,587327597066263643565142724988518205763009289501593433361681210997869025984726915939258417764494711807039201982203424560120017330786849810275147234822381666935632259625414819661920044676632073718167755102177450621834549953008455881669845485398474354394598324888450663326997942116404571538,394757119280357008649051966688681246595373035554826685357498244583911673002284885296862296256640308964454830168668901595209305033397156792202984626722107620712764043443366796228472557331883511188168295782693650138773950506068517951626408658244871440367396941544001154587672277455337450144,262542537696143553244167658570905885470135318712733959379247050578068655501060506851340087267898654589755549127471949365357210278540850794696353872365078794142607717112373575001645501439439696212491937158778886920202371007564125864571569460743032058981889188644110096123047699814636727521,178149272720075491849817320402836239606208472089340830320981858201217712056490164887918624895705789251715863083591111786757964793437721373042645079000689628787775868797117404432918749875252095869918896552419599672023219568645465645700089389450329831469997612888511772099787678384684581904,109617288485768013714020646475592742438378332959065492278618008171460080827219897160636925723287649655666985403273852906402123723930952338124951317721737972169626242917887309602978380776859060322953805976966184845366651447749508800243690975343960860968318295776524324410391093015858522211,65983498267455431773041557688041560571693190168149594663469548018829983305588590779580068305810980480994839212083344216004193645118368746893947151371866486841609308233936836751588298479774814197773185188457605994173919641128549740320237691476432730841877841416983034673469318963780179509,34207978120789858692022350811040153377214476898212038204481689204051444194383426403213561714725633610889842956561114942358930388256281408983800463621284122738489850180201370525114347076861802605056011859952211663268392108355237496738677376931861808602113124225418312645166215519508030993,20421487118615173591157602198351833389999559949499828190081641902639855229786032847320601389780936327217251259469697044728193434850874222672408346245274331722985066251718052621858069805910470089633212468308338627329159172457159527495566295125346103178745220642943718454412066384920933578,11864423624721314019719882848851623838673697572745851446301227103636785213511895608790051589420706539859652969777592580488076461033491354081086188686443029847161889342295203722825052980738472310717643421418897659754863733993562206236669870869441838452063905699750091149081415388420117401,6636166924520035658282168699152882581946987970225247592353450600407840657231482781731168471559061752140591765400000843596325439726070429773017163251046865959742746915979155310801033510414282597093452589484941355864799298812365710165305215149306881760630020488054174996037718427359466591,3541757706332900842935713292572843315822310616181870537591370622555845581012769523871917305287758800516786712494110331462683428225326937936053299855451497381136291311761204358810198250486822693296739591504959301412715559573750958185433730607888562425370411238118976431468973007858858953,1642915893073006991202356566591301445905861699217448246354543874509305063576033328303501969996697735905843331968081999804924760325801650558235568138901933773923812652860646955695017173697749922845342150590097899250887966610215962129025471125948541590110917741274730620445223655028555820,874166996228939855738609302288377289052985545511174769368385514906894124050048986451557000745242684571706980712385935192912041858741135854069874893653174083328924836398027051121424341887248578420768926829284384117037407651386465979533464589858061491324771710840139797755114743530658969,431175001968967169579395217363360955588101691821000920408681527490999700914406965508766972124964377305671451094436062013959259127184914817713504194960719013300680933699417433375460819007589178630406871780681270917070377363673404491024509259324454319384526563826314495184437610538932491,218596205227774864435596862028777621201679410003779036786359785930579848022315581074098206131556281180716680981184045957321264693385601525664261868669570720425920328620759973581508857452838312592766920480683035465619364733879585573226609454153867707517091566613489276425126407431032251,92384918953873208043190032263813052868499484882844961603550008475163239725894084178063432136986382015832266352808230195445669516813929652883632060778957508275329228748199945388234038943549747280317869707095142505702589351478973668731356349109844029784606901405877524842700023890198726,44390867333781948633566953657428572458678253492652696912282177507010968858900933308136446920041171885885345485120175001429773389105437176858646791620021451048516553783235250898830250726781489774170266868132268207405579786087867461270973597584521348521534428293443359529483157526027000,20348461369375628927947774737616325800115800555016837603955239446684305251722871285681440181628995580805166022874824542672141622461643496562175795555736458549825170604186212513336685019992101142548259456533815726490822303380075173840997345747212232035392985701461829545899658133376127,6858123595922863539612490836643389153326265676928593306942934047580965500833456941875812999890588675888631779528876490880912261468875110787873299687189837427807059927182203909397387189025937007081941262551695086604572640015287572]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition80 : [401,409,419,421].foldl update row80 = row84 := by decide +kernel
def row88 : Row := unpackRow [4201327824098124806491026403179487386522757724977851761539908536893321343495333897354459554077778377259797103121884680019622685391234927211326006105449226956501452506485610231256996293988945107911537674739090984344701586929352144780512410052745889407563573611456370933201842168958813915648,3279512227965350904189556617509054114707390943713932327876632058158920766621876588537788709825890355046408467762058188880463762396527179894333901827649890494850249234733332599497508085143153304663352693047672073943533792146446480552340392266610557702751817151351902070190949638112088526211,2544123834808199395369552974339390071628653960560286668272284564694125067310625802796330142469127752581549689337279586721105928445044767223083326261974415992680451126787831318873000708216913590100675341237472163689925287993822651401127029395243616707724835834094057772176444709247610531545,2046402221147922652330074204620104030207419428299587994011948938624808662043041724778928589298423086609557659590438428372297434785059006686409503215036263098371305312079346223823413157345613384686828070902493786827120862171294012793183601252349962173623084761187022155741762538228055153464,1484494335883514827288824533452545868114169680580761436305648964932686213802640471817431979738101419275012786530366446040019546630371245082522094831127935050409707355792046845465439240024862573155892844878972720990250504032541221430620580064293430236002440941977284373773079153867726197748,1084974306129229944957322221161802937700067349268019030858390658763527157227462328431177654722227346106349772613296316487883128378556260620137821703708599885013124610877310551985522727278943825331548569664821699957624958666463149464339186189356809094365253549070174090048854360862444865366,588181188700212809441761833914381400712969716453589257502735170137300234019331463315346802065303326301500564763637178501694251736721422736253691043648759359537065961272160280239748985241063314676615985244909202331263704814751995590909192608451066736763817421887415510977054030669659633716,395168136417584894838172907730589166404185318326069776022282923858177200661378022951272944404562629719304560035214627390763514406541410109175476386860334886408048525745852109100844776926287702526338975984035581206785708554309505451345884469426223580338794547999933731173792142758520112425,262882072013626877063234117000347221552815193259743243884443513949137384722443574276798201106834457543542105981038286179490677538991595285562043074261603516829132262543781192980946364347322765033635728328409268488971895248672725969637239817110413508752898576700784189187208004012822676292,178343699454849087490449918941561414566573887775485315020468769866345452339882104913401474568025116064071629751798879162311592011975725879142881039087400138268387994188647616671052181685181804114802867309973002846652841688051208014401021320495794351581637627869188358115608727507874683467,109821771462885861168613968267086019362592906351260507115903198502184841111063438026011913521400883639330247641490686611800501703483170487945841702200912123126548942811247329309379951854284109290320294648480626044943349063895205921306419435178835152724846952844966486127641078769023346343,66057731124523293897592413749334577128391867433464186303462830808062010149009779947430826511871841059275699657185649723559271971027729654695473726915793578475605488521401490535587666099586074957707535447824748628519852854246869073464471284691214091047375412912801461266416172400675461239,34264349348966625447747047300905430570459061438589812374501908507630842774412312500510364021824207810843744634810420732674866917765966033837520813659233899418477868249816113840385829869142828425062662384879364687212541708559026955212674024273102770300001796405945132512075333695583746457,20452372851911691958596479051539775867537993476848179464816995348670090864527039830725529661331624757673478993459993283328320187375785174838204208175174802067117496859049132838910837545230746915128094978036312597318401394626227568869738012954287745903288939240947240332763647998994384153,11884871922436669190941478616300795135645850886663394388940461507046080375694163691244822895446591435907990182090809422362038109050795659097487564883186815861133701561408846229840856296812388660684543336227789275289692570152217388999725043951282111082736177128191835517980165340812549465,6648428642321793775796828452929277978066565281774652642333127596975946516825692079700269330422720283671183253573780794488589824405180610269035212860844801042908252581733393912344242550064080186705359717338939409679926093974173995596956586839221290047430130228703170284189612120103410523,3550851889337904242056288808764164131859672760557840618219473100429988292215950293628980390579952844778087500337292035679634668786827932894516650130914643544046107942201998545079450827034627150251283271669643144656745744782744249102468835392757155282118844538994874497274543620087119748,1646346632768582719070167020077973132024265988130553136872940812967357601913858881134037516757258411791866852980139981112439759896389324104576615679554204629438922436801550690413644368028191490777033312511667777034963463627438304534224556519341743508327259477920035676489788798340957113,876018506540819888818425542721304064056637644224972052345232013936026009282999541501992063158379226558168348763962223532735829749089671161507381088674903914957354399858277474669266196318978425789257168537414149943533694195087874102073690343061818823319198502174902083336499465778503041,432273201712614697953353490346352848987470559422992189997662795203082668942381382883614771289378265544457742316269382844108338577512532631325559174691471667444091469068226383187126384922287461352095175431127527964349147121715777166074731536181683396137487638363649310919592027581651322,219195223269858173632774276153002766499339784908866919390824021130820223143729263487171189071740660878732303741443048564093351317053649529286763329139985372047056267482326971523002307652169083459817501143202584440382723249322638211981682185120973728621782331931205068764828946000809455,92666275912976174254030821916912066081088613703028937457587652037749719157135590427119498849060600241591755481075219288982109137950266950486306323569366245346080645015554502514320701891899788618908278856945324024213187842088658644575976853256324758148093907705356350756411083593892058,44499779705042159610323882624946030470746273288358908919220015601348934591851841536177095571940419707196853373968768357955710896868824156627278875893916391729097112649444679830094824072879534163863105251429328158875232757341172386804345010735967324682968953733893629118711640826583812,20421069616859895679123938998764047152244822011998950006467818012064843920223685387696432436036487996437772184232232378048885924762125829861040941702401027327280654494833824597535118318225579457251837974206694765981423159194207053721240464605303777532178389851141803137509151897291907,6881813142008994962593685512535400966288279901556969947667194672017029560469094083629433881817817146431978389299682041780892191743636722391928833754206346075573728912446176226544468426641183481666956169092329761080536808804058388]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition84 : [431,433,439,443].foldl update row84 = row88 := by decide +kernel
def row92 : Row := unpackRow [4204482244031763864515365539225260809661895176734699729964509081466452614040796432308074849062205676360190587141618117798107680801436233446500528282701644422451214684385964095282218953570910990075842773944135717637359553638004768141889692171204144848516944817658297779759569420356687677952,3281259863103561923611879088446488391970159116940831014080184533005583241294462499935188162631663205791047712365524676181151286214241175802843754638362078905203579275498085229261893460064040664617953405845215667318449460832756642146164694627399852166898407052021868700253039599145398078492,2545965488549989099252882603868422947099634913298242231192723556096130495263568999038516161860939351383415435192274713065138881605074608560439913969366697562290897273233505273646119175228713027458758774789728957021434074140755043130240448085456843157867158185163650181616380594362472120864,2048021775337555010035415473437589083065530011430900069528358403860859843639187026048990713880329677878625983763328494847810947955543518986509993205089969056455429426523644221125693977936879566889863606595034732293366252306466916659238970177604241126207555745908975600846784809205893615317,1486068664211323024119610407583419332383527961714001227669839913757630445353978126782593953757066787591894703476696845400999023829522278648400135328856969749686600873360518366700245671986191297367037154258099888852745773728369598301483130756249246908760991669303239608652111060218205548526,1086618075169967190080334201425723005266134439525454951137024990270861455911640058807260509671743682728345419989278094126500930360817265911543389528040118823187906218647655818266154590451216991275305247127408428351446345538960222635521099404597969795222407083417258219202781011782800969310,588836877479497029194834751636656170014359463567746362272095204889029684033200504843646703655141416951618592397329269612406130084284787071948243222405899818723130432888946120625225380612695744629213239624878116578819850891309918365587294672886380192018087376829252579904535982261345921967,395489436988963700599849950633685563843169315492682202154731429252836044734076727386819624221227711756656338583484977465410731894915386894833777729385843500156609922814095392463437571033454335547626446565719727081024783646471827655612946493680492779693098417042011358718704363034666724762,263160533718889183750581688580433501024734521653143513918020425366541314625731132129257567125639204606843903135848539518052315219497163429581946509162446702431960919425029997562734782542744533818675898342729687740966799597324382638207394036078878775654211626614705868441724694615366511632,178503038254007966114931243009841963330266730564605289981190902771873664818963070329374619339863128867648497501374311517452246607235933528285085689837741980930362968006450367959219667318047599731037773846090888809986209888756641929945337864963418625254255502897876256302147983940359378304,109981691128094289636208740675929127478919192011944711743870860238986946107962501841788983042842056781686701766052390483867021436430536808979489079936786455452914110643643464736897055406023082605244480951246434708468637898509559863818308575329673864509473708322921981438344665920940186752,66117387875898808250934639729311605068315961117488671667612852474589278178569704947652097386368451895017400623862102996905456339842092717999503043346673167221543097262272470284108425144486041695304495123561651180241005283258207126221367422501406234390109663546877730370492842970871314398,34310319445682175872718002174542506840462965902381027026356341627602403826714408761606859967177285829006944142231627056589537187748358662002802600574413843044635429689620827218888160631975928353338730805746105818512933310754476251593531899506885354836587488452216590570618059659105470502,20477141340350831060550848344969196207211930714721864466396019102795497984216292284469515244982655113832193213027518324500097892892598035999150210275253470805746889326454853883175076501425854863176327998840577025282832311468209584165956683818870893647419560937598262360892785603778679150,11900909269111539690830247174418378083538342740772798748649617104895274477760352839813468962874450139982796674444882972826339875542567330102560830966375458963691245260085620510455572171871020176530451135516107802778627574897317811877412034916082216022358517769400445085210302356251223018,6658947762180294824909078376350128652602342384329350990572764628518483037545698435657979468766433481600567430340427232604962711753040432454351975706698820436614872362791335775364243847323024683344307627710447906861027055546232595037143036346363782430942256749025926066980960913178190193,3558757112289515954589035741428404374462587093928829214520836347547091260320462881803910489360408291590686729228498886139678061011393262511613105775678151056114675511718445296059170192373474510579680829517727003475198033678987369820985136579969714276078876355979898628711827386311148209,1649096670143621526795734192070854605018240622439960213643059297473462901632426426733878381403204814259747332999337674472455593618906289375135005569967017669628670503609012661324952008452739192145587003079235592616934871566463516320640152508947515212757565741359760135044106857413347019,877534203707763985099113666774490835514989398287502457334629990297490599096447942747266980544944647773817311139872121218013073747177160429842886640316331002746436378880640500413291656443193153239524400289671816646339712702635061220700292718075397945999854900203557127529120157248134706,433189880837475485036864200275035875890795217830167033777381830976869068903243508559263744364557927752563975228895212496764054211552061027213629253715201377814937081244936062079187568597977541553926579376991899113092052224004884322293452406722725867094110377897910684825700982004455883,219667176878691867190434203431192216933675292364860260179563148029247555725108953370453591390161870602854686004726669064593877939406413397732031638162461693809704860144831477085362258674803016812318731312726986673233051565353626839752094606563535967690258361099835682204810583583264282,92865948593633982232288170440440424349930043203129801677406315282935257038954594571416901086913508730954183834255771967101565710209286873508624712499863131662977211398400944401039273639671401628484202801084912643028261780484793693282949251621051074049936495903340832890652802638954731,44608692076302370587080811592463488482793808943727314013810113231421206053614025059727796828516355745065757774721971691740198754066650970887407041787855083579136059484760645120380414151757663837868638532990153868535263222471500637514785655169707173093994369241593221618372068954348301,20493677864344162430300103259911768504373843468981062408980396577445382588724499489711424690443980412057929798882997234539295610354575152431301263249541368800992378588844209370032366860712727467118327502419338299482923747632871534839079211281057180444935970286884858044386472871595143,6905502688095126385574880188427412779250294126185346588391455296453093620104731225383054763733416197386595288814133226564956309453420744351410669227334782144975373789194326417067030785880859738582876445892369223652223271152125204]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition88 : [449,457,461,463].foldl update row88 = row92 := by decide +kernel
def row96 : Row := unpackRow [4207301840107909792605790737622400895077119262104826647742396241054445827137638050805759493358356189051333233039442598796981150510298880940294290591419850011694796991348981733854141899403595165706134825176726099845732685612294859982098367734605912579320737105378109753987398297381368416768,3282803006188669593375914533798182005064693675490657699457937121008507155138779676525402907331649989900788156806969079586643544659878742618955122300585744343082764868122947653254278122729331249627775776210653419945878676674888420352250821404661296732334143628706376142521441411791011917480,2547611490292669289471412160067129022209796565652184645458714754757110234480630296432766242327602734463489711395137694313319552186578441446719876006244962218702252706371202319039258761694025598097870193892255300482185355248244478931065019865403155964090762583510157800062423648625511704561,2049435539601663896838889666352034020807347909012671196171736998156593363450381730633591425429140242028394104643597955725933087617478302625260669015027584168830116370681503310486165883669483184551283961225908067550780690215342251214099272194827720459331192031350981661406913171225172210593,1487523080018294509843435563715739913815838594009307554250829132972570430838827555022216777118099323077184318415754074607081418921153300076565279809447530832318627256789114841873183052555544252285468207503569447272743843596369055369618271208789421260861669191297360658274355427325035946294,1088149065450167745442398316785950148491407874572786121509093836745347927731025809880848595465298018749105372921050300571704627700074666735358944907963060350602347901471064431773784239895049633652668038546790602516368702672034808430982034114432483790154761162167560538166623372662951879365,589418514922330178724438060658813322836189298850798490832175721259120499009149103813751039682771458102639979256771740242440445089951765620301344871869305165383478723170302846634301486825859923603635810170486564845313012576968337074227095088201512261079521196315956264648954963999983636035,395772854207193677460436553927454163983135029514477871418722061537360350364716235992667305929765058359430998208707813729909751404275955142659425357768750804861403405474136042175684269619302756516246384013577588497010823718084127228747861922501588188936948582626785021567834431944628797719,263410805272044507563411769738482039230640139948749151477939522653412202164044613631231832346607544987822216906458246983971054415215823878807669406703497335044061546915741977495291100323343415584895594970764136801921964994572737973238693417689545694370051509458152223242736786608055616359,178646348782527660197287857296685895154789568849655758192435867338353592103144286495633670684866721710058446670389455964402830023900324414093171905136238095703647990095237483807762219367176186895911261805954897660697581649374729367970086761863630940508940751455407295405100523727128200848,110122215315183804992091511941774341695880204919012907325485628318224002921224350261650311693722342921038324445400253620707918519887106980780259963464758549152181254364599492756712725154645186696820707164929068713638608438614509357710287821206655694007465939385726085924281719557565631931,66170500808965517538090596494184074700869132945873085427147885889206836287689706896766513395063804220630475446374250608810389328883642612996572965509642611419121618072233305413478312570027743370145425665681430513198035921943426598805616745952988938674154178781858915706075515947992304551,34351461093936303365236649380101597520266558479089397013322329185914498908604359139934920784873421997003537899451176636819902459070093105997756091667795872631679447630650489437375297514177340364454941375055839069725167579745798835269964437901938811750065086223836760997954271075874575534,20499196095537574635530751891892261336239720603481365916393759034758084502648124715890356225294159455158477119632468949111797542745286815897075384288549525493302774652697408046455775774254118726560513315758143985352933634099427646299862070986556359634751288081855376415031566076002409503,11915058801349630002651346287348604152661325550102284086861266006173660641434072991059558196458876089635372274904716980482147713242625801703443285060111414136722668545083039101469408396096770751794745614668917926096657762159592087032726393899475140638382555012135057176670083248599869772,6668559278943991538181944224414576939449932090419527689885510264449307231348965335448304939788292876721378072989848423210084099578702002514844233714836931379667623597625759013680536893403575427308738149757526630438323161732066002077335120463466337289098530294877536966682579128154023688,3565999784982309664842421467487029141036572387209428368877847814777653461358034625230042400973172736363478073034857206622756299417404323796506849448960073392913221797237438890104802973714544323504740930946522951050895241460202371938451482748217573344799821944325320524589465035799561621,1651547198497618679922728401405570729916884598926838854544375473161407574700593055320438743300375664729441747374569452202115790025954828995405010568432540464030871879784334087835762738381244376524519436936124350316539782360599736012320633621583991120321736078746025442207971578128632216,878877456286797704445803414808230152498955227530832330094011559495923658520117339090210262550474031604547615605422917644357356001827347853198774064628893344538473072701198813979801725023913467747044763991927924160330499204320197943077618187755915876237368254266393120137091400616517325,434033951714818194519190318962850075582836468380437420044408235533754330035831808029539440726163686983367137445402148396424419891089910971903593222178790814866395335079796810769950494078058823710437573042106329012592708291147080089463601947529509046985420155336604528963411009605802512,220102826363732711097493408109244476801736189561252906863809948380301869100570868606007019422191056338038078540184005232506928621139458578205403036658551104299668263708381058721878494676327225732003696404112477467616271423531269203435238692332536420931748529026649698613948007267208767,93047469212412270810245435052766602567415425152995881660499404330826073633148422954930588449680108930431895660439162781475469521350007525026821588699094108566218022509003279742620156052209078153878194464469007818231360506810229518157119009570445094956754317198909062186831469990658297,44681300323820448188281147237272208688190686957549375077582089401579165509196428496882438556092413641625250383257550606043318035884279716937780866346489044739738951704989018073095864892966424846161721094418399086188299881326235861220984265995887492806325500093299730680691994858101525,20566286111828429181476267521059489856502864925963174811492975142825921257225313591726416944851472827673937897964881098067593757044346804758693309930173634506789516083975518371962553817951098708705787367478569997654724246946380216369449833896031202496350942817982273389686402916027528,6929192234181257808556074864319424592212308350813723229115715920889157679740368367136675645649015248341212188326062682952451180491431657019700301490668475083885420166375324823121105789468751605933165294678963231234668373372568852]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition92 : [467,479,487,491].foldl update row92 = row96 := by decide +kernel
def row100 : Row := unpackRow [4209977998591071256833316739485616837093851088705863331492150748933584733002425424701195557960111954628545154028044766158143514806917416533262318305514867381417105006789899846107918569554285823005435617193195812100955596078072844805088989695786101759715509353285457688487702993510577392128,3284268059103536466564880660544624004674048993547824272958601223793318003059142641656564616091071300676575375575460540789541115653696992123154330098262190904594108864197579533186749662376455286777604466909945767607484798724948119719187372035003713508312765096847817206909996899079900475122,2549167621177020883681856360500440343408418223167172829798641021996297483794721078001673129203850841002956563128421715221246245534766083049022945419015007693899610908936830994037300330729064937215518204990102735538746371169450827602714555591940063581683378223169588660775578173342263241508,2050769670770274205853001509150203671529331490217594108484954476584767611912463276915669494750584921886026766665060102134940693117688876474804381596429664403823623575821528999541787159742427447275361955161052718485042507559820405939009778531965845928026112128060852666597746020042084454942,1488901465914023280418276829299229894437180536499873222687359014005399592735886456565109037935632292516470654229563272415038804193078397129807607891500587477498734835586178349726068872463296859980972756465084281637660281475740429914018162525651315006298005159009072763525884078675481488722,1089590184871934586863785660516026866744778384421256714713410331565451018238558127618496225769248100399622870733895217229685747621314804380280227431443969417222553469394456514826465315919989136527668429018062261303717212458939604425269436797539186172970656802556292788734446684701505106914,589981791554563788158061312878005249777687814351513588392717439344250584763599608358195516777275845234853434008324495064294677517822901603298617036694543650088042346364484575507343201000513671100489947421736794943754909238195278078263987134626130193000640834067653761843278127950061367663,396042221729524240407897396875464799844905729579901079182513508546611829323973008645420681707984718986289696477134047183681924793065014994635880232232837475160214064027903471395702959955791394587315227344513436948254679056209456811405006879576421961022047864750288410441590040912960097538,263648007340647541017256722251406572451879130608762128645009836100396489836617120036250612000646624803077537494921019212544171108652096501704960963847386513381280511589494492095319198818407574534290546320171379596155988737912139134242038839341166524413590420710806766467837552357241247294,178782398486296882048101825529461097583861487289783500825500602253167385525592708852758509670838725292992833972076022493034458324022292711218424400450620498141423226869935866463918563472591675737306952555397309643416619526589961810740376642726525925173190122438217903980682971277033321804,110255106560249884521020860131687000090380010808977560847015165092172422010001932814080696986552541621829739610828188543781882436546416327413122754837624190650911665843738250524434348744821490791162559577863789617731281427829884358076259134127400526372626256183734120759742715562207935531,66220881856718940746233868716729233176255026837693191508772970972173274325992811618234188357584590626797288449345988505790598076236085241499972267066477315118887991256250060432013718141649459368999483136341694613358746290009994594389171474982047995604955680694119567384610151388709478052,34390478950950290411971222015265041808181607363774117430170948380205691740794434493206752894928314911498380950722783276758375420403709735387236927910272630916501496249286254295035169500022176814182318473779462830766051142147232479877814081416800988309275488890956585574114763420876349584,20520089118763868367354480774986931622315713291282704291162962721712866117032462670359668438745039776801926345179820001309465308672411444625105345504906501896596376635121090602315719542965564768467254543695636089588696974619210890709034705752428199657787371229490373119837268301818340929,11928473175081460309004391010429457016017228979857562126482283198105340143818185447828748252543715322374625864974478528372116836553631740202203247513546104993748553263001258415389859976099574504366775357402099658776493652181044992114541106031043227911678729770746456235737498279302934123,6677653461944236060165254575670727572043255704927864108769478848659907694391316252050253424900137903737666171548489156789031822196703827489650151759155629271412523537317780535640585657721591538483247703025788843829413674569464934324265968181102791113222456957145691255616188664540785745,3572834036282640907983027804089100530356167385985792251807635812116167818771864480587367698819127103291712377315605856073240308352339419929858421052981634594547479732162872815870507140114597689807076380492790078692909416007139449931940159052254209403130688645044337509318906510746093650,1653870662418433839110174744641837034891135938202933624415590980312678367825664449622789113955308239050941142130363796236933904049438445258313940393928615564056406449245219757876675737636558018217047701744377661054836189890717340813659659460245172837526209410085888859230819858944101434,880157176649248879535205592133722112762451215875961143849853996153808064726695877626244317716484541874614917489243993844538894048696126251288549206058534270998900632712372561969970783875458328730915427685634850441386173418185110890623213094298029703976619975733429540160945208583921504,434823566406530798513153717570823444584761446513125848174543241643799609843392807440323602564840844112556638486569647043668829429731618499383438523744677066968008243145433981932080979408754053677352383895243767577653611706822664904444920404935885467360802571639649944858146783784671826,220502171724997610778979720282907943846040002022833277672764521882169413577951664633028089887339105054847167992664849485306963107655069243568554205339690758767934285021761444167683446920261471051444955778694919790591745558508928261387229979101218987163045804892513520576603830586740323,93228989831190559388202699665092780784880322962524154731256597687494261667644123971905118389328557252923480854010504135717061834295540275181612509959963602118534446224421823929898460240355757372411358251634501701928942367265332730814012935274718089077428740632337263385218616270012677,44753908571338525789449994074201142905387936844627868465889596695919612377440778299815732992807268179384431650477998456570316494456806144058749074612252480543512443206255014601997919293861576850537811119040520317739771137602579830588002530026600705987865162203646671008705143837301532,20602590235570562557095838459498473401988056788178212153970012403047379343275922508840404113455836426136874739141730953464777289836522145911578744536071955031293124017572465560564061907761874790701688658422021631441610982863724887155480683587656864649852141736874693463193478160714888,6952881780267389231537269540211436405174322575442099869839976545325221739376005508890296527564614299295829087837992139339946051529442569687989933754002168022795466543556323229175180793056643473283454143465557238817113475593012500]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition96 : [499,503,509,521].foldl update row96 = row100 := by decide +kernel
def row104 : Row := unpackRow [4212525277434876755967740895288346735365858495322412621271437938134318733597504108120727279448527639665229940832395541349602522917452310856083011337485328357562606209420678377126489023873875080413646815660838623816581439153602515679734118884864399419826226322382388139049060978960453257728,3285662863538898316185753703856472224944411018205894633435163765094651800648223578057857230376445204408411014468473352473425010030503790745630828138786167807198252558248637660023558271353834846378125883945436927607473536930527464127697888645811939218275178796219531342792981308083296276591,2550643338427278555479731429440509210431510958655516702328480841237504217659496096136288423659577036644093476548426566942091376471077628731110520599165151125734250169459718813879542867626265571506379188875919352323882269615071321756280949386692513134405367617258067187983208713304415506283,2052032627704225064318024114099647574656188698630082470771718093115623031644168787190137025279137786875309743124561045667147460890109359047387038189982158984810212525673228883625353904505401690087765935907141566732387047781969164954356370165742888031062948415084001202517968829042663140048,1490211536524815029002654642233812530941526905322809094655221244049886444252400685449404215515050113840126905136156156539265881027269962454834528650660489144889856575379917038864403259662775852797608345583557047808193497333375679804850134890789369116592368360410711272087321961983749167190,1090951172016473569832379286787983319060534337664966768384394769119920562276176138060884638714915988307664034822048192162622225024544743008367941214154520121410382874122018346746698934570622013196023115957776405146073467072219853158514854557869872745994206035086073564006725654775901766082,590527823728004736977479056497104005265463445484982716389627895957969353269183439524574258472421734428221996661483331531389493100207385700510371670542353544904905108472945565434661268594513093698557938325734217413564418737284163408444328312356088029032903089707031628639653168462810862792,396298964492813460009686608867553056721909930509068723294587787822650397891365628594474395217281731802686160278119095596712906579979795364994374106347647542987006720726596985776838448337963704603459016262750962120631193295332288673496251739870084709592793788398945265868218782084263809569,263873483177277233304338151822175869313303699703955006824139259440108388961215615617922369832943420566568490589235703378773519456018865697671886584686446664860263808220059836399493963379830930744122888538966176652697316655163804498389078735797456740893706315530950185851828589921127638283,178911922523821604280616311529334351925181148920182468501646828531734678963498138600143834647664226665527458856971043292247048263310067810006015248418122216995199113246598493740586955203367300785033277187370747728644865379313925573715181446159126034869770146387903564407504044855082738158,110381163554015590543247063898563177926549576102905801692413045123759314315436703071545352027597012730361546691458521970503181360750057457682267802629149384726909284143942660958266841791276941650998523860424228176994937917434189470772393164053370736758332858589030612375161064249761671193,66268821452149192449331622637514614391916135496741277700770286478080042863861580448927965735419641381555689764341639400382696455821662389806810800176386581251842465297835199901919240830486431709864668670479479138932298567033018225236936691675599045465249164255841487535638514469512769767,34427590841466725056575203558715541142324553799334681389830714039968613003338467260889571276117103528943114612863288110278150864748274785856218945629148743845696253975076136474268043206859557071782968363893626063487259678492220510827582263454967658078449078494520817726007563982167288797,20539947474462851986399084134930019075261161743628305141305519675251352399566581516687316381044251197400109516488460555076933331059796878967783355905729979385405076201277924013413324802441979549843289454497906237622283189228172676901246580488097567019907817105320629563865491425685647330,11941234074585484220834431466626635164032767447667966605222711033393588871290795982666750794466770727853839190285999350384977053133836054417848954845194047994178515212397699830959589510168231333716207731054572587430857757360657703009494686284923609323915645683030073998480335033931150157,6686266615304770524234613256653108967171290639873164455108233858971650975192623491652775485071713463526746784392261636094108694407639890850406254070926712663355135113279054505471890664426002166642658141618105914297195235969498544060162378609542572183029312899299864378680691119430267219,3579305246345221161580332536473602418012666901591026801106513244659787470595414521273826810764081824996059139646874467938669125266085988080290458093376967740376622075489351788147602525626202057104743564907238421864379577390814337189271035424555482836418185017057646545099334695571196651,1656085213967963429183353902574806413430750847736246651066459750096703174222323572373907111678059480839104797278066046039202011490436764967113836918199507757526931055277733616049665981143031843359747200983347193133640279721998969942800722759247818065826152308670231131787397258323168952,881373364795125963079834113798855578295538971242039674319899197115858616366420103755362524103685994317029385434345011256611515782408629451339385719508972068345517447913041639940822032930945548321123323752031697010191920421804375834418139148869803204218352665079644724928381072720404459,435576876974484363706532692760339678037504585385914616988994724968962542777491606065412019275128423336748582142359896953625295585760292962336589054797284963058139847597558143071914253628390808511371905809331561225597946779597188319470309369356958579935397165884931799998466156778298000,220901517086262510460458160254590467054175556974060362694157145400298295592167934214542893690180312152088392067968020351573942790957551449873132324970720817854591156452927542993157624735403068171744283889075119550569802131045089142689180009988932349932682595882836623808508536553508484,93410510449968847966144219873486397567648536298748975172956732591864252462203139669404149954694934403734885624417263610726318944777922407921513368987231871479580205484431653075343908590049771649421308521560533167287494947561004949964841292381496275934808937147907509252412283019084049,44826516818856603390618840911115414003772099504790430466046404704719111147244700496131901917318293684373625856637336266311974796727420267517276394792890149516361723005756565047724400549018938043734990496959854141902256233874373780123058807462541882025622924946440325294331272120769312,20638894359312695932691792792038614795414565846879532611319991221397210144956390448308936230954610399520193481757325743979358409251921030575033939052767610077664704928061396473909899966015858698647790148354161905792165272251304150683817185429583937156758504688992086364578477840010376,6976571326353520654518464216103448218136336800070476510564237169761285799011642650643917409480213350250445987349921595727440922567453482356279566017335860961705512920737321635229255796644535340633742992252151246399558577813456148]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition100 : [523,529,541,547].foldl update row100 = row104 := by decide +kernel
def row108 : Row := unpackRow [4214942260778499290218352959135995160034460356577624938733827193902989028702541761236088245377164777191087814366524474931511929210125722955855536469009958383296035699928006916486497513109144844712412543143810504852428519024618042200076606486582146440437325577443058574968035491470517127680,3286986539119754277166200875158093336729519689682213860047128445648330773059659846479001155994654040438252994276684983002771188379503291662399973015285375119498953184188145076408455138292384111076623274348705008612587461160482210392085422158315699045206165360476148675775247445093552640707,2552038651119471482234181581436312492622715256792805864243582890766793863124685758810330427847682622725822839550595806161772206382124893631835080507695492634280874069845020321126508058918027023705377541494820797450001031138701200253223836512512051433732233217137249040005064988212178687218,2053224782520784609330532621493540104957767154119042265580350467383293978924992348960381905577780752508740810544385468146824911297098208688855122400093228173095922083520392649121779319233947262045550868259938380234922092213371855676034203556756990774346288698899048104094092776408908119381,1491452792668969467736979162028594484146187968161712768877577542779290884046219337592134166410673239201638248218180552414864339381247295814570272487990208282928285156806489346722906194055813962851313886332705305483464581055480282687639465400894663773839944548351643565355157260069077951161,1092232970791003409871643713945481864039928817125728634741325730857599697983272409977728577131280917283268273177600362485390890131771819193786068733060889070449270665562563126716962070538757721004325420589162460999114826791113433359939407206980010453092978521868519823314437841445131471791,591054623791878058853253027629262560611319823272617576604705227922773044860138958605610535967711312438748140942032509139568735475265675977594336616930886541368014527419866590162650459629631368682637515012035155253840078991262655849189877663616882194610235258903317345289143802675852261228,396542855596287947932206788007008754158633779686929440839286940959740730557863883505299746909437938049226738550610486851416267656072566297533850005997326388888120974531592887526661061625426802662376485006405342765993377663739144318305980646468330559321543219864951647033757393443485913184,264087142021624110753242090239842376739162817639219934419521757839302405424763438577199729008297567156872188938746226254123486322517292340872027770975241425716087403659758787341900661514896919494631981426403058703575433237356697026242064037175133193792077925133787313892736291671675006915,179034848286854266553667655596248962404873385929243950375483819480942035275624468786483228980211290156993883496850842265976064610081369876944677915964922886642261653595040867856267130737780429094496096516922491527862732743642462833282826772279534189804153523063944024906524222170812255336,110500386296480973775045112266266510365889412386977797227294815226838815832062583660375360534893453418482475497070399188880881537298851231313549613554484205879859659275770592512610606632845003836337911113626737570663083655204524927779891255232261062044534433446461622076200183473730441612,66314283291132530514008254430005697262622864156448289396894879021419413709345503192011988945740442586477297030755995997875429019189027291728774472910594147779157245539949428352677619154267128812430981919568863542700002841484473952631060060217854122114560077465776881365464910196358611557,34462796765485607299048562521645237731385359750087095435456715085587511773699975235606433152147252611414311007387081155277323571807378422756047436051527999306090672191442269655205526350876972002474852889007046564068088894856773649495426489547489931796799176873521696486258771393650046612,20558771162634559303514538909893357683387590277014123682479697677935231495419181219569191358406870182131416206819766025765244398276102085414948073972380120969229304777361531284042687441451846015727978627261237414584018920043799387962751361468954127768676768227111346067401480473341311234,11953332423830766204797570635407480468420125394718011006471543837037894369742839495919176078044671179303155666603688374641402309070957628921554674488415216299941008489075601942484108226690342838370742874667713841982360655051934994250000874476397842104922956419111918153852776851001063409,6694398739025594930390020267361728456393433196798717791139691580761473017153607913540604524215717009566189170927478444183277414242424093895614216536135113107000442776815720847875285281217386595700363161619986353917972976381495435872646426585240882716748324904825198616577071218263291408,3585413415170067331059332005928425410438611876286934039781724057339500024456309771681090158693503779717467019908363737338801614986402909055639890680674176722753753067195696301825762614773278375828647653611982714709273766456350426389173597427868054194175899347757132395542385548560207201,1658181777115263464085894300633792605082213218382464585774590035463375587833782098480023788691354358962650633187169844894349905734008704507118608748605762103796798301613204623588386002984461823508306364589961219240734679058788252460316835247771877483783085742511311191946985082752078097,882526020724428955079688979803630549098225321675840831360811834059983593279276013791882513481957425211335837858773503196472462611239797847907494411782372185909770443029083250824491206219435234691606071172597087624269122587705979003863468246428035955506694399491752124127154328175779950,436302959449605970730710350016168042238819835895139467381026463665018721687904350209991789869667731621509200216351487379550573786823032050343491894685318216839110613519692143722764293229273546397637074331857142450918960468821170440554041946517049056737287514330854472904178533182544588,221264558323785276766348518095699129586260257290354929455852717558725838263847647879052955101767121192336657156122152399580722001121173607881450851802498654047178536835007477653571894389696978955601904087507803370636555833678160722490311799841586964851311919192000581034748473744854692,93564802975923631087406209398032624687619864434186433576139997176358640837309236296802825802916675950930961724455597244707900086780332056405809445985167152711858720762556883757532903926990553931053691969206675990780997210592276570818731640020886329246726910856197790820410595861348637,44899125066374680991787687748029685102135778024615185553873239408817514213095793994881916371960581885365080940402098310329919259276956976194641434288184791574561232406576660803924005570009037477464541698255641278977522931305933738423037466981421544078476932867564892672547158885407524,20675198483054829308279874922612475471479076575370588812576280504087479479227344905181855692188838757720784733986348917275121301865525405866452431088030839570750123585854678242402646769570474590400764659966964389784137671549676250127321872608816223403313061094901659096635924132400264,7000260872439652077499658891995460031098351024698853151288497794197349858647279792397538291395812401205062886861851052114935793605464395024569198280669553900615559297918320041283330800232427207984031841038745253982003680033899796]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition104 : [557,563,569,571].foldl update row104 = row108 := by decide +kernel
def row112 : Row := unpackRow [4217265987904207497212643823659253116539665962352484131193524073396168791151740282015367610391683259358388924580108843186188048298376341930284529533379018760158195442948368845452273039013491409483099773961921438100586777259985711563058937497037470524387983800049281355241453160280568285696,3288259270938922701001159433628045967279063809433589214630449092200040024639044966019609484498989694944155980213058707610975868759611986081366572906442194930911283408335420811871918761577543525309254889692940127273773066236941608324348372110552443701930636488740055634416922723608935825094,2553375641236868927169109074214723793884434488407205908568351221806874940809584529684870344876346540233419575085335389963658459234615293373727829873248512195096729746455736725544779805593694044926234088446388358864943145424416899695326372182370929855360519300364313191128414801094465913869,2054365303797306150616858452231346065221555138488764483457789473775678513675719036695276861111249336788235519361857261554256688660486953426000064330407843233182642913528395946109615044460036888117133585121162106133746082218752851162189400282774990541265233191101479334959339154217545354155,1492644430151937556351870449524096482577599855410089534704956086891580706843942076764004924505884137290235987759156681870812216674629533588114114648587885928912620678928210523135343438727901139915342741158746553880522662466670686680278511743126202806439216530146231136451689041729115952416,1093456610359227188856713434322665242897087939548458918092116404072969322974829713102370932009928315420321826322558872321180913453438333989594649753844899083915906340245183709339078819769693892353302106250243966350644626309317464376344687612075758033520087571900760520294736596093217919806,591568871704956693284279030953578269579908973813843691967179578662698300357714235708403916092077077312360082535630516852798279368566036446652171770581521295108109991502179816638396989977935887394306322472099378796018162511698887015977972299679533753415975039718539917501713821385194805803,396777579908510286297354677831849898897808707188674268898496306148682716198519690320281725373727907767280085074632258886954100332512284871966971750042809209471927941382578848008957946642582812380890899687164826440105210363245823673704872967846329248796890352922004121560315127411460311471,264292278472919175118077765690430048902609388686119186309669404125204678679795835686943397064082833992723259637859968509580641975350283237918393087794908512291143960692650076654843571477404241975794243149207685110322789459506657821875631349983686300740805814522608517860356243508560181131,179153036361737236439917246669060874045057969206273991409048350400525744730721881676481441246599053096867038158180510794491832032498217858797090298728613901489501908300004371916380452808838096878975092699314493136476326389151316454657141069206347218898788973727869350003579561438706808157,110614644450020326289782451204295978819312246571020711745074522638462651645898419277467732596336093951011385982364865330609244201815143350290892259535251250370073618900173912293790419846979422189428751815144574336733836631896560087425282368485140043396412437408752371191993789497224165679,66357984380113276257344062694440735854359882874208826987981457711129828975932589172374634952561761718851136647694489406979728934442068934195235512164401725323071003859270521420034013887774608445193515469212474253502328062751667278209285004369324651542294938127727977668856428279380153181,34496632208832420998906176661778352180108592633520210076178405770264779416352123222930310412332131222049564228753852816124245111715672714370770460128924494647788292402737922059591091175092438944620242802149515664039441337707236844717120216094823839138222043214128001624911057528127963359,20576841540238144001186635552384004180568775820321366238565674477543994754824879779775073449682291132265157787730072220095894588848421605111873840839177024678859945347907396096639005605545294423319401707314842530904622142929593547884882203792464596039156344462177057519073115574704783812,11964958819467079251803134252020709451899794398686168259213679527746935122850526994848358931010660094409150384626056766700144810102094573780340984175017322316185078604937977487826071407128018892782316773271877865700382405973816795562464736486308090931640565475090076053952027794557647978,6702185973570784542352398152400128009429101182998967871926889763724731722482782656342668832040859408399199958199728594978793665851957582689707972074257871777440313715935193340118335596915908649793952932968767045040548034186985744162395453764335001069009157408428762736675584446078876312,3591258379097546357615361229704211794665693085078019347086082171292067345291404763602029907272797435871119949098856210926615944323766753081008398994614508033872962055803396273352164283470697445400782706706521989778601158840978234186647408523737979448829756854759680734615607304457326524,1660205732015020063249755595520070394093909929194534854995109977966608935106040720993622448947151776737680813893960463742760852354974748533156611819434787316103921412393801611146324468419608648796077721502423584328608149266429441637353564739260590409433106524464288264817466049575523151,883633296499037374935054529655309312227752844570669077430031931209107078975509169350270381061479379327602883227650022352323517068907605557486225347867557068353909916180693002465270077231400748415134950212584175525297530374114915779180595242060523542953075433885851789107466420277616876,436992737800976991666809626699447189044867081693599955299890522128413381080672310987630643236665146617708922161345611124039360881653340359325786205668613060743995100649601391408198910457202655294011048478828731501581117938596381223558228578470175895071442590161885023887118281153256197,221627599561308043072238875936778465880711955106012928014040056176111741130456894663832496536604777784645054048535092820278721844201265136217165253011386235646397514505647577977014524884647837006323761022255270708145849772999794901255181235278314883431306274461882598903688357696540354,93710019470925975439782709304018392482785594452406444216774589472920370052171686281539873390851850332055232682810786002192080364426716172191178762561799242165030290664907919417833068701305991028420638944900582585814549134960134686891996648482319850855888336160243819739072747622383913,44971733313884305880458363941002318763940792278735639084477573782040337051862298893684376109118396391703386149651500718298259916640267362048331396703571650943402064679099231786707217623294096543041482855382445723313774912187662287278726800071931738109571282849495214457293830317153064,20711502606796962683867957053186336147543587303861645013832569786777748813482888807655707652913572028373875609265517579429800677312630911324661746890001840092799409813147212595191341906554255859947627553659306510895852801012154167393223365439039394616102977585134505117937628476345480,7023950418525783500480853567887471844060365249327229792012758418633413918282916934151159173311411452159679786373780508502430664643475307692858830544003246839525605675099318447337405803820319075334320689825339261564448782254343444]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition108 : [577,587,593,599].foldl update row108 = row112 := by decide +kernel
def row116 : Row := unpackRow [4218894536439974227363004002914285039659599454453018181380706274125970886935575108448837480916664502941695811277982351581402910377885407983020213477911329169949986234791525841011946215938812081429695000614738175852291837671109951202005748930982851533897801444868072367664120374958225017344,3289063606953440328623907437062578560075884280367033998443338072233351981657251893727609062671991776696893530627897191242061503616882038747217640146062291557984307616725916192180388454921783790045453312935580784210702143071623726299571782640420593023501824832190246903642681597684713640867,2554365926972439974399112364371558610097738390178069686068475628981360606852333412538308770919570704970461327035279811625351861462279142462050377928210908241567865144805464199598745380622368914561550763602015223942166305698846255725435305000784211380587669975629051084757714178549854143901,2055126864478032047976634647673691235962211521777015082229923204525355502724347234882994240495654507803242195844217004546489640335618254577278228278190807858833232613581532442793575175921994215913082640891624928379157418312723974522920063161404645017658965064612008637339508393062803583659,1493685251227727654563680857368018209142126429144842185074485068754211187813927826997629355517257923199137654554443971155344576543243466143510024797718511168136286982022726484115624188358572891083582470212444125060531934329511803264674611926170285473071894136152146970280657275307294514796,1094571292174734674223956742822463336182008386071968445513326100784496096628467109362220864839771327934446879124434033896075724139128102220062482995247481777792355399310936574312456835843933164089986879112780868923811961562040541953120337950261411258570383331019288202923231660628551282587,591940389955446042493390659229587782450855144974475953608172222170447030810395836424941383101601963901326265179189727539485699163276913359327090503163720813220743413030476551263110677110483567892290882420319550759288786107374872194676841039751826075250387339079929014564610075907496961220,396949125969302781596002349005328352184480857811618035959655446912290725606736195678685813347766382406897195139218017929341678041770748490154627311548904892122906938372693450709826884530433492309584086913247349329049281008875146410110872760122030705961632301665936681760653168594589631574,264443158411228132388409612587213943715797329266998162146030617997617024544072666261007735826580384981306175984198956736566354357256783553723488450659400045694745663275346376727981833129815069622919918424827078684103611270935509526484241378698947942232262916761812452632974527315444033870,179231598485540435958798166082408426288225000008764229634569647852747863435843868040522719427575456143553477858399779883530792964234000824725738184464813800448501034718761514386442812481040396022236832733707210280030785720663723647833279426075020937068346269721179069771493254657485984976,110691591040313518355884836208870080498761775439160268921721074892844998387749321395643452709095441095895637853974311971695169761754012596684881882481543381794272165859130900905665817947525291808266642021323580015699321737125258399306139008589906813698097639258379383505471868556861479075,66388933645619707978880863003683917510358417686706065607656432255080322894218679095361927773608686345795364657125358624640751569772302286440016881845122582295446498056567113180631653151684002471307152491279843925150041503303676124836110723666517470605163125435787891778859592831698050850,34520547550358970974660901308132794116869244004410407719523911511174123329306418203902792644773297229884723753674574866787470338756316652626564786702179842387752271092503602694466828671701903045885725932315713277232249693187209648556334665261025825783872027678986967589261986348509906607,20588958041541873703276518149609770752208679698888186169095445020513249488067903458288233804757578267151443971181122180335371700647915452594980786401956866393481148551372617100981175668841004712052099995140822354246755473998889524756986307979795455969866632603537840522684067527588300539,11973508440614648932564721541575468583385726434645632266390739090187658430641765334301417634929954287182227361972839703432666528163994009273884582750304209422791380934964215734843451004487221691563770838665201899261875277467776294275837767573198632796250389027592668865677817660653190995,6707658820226474900534494591522664535299604036537797991981894395917831126828576555440365332667781517004660820760359387692885147282847814657462616086463728358659171794384903707593111478432907989058517500902402311315243142667815789488390303930132222504827688113796527879725788455234403732,3595061236063659752408178177140671791353672829899714014497243840005478505214731648169189992323458077466410437679403800006869644240170515699885502886388766057223549408129649430024100884827026160436422821512020526884880732774450126089572311457492782653898835765646349855676984545130353056,1661666972996359412179559767021154722989652169724894115228000358789933732934198414410783887374627922821035943958510807593023122458819688906779965873052793218182788565966363266215334049637340864511200392949920405697014948616206421988818306732333917324378435430211640464541458940614153533,884441063252536518491869623899116608858182931636271882920146111602570111985470440886295163084376807500471820364091482458463332432159981462671561231323850891387974754526624649589196964190444346579348857253928695604331249822091863776387145949048067043740077663128281475737577518824300860,437519147595440790712785040845503828439464933377354550199378119959665195670117045795619031725761398993424274825949648033055619091599410771815689302676710173696595339837220989975993978964367217031591731578875246131008173896206090334310855314080306701809782070823046445201468686688394025,221863576365699531713594008148897996546963475434878278414175624721311133747765803467457928384459970894059140927184263026345062710876077870453726723905027022622999094254696596399131265569172978588222483990537062344455350901179219224347829610583232071868894478444981713352981144248815318,93818931842186186416539638271535850494853614248112656223736117113344467208124336591333173124010530717414122529898644285902938951571106925002293329035500451116516869137427420321671721526057940507057131839716305069182634470476032249817397035280111885527037903872595221906536213417836849,45044341561368572631634528202150040116069813735717751486990152347420875720363112995699368363525888807319394248733384581826558063330039014375723443384203916649199202174230540788637404580532467784628942728030227783509176666140721601206589826830593492089131706261951306328929910126549804,20747806730539096059456039183760196823608098032352701215088859069468018147733295858663203780117318236181879658806459511193949750657516737488357770230317972945697978560712867096156435385173441480741357486188922359981753052314413062414623642878708639647850452147872998012733732128033928,7047639964611914923462048243779483657022379473955606432737019043069477977918554075904780055227010503114296685885709964889925535681486220361148462807336939778435652052280316853391480807408210942684609538611933269146893884474787092]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition112 : [601,607,613,617].foldl update row112 = row116 := by decide +kernel
def row120 : Row := unpackRow [4220474128864847616618248659285635066285625141701030523842121137643106356049792716391728280983022997119467736531899869528401260205632116577059972388023828428905729416943379429371695080519226694263929384406017834737303247935582116729397955821723800137343925667533623513589766398243778513408,3289845398107080010083617736692417576271355876429209920210143946519799856726460769202196437662108528895465733909897811498401585914990897778761124845517652658372281379895312593354016566803996915126251959348502659414336953630347487780295676096725050273275190641095209098710447867768648703543,2555324237851022500412264140725059787869623304567851483581970207040163814677190297644583122910239281565007380484904153283103842263626383033990573083361483447541186872565122966641044788523449129542659433649932280987451884077382109540698492811627226309982042015745633111833368606298024148800,2055865099759219027690341377460281760839078178111185449799311891959449979687203508084915323859596032787858742320952730434206950358936445874240915711935330198701982659871591352970116028966812788846668337026167361053174417732872357904082696252579849412950696716275968047455590889431567603282,1494690603174622677434916370037164802891571378941288229445684420750222983992472461634697118947840795933972663737949594708606550355459050850704346167001021248683935999738796659011254358704171684036499956081186798008368566399539280785160743369240380853928945128221441001745458725884365973441,1095645966845881954824978145511185907459506110991444056210370072739665999855487406919704102616155171498627335687727269519331443103525334554631995488117352837263137973383246921030382484196757362641463871293165394577026343814480836771467136157145540808069715239751280848822894615640591207399,592302242232983706576954785698172000957961461053928143811160643237811764014821179893594690429350156487644903704389582151180166810801344758312795186728329988912476170220804696682793474264294399133726156054707450869051168958805405535049467217296738916176219415532693868321341254206667993201,397115689289109446025464017231345360412149220384767171797837685229449694026749367987735594838406154732261736222595653028113985981772967871060798955820260600528933656059350929159298683578045830365383241003256842104070008102142645051303288897946392430887235683699100293011546464642340814190,264589382345666417214622622122526441388422715887803434561175588821753195102020466936517800354074797347058857035535334577775923035961638837183354458846567186626360221085944469055977401045887527717763004485133406499188945625921111829966237309424341864744477968736331127934891810311887985044,179307882525578055864235649268594880921611539623651896101759407683523732690027723692724523720825357855548011294418247970008133977105675618491852783184905242161338128131791015259494416202387535009890518324848333207439175629697127671303738943851291678026293502927568502858470179376527733579,110766214166686901135587151643259261079221533716548633552766112748824675405053298752992320562981888017460834221546370726897197840817560375077892746801118855368829960511101617921954542195324200706379487622090287063670830856202182745362882052197090445101437719449947462773027291599009986305,66418957155970225042015226088036554517453320146109636790193113768293938617250236433930077633718169908475057645501524503624595480658898771878200673979874820286876890860464234545729133504957948749850620850379930070596192256816273987054260897416831218155769767967260649593077344665532738224,34543745885441284160460301188486432081293436306139260108066944260724216855575490042722376021570438290871803025936911412675970775354303589886716972612793296318592267211841023441041881945696693768524970149914289612373664165206421604189617433234063221138950588952334876688066804221066038357,20600720577639033077829395878612959794403657816661632128655298250500661249018142892877240940022279481793562199891110683791247063387908812261737376915968905236319881314522745089448407101688430520570312971555354781337737099914371585510272411823709626515072348698360847590014024842786884619,11981803932895820814597251905165448642824248124884226183764350852415568859989597523623750103921272867803898229166673880798018996168717881749830179449423187900712458629094204836389611736639672976882326349786414674306104461179725257763357925986132588150583221623260659264611633185173553703,6712950146263429233701156108060477519242502653323457765555222951565999908955743206357938498260071172056426911144980719363939363618714321596686122855389319684194625517854748182816796087855007284202405602385553957477750544740777666975486956400721367457295944836466933219682888300262031479,3598746104627467517617833467897857123756516121299521458997260842907161136700967173186751183950375746720906835393099472168810468850878911326817252850737770583067972774591316459131635193939938299117294755695790402463260932335845941074124825979130275516062569325246788271252380839435604852,1663082833823004188964874622369150175771638712306361513926091425597980356242927650052983245511057225994051500583058748170135751304909668918718089569556352577246759671854134914910072314042506770055341612514166746698436414516703153166735891247097010847665419193911849646532800165385082650,885230677944164595360890677077622312031767676110706869807375384365343176357613100040967654764627372095945488912634739444573505900699543600463047743430211812252175699574786585932021289955279267778106929931698270005121651092334602596111882444811839580091837643191206227729286970879385993,438027405328016617645977944840341880221455284221944641324540572541033681915058538548767888437394301478236981271664486519985174712171006728085271994572984187714989050073253734553750378419047269309468175592688286814478443109605642365723473288726227606805382548586366235207301587905092429,222081401108219953667170843699663158309886252919580822313504920072654221794385009811097511959991587789779551083731301281652383203844940681196364921922527184213522294286711972728188519212888634605717817254107043088053321978451280864311109617762429376052290633390814793567886440327581418,93927844213446397393296567239053308506921634043818868230697644753768564364076986901126472857169211102773012376986502569613797538712145725830922246234308153818451986078077079765665190840831333168984222533434966753598886133633564214405707514466864357255532113954561982512010849536721209,45116949808852839382810692463297761468198835192699863889502730912801414388863927097714360617933381222935402347815268445354856210019810666703115490064836182354996339669361849790567591537770839026216402596883734661809354263675822548786469988310385867400586247214178835692434115480525616,20784110854281229435044121314334057499672608760843757416345148352158287481983702909670699907321064443989883708347401442958098824002402563652053793570634105798596547308278521597121528863792627101535087418718538209067653301971167400114817878163408702122247421727875625273949972431113352,7071329510698046346443242919671495469984393698583983073461279667505542037554191217658400937142609554068913585397639421277420406719497133029438095070670632717345698429461315259445555810996102810034898387398527276729338986695230740]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition116 : [619,625,631,641].foldl update row116 = row120 := by decide +kernel
def row124 : Row := unpackRow [4222002750299958962250532700549339080726854794536416795409786169689116434105099368119764607438178136748880103759967071994936358310205445724907295735278979032975406132053880086950167194333761969886719444439852532374202588559794328844791563728141054976774073666840141673605463479747606137344,3290603464515819525902996333988195034038680143711314450406378462917512740092926701831185896963530378896151337011564077112941070271245894844099163979455516880593652234682437463863695801398149914578681521962564927815668261733926916568379255989930535970826506725912695826995004920166782885398,2556249575509213021756285863285049997083608203322694624884455317571231858473147516303860474583825153606246427218558096216945378368436184652164715281557496331811273811056737015499402272324172843864476140338617303575826214966323256619407625820048582793271456298167649499550029847763567014056,2056579074809680163491820052103756028468194432253296239112312754378076026252719904085384047509243338878209277657714874166287831086342349339195902166504331189248248615332655582031885421924887313920584379447896346884676811506083385674135878094263496218753112881772382596911565977213755651719,1495659641921744783546057182750633853362268192914851777521857019936459210758968677120636302660853525292887571393826841118635353595078526261808382797478535423175326513134035724123075021433290058764878967629375552143917299376634233869462904777386654764375357770469667235764741795856025219274,1096679899214162280396984898778885989209313468822692773748789927625077283249611405978559653584124482786159948237533184911866174378547537023753944017395798690898135004211683344615878806538400614785969214399299335262269431362307399843483563737746779754109328995455331591763732324375325239224,592653820443496801935830086233322140145253990755911056120956982069614169872804649711423825721624272095979014851772828632512852752260790750926604158798855214040479368771529776546381918945747599216548825749470795094539430688031259855457866454423655662095629590653640276970163439264804764861,397277042967156781366879749289405605905533862024496249662111633457816243305521818851326664805340642364306661369942610531022767998935011734019437717438254518851236386618263797495318364009751603001830770828118236399851083417453646856319338546365084522570631686273544744605753841335628281057,264730768755615234402713895795881059774619450522321262373129773998781488304837307590822998408507141725160322948066375727183498953771884579174598430587676417097478251570636504612015315823866118136346607599236464963476702745193558469483907021704691872020415593643939917966233678380155619406,179381788645509788384021816916069321997372366760518334676869427570614295820729052143554685456666081170078017719980740518815911620440502252686141604424123385747727775775060189332339556955079237537221163627619965538268786851615159120971498162368654785769192150160155648759080405875383242949,110838404916769180607062640023718240945978285177917467885593603390730446053547728488554845561810974307119668297915369971369056186790729840159503787137187860878610609874438758770439566579574904104449324455645786159057983876131734714223157433886325348251893019254668702507233052869949903939,66448036759102914116496851308809719196689054335159892431791850806534357002756053514584569363163312856412318507466548524063970077546498553874196619641752825271727490750730713297244445663754391982868125261679122604151307976994769232394171153036649149127114459096326152091950373089086125568,34566199985986528598135182857107537153287680034942994731291931075191096743126675913178696496710294700519162505240891519155799441433418378142276623051852612741236854158849540019625846642751485811088617242973133114157494477816471581230254814748747365626289842509054498703497643259905397198,20612101920436773261251086824575918061345069038133456923861611677073368547855726542902984816395487333603239148059917498246099213832454312811347708766939638802712812886832258153080516973224713917847724748798789854205486143570270166841147802737633924022589859472654308916186117164286071027,11989827144248723831212962790533205828068511194214119113094134084665977906979279477152668538098360321914791462284047278845788729088014278665399428330409588271321500830332324638918882536426103043529415534023227838103595658410377696297598401535523379254013849230609700552545721530202211556,6718059951681630636427378488523710074107935061044597800980009304950471450855598139684876078362524542344111074243485151667601832982048323277901372889582394736782498270271038479758037548116381369178533933612789093353375833114812172106581193275867477564522168069908340718477888478396777279,3602312984788969653244319229773808842716284574677637554451074251684374997319103215009251502337481531519893713937823600774122869428970105448875521620501665600761660210336397604067768315643867201362950537976616813268193603688394376046776637778805691464426826886701434721275124688636908854,1664453314494945940893209863122081395720652406863092488647700422110213947026197986747089811320688201786056694449128109598483705660113837316444591537846352476315012661151335420904015813909700880727061221399155892820170634219199625981413262406078276894137873387956172656741518119448877284,885993064542986072198220668658197619698310865585533756172120906822920579680308696946611393039426294585793954081227329530862489603854999372581278590537256286222889460217781821841647847379488289503773933072423132125683123718010985547722925224818837059562496810217957380596045539073728980,438526587029640005810269614812686911243957008569572369999656532305160241751533550473782372250399002759285603380444380206786020117468477282650321829854562928603862786917450847760547055531952340623284529135439240103446662205670836102224796807230180561837405214340062951776178353937128303,222299225850740375620724062644529477920764003694328187269266394905109096896079687472343661855855558701182175136380094715932792467279925427902943039242438367947628754144205475322366557333029924373380024828506228899710969862028036347281147221007807094183141115311398238953084383462985470,94036756584706608370053496206570766518989653839525080237659172394192661520029637210919772590318980471300608874030223239986238227659805880002010397305424997725797826614848296316094880712581026419927836811632078072884968113239825465910971195823420813172016730661471484980147883805262145,45189558056337106133986856724445482820327856649681976292015309478181953057364741199729352872340873638551410446897152308883154356709582319030507536745468448060793477164493158792497778495009210267803862461942966359981154767925844899215467661367480485914286226438106019413582781077265202,20820414978023362810632203444907918175737119489334813617601437634848556816234109960678196034524810651797887757888343374722247897347288389815749816910950238651495116055844176098086622342411812722328817351248154058153553551627921737815012113448108764596644391307878252535166212734192776,7095019056784177769424437595563507282946407923212359714185540291941606097189828359412021819058208605023530484909568877664915277757508045697727727334004325656255744806642313665499630814583994677385187236185121284311784088915674388]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition120 : [643,647,653,659].foldl update row120 = row124 := by decide +kernel
def row128 : Row := unpackRow [4223480536885772424050702038828641882971580816955678923284002032765248185887362962842100532733987974714368002764160745129367867606210058226909744031662063240911737458172334233500886509526897949789394208783906109761029799075568364721353699670520718032407389342705908528517377448523037592064,3291337697267288283635353945584844431456162828150069860216889256638338321869583786832448367793221183812065226169498554717726585718621946567892412522123739169849236117643478181336380694099492882112697045443173111247101889513430704207987920541153806829566717059524059840853896705831356961608,2557142239456032106733876294052347882580346019419745285311530455041403440775332702508256669683934555360361479771866770242122997672125170914689801548758397812061519715814015778265272043347214883698129393412737222128055090151816324801444319286354049823190681765455661749141572329626119264732,2057268871313694534492740696565559437654815553996731634304120472420601862188957172129636562679856946439461317018239480900752398586130696650824789133195546166658375677962055624653637086348247760366644515281828848637345155046025321133303671862244871705601078226646328140463832386008403104597,1496592857574763874649660982422284702220348692118527324556145842434995704130273791026907761617374214903741082742392242535669902446396820601362251405781796751713344972170605401527758726436992929582745869770249723220914095375225705295013343726154360625840413348004232481175718442152519121227,1097673824438080659943994981383223310554923787886037196982911810893145420054980916578107039554891478215520320824921203618695098765837631352588035662080994886787052934967408273646854803220744191757157264339037857354543372641074082165086260307806215192546935919533871735073088241419791581896,592995033826675998594714817486776751392080801736727765835636075241174568967926527447736897718016323046680989638348028798430981654330969361271159798687298379431977344275307791993259517291400134941199434828283720375018142495659164459515567078785709998526529407648671158945361344862732044628,397433168851382891195424256626512020811343493260184340184299483646511901721106995985368146387684488082273301386828564242068175974839990940848107157752023501006568691491338866043722531619525921113354821022271821621868084244379581794413974304512082754160161040126532436173752863783174630056,264867363021229219355840388495711476609463044636216595636160364960178760652358518396430547564064210578552194498428456295381520345501718563036371487495889931131064987184281888263150292255295422632178917521994539429644641810417638608547080101691158055373444862088752700765119053140669592953,179453316845335633518156669024831749515507474591316747013586624509912956053126884419764112843473051102137535136566913100003711675385625346872300941966621027955558745944286538412691411380899273627236447782832721874577680796216088206530558158634352953161074386440372686049752952403286469952,110908190518653129559492999729269235265708679112474378939870291530932290114232149832992496731873452092736865983073357810522133224470406587636630727350748355795031488371759783876301598682251320754454115532296291388171727659420475012087994100998766641034588437839792967075657292564430319725,66476145226924993960431573605145171187737661716694540934486107245606777011880711360618584309670909235238976555902091552100802943821412258580328562079807656842408344080729252495983993408274224740192940051191640755774857621107188036709057573081225264364111724560027326954260789876188102925,34587909851994712740398052356842009919446485895780678554832694853981808661694809584631555646462325696162664651872295916044383403061902991949594634584240153824405368799807817870277578875092836384319008750229423745613843728716757580817148386430574774494853860101146869975718639777366628123,20623111145966029786885488008031289018201922662939010408908034700874135672074205329556567896971594531181722557628575955540979296764907395906098994712911552213299472777226105415404414061400248197017272940611720157186579682107341214133794355496404561394913068364802145877913478530425935282,11997596226735220596387102834888287747715885524220383385094799552288600801473820242141008107067691588455606703029748153232258610122254874916641939969658357824495111639124732601731057622317219280459069820046727015040213964853113202449243047471064993143906476501890991722428018941289580428,6722988236481087561425675647960236398767149780393440224357626603836290298479686212047128057168190915752309301274967655256641210164346001789442423922336307720897949890043322574584318787816414974294524364181993109372335780701845137800556134817542342734975283164437518733096387941839635950,3605752800517213720518749973149959157348769462326782881001554436994337689015926169407674770747980791232263891761570424106511513048897359626486819366276081756133239812547839124012561021428738067207626754310828669638969154746003941770422481245251086730738531490424248367967241616520419049,1665778415012184667964565489279955714396103211031953716914597373191857326608906374047167473561624222597862681772566882862829241830304291790607488275234695581703732537636997997119806852724809578886033293266158008831935317928381371030481299412441170505670592927255482375273942779489950365,886728223048992496291361427996886231302433920521365758326450871384786915312546891764460791706541686288673956392838415280571428159225938198549208007720076776986011080290517743600608130617502524551246448918806402991842348966823599720233603927295243312307933543959824001426323772289458716,438998540638456793942878095389067827476779176247821339750682855251597761055509471927538024255545898324769495608926235112697308591434044462666822460827035671448054914760841719324700179556104063933282260264879064664975502142037040751892956354344340627189564594272773052733182858672282511,222517050593260797574269409387429516814293412232404748568187071786524748616810356375263060634552135354485965489595775709475069960611497966109945946523603583611686056569443913087305342181104233984421358678166100311683320682708422048609515126738182232613604671373388594274483976880033554,94145668955966819346810425174088224531057673635231292244620700034616758675982287520713072323459838822996912021029806297020261018424143243463014730067716791792843920218956003879998135065318226921107858311630358475958131128710661883765678271993074265152699518251538869796349264745480519,45253090272885839541273872654916019720795920707972319929519002717272721580253004005519093855297583849879150731502777670378673849924954893564272930407417227471267232269240877341095795735390682719493432683473253042056726826390312571929771180142557365649763427732270955957430421005802290,20856719101765496186220285575481778851801630217825869818857726917538826150484517011685692161728556859605891807429285306486396970692174215979445840251266371504393684803409830599051715821030998343122547283777769907239453801284676075515206344451065748953161717713022971447897043889032328,7118708602870309192405632271455519095908422147840736354909800916377670156825465501165642700973807655978147384421498334052410148795518958366017359597338018595165791183823312071553705818171886544735476084971715291894229191136118036]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition124 : [661,673,677,683].foldl update row124 = row128 := by decide +kernel
def row132 : Row := unpackRow [4224893620447011085587707585921415782737584199798415425006150981735665692391491981801878843478889633209931130336728845762045505421623608950075809829060992750514417446738164696138664168673334143899908006332219994461744855786125416516813564795472767314478927235699553346771333968149482228224,3292041035209411101384689364213595624422455799660800514957580501430292489250944481145530151673099360205471448084051884559151893647267769419208689257115710724244580232156028385163393159559157021918618493142816215497215088742356255063935463462816710053979217192608581054483409508125445896936,2557994070339666623048884522575741667394380102739137934533954313520444741471051370833337163972575615121040645694477356905078234088073992756347708742410017831664385705320481265758186682449199338539580836490720050175767648060101544591607426591284735458555890248678449995133517308232619145395,2057928045289290532800926137327101062754536809080522415315083424118246610890031143994113358968934654481825946753386018017036516088839404223541008389858888692148280583442431605490907725060584343290300610654693022826832846603912935528819564596625658071500171118612054018766208088222193134565,1497481927413309868964126644906742228240896090092456443340457323567951753080052751603160122545266596351563409270444360083605113632035081068804229237581624964000272662664180164004794805158863805877928220955007295182178785876196565815651446739296316134806642416942760140529567419039755403352,1098619074908091562849890136599352317319278804851414915914157540865767527902010446311822353928347153474330502421055946806501008414090407531821129690437255288320215478083707448592959248184726974739072487925452965510247696460647786879165970575428724933011780465261707646860385402591776578545,593322515175042742911048054433365609920614239232314396767558336316670455332814443501135149301226599066598387553056342150776326508596143453838154095899716405095717685558326547858205552175042302019381551329635366405762740460519874577550754240095692557461882186011113074777847962769128854816,397582569396682710934217214180138240810518817211080610099296740964101292511585267730684599621979851355326570774560823636059031619093905959898343636968991701857702557185281857376763606198458128201700230162308640116881603324560365814146656307905551996519175558108078025202793486400080944702,264997876346115179777956345543191982516081408554949168422780813668355840020771950821961076500227511504905752394713621998549414697663341104199954864895406543879293130630937960728663948845743995195299170220473777042793784934132985771884051286796746018317816948497390189819393790504812781740,179521768270673335428635080238500367151663197999455421645202226837615529383212719932950017688257956948641664502984121416500276495584945348582043353015500885990117511603571719276462633558421931276398198138022183013346439262139537986737047400823801600407731935347287929798447759924260685941,110974908422080217382823830971806235151883785400341273408450914185499182573577568777371512000642061965085101814408898767131452757842856708944826909737616221935098332913179467134331220591834555123494313751020592954307608526800525484015219299582622804618597143831656578632801907526117100351,66503019354539190410733886864043196690936062848856827119087963447392627062230423235731621482424139733251028755880016762081261302691469547165004765340834335735434991564154903145430111004313867756282985832423918373015647343173348632156973888644994482908163846751049015699332433840229436345,34608666734754217887789292295509689440654176297773842430164791161046898489796949811989841854246637845425431571701225529221213431815519026603144896067336731997732305867763739407827773631025789692365965646039659780741537552573228292226233831216648975943398525481430330169457572521435159599,20633657493917405057731130498230904892908670229830930943239692586382671304102332145086052900190321550196929580311548617534491150915667712710207301154724551886086402893123954802316458973971520305488867493693024174463055943555944404017827524725247641067502418796306056781015662597078243900,12005020420045930418543238809780270634398321523917746790186939276795679037989777612527330845387319536813015581607356762965750710699859047663743090061685443707230473769640938426113734794795135544768652410158135770245339902416808891316274126553786023153264958023768333327083573163736189463,6727689620507096983839060099573033311229235578745450844690645835705217564295012476794746624797869855954587108130416828769124982996402926577810272139115528154746698337744631887027692692892374148509613117869043161790381846922401897996537289066586373972993254638941499671043369331296536701,3609038323719384666696920721380503473275687536601900121881509172444717284630430113821359883353247176638900448914910347702368534768951391956284224141170133263889387968420389206243242588481987449477253887479824480113356299783721528148815419804351533233385225372865330194948141563664439430,1667049059343776384122546309666173366073603245638189483502900646657794773111474159751309759684556160981383013111766815155784121666072007319267750501779426125667520308396191346402808293254804455050103823580308624202655832619825566279562476936396109996637633705798828641866891288989932608,887436153462166962215308741603838591253677998196909097583974045683226933918638703962838880446361656469628332719029162588389344482056587164448813841320329888250087344372849097901752619926092985155267609679236949154353977106177870540431281307380207850569840604051802972899254813547700833,439452342185402515387684662698195532654207090231614517145016955953638248503646348609261195305978714217939302612976014173734582526746250604636239758060438051493185635010345735334183113307580466871761639244103613043287105575917889751519417050546590195514988845917919936382567022334122927,222734875335755861390320244198489980279313256606108307780853511381273245633893850209291115573082664001780207426690013965850585307409112879375270013961534630163626074078981519821266820907624200751900502766764819025892863972133681696824842966534942492672617783660867165645314471340576548,94254581327218577611069183497664045106567029165233202694359727344165275604840075527626105672109893421675065042214126710580890123593556261317786299061573392882571484308824236173489616852977644585293983217427085996436129164297517540355452700974068176073097403915713818675138073341215051,45289394396627972916885571391388722548932770333535630957473433137866613902083137357601512706748542424834694909083240956217852729337909613001986992904267439454740395417206183684504210008503876123228400642008091315303744727202532953921697463281033473823568073491179377177505906137504562,20893023225507629561808367706055639527866140946316926020114016200229095484734924062693188288932303067413895856970227238250546044037060042143141863591582504357292253550975485100016809299650183963916277216307385756325354050941430413215400574026775040603719158108121563769611635843402888,7142398148956440615386826947347530908870436372469112995634061540813734216461102642919263582889406706932764283933427790439905019833529871034306991860671711534075837561004310477607780821759778412085764933758309299476674293356561684]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition128 : [691,701,709,719].foldl update row128 = row132 := by decide +kernel
def row136 : Row := [(1000000000,1000000000),(595047909,854217325),(595047909,719570771),(580418121,643042337),(562574253,610028899),(546281843,588859878),(533417246,570020440),(519226704,553601185),(506207186,538600388),(501134219,524569964),(489054136,513926872),(478228789,503713221),(468997530,493157917),(461778868,482862880),(454022543,473837256),(445871589,465649476),(440653423,457586630),(431434992,450511626),(421897377,442959475),(416089650,434468676),(414290437,426668070),(407937714,421359615),(401463036,416368128),(389828774,410700920),(388197872,402581071),(380871733,396213093),(373503024,390171043),(365746483,383690125),(363894201,376520737),(362031341,371180323),(353677242,367662317),(345351542,362792593),(343608909,356052110),(341839284,350720686),(332489872,347240089),(331019994,342108392),(329305057,337577109),(319402064,334371169),(309403016,329167257),(307773141,321446036),(305762217,315356097),(303914784,311548579),(293001721,308996484),(291384453,303463186),(279661057,298460809),(278116268,291402918),(276362215,285725856),(274272441,281930457),(272367793,279447605),(259958307,277306857),(258673355,271315947),(256759785,265844749),(255022826,262201726),(253420228,259809319),(251892815,257820318),(250338817,256000427),(248919801,254317431),(248050959,252703027),(233726125,251165157),(232463642,245181917),(230746857,239631388),(229394572,235932169),(213982573,233610489),(212606957,226812792),(210650638,220582059),(209000040,216455883),(207265341,213854389),(205637398,211815795),(204107404,209943333),(202823991,208180441),(201721268,206518241),(184024422,205016175),(182989082,197860393),(181357659,191123178),(179376337,186799626),(177592633,184319973),(176385983,182296329),(157564039,180363405),(155953747,172363681),(154011023,165086669),(151778137,160311875),(150121486,157443864),(148353328,155090742),(146814720,153014347),(145105606,151104168),(143829077,149358777),(142411038,147661826),(140901506,146115210),(139421940,144646565),(138613536,143176192),(137702777,141694137),(136380130,140450196),(135166798,139392835),(112763954,138276651),(111795341,129410291),(109717451,121145582),(108191780,116026319),(106532691,113144722),(105021210,111064146),(102910153,109216750),(101635617,107522257),(100196605,105699063),(98991778,104027885),(73691973,102491590),(72570800,92532317),(70676682,83218086),(68282989,77413134),(65978473,74282946),(64292505,71818724),(62671757,69423061),(60397247,67285732),(59521315,65407199),(58052574,63442340),(56457619,61816374),(54550368,60353538),(53254549,58868655),(52435779,57194734),(51296341,55607063),(49971009,54341884),(47910180,53212673),(46600701,52008703),(45906177,50463058),(45124755,48909916),(44061551,47694229),(43362872,46733625),(41897470,45787472),(41131019,44904779),(40429250,43821578),(39176731,42784300),(38017966,41889465),(37194863,40918731),(36816499,39836252),(35479906,38815406),(34758751,38057347),(33337995,37166798),(32969997,36258189),(31606433,35173075),(31283848,34310715),(30326791,33343587),(29480700,32548929),(28627716,31748628),(27711790,30935536),(27371098,30089999),(27013169,29211334),(26141322,28519094),(25838765,28007682),(24963576,27395665),(23966564,26845493),(23680065,26195446),(23367433,25394613),(22364691,24731779),(21450133,24255087),(21178571,23639764),(20896950,22844600),(19870747,22190565),(19599710,21730791),(19297547,21121048),(19042436,20565979),(18778702,20132404),(18583826,19787007),(17573086,19486785),(17350058,19206020),(17105474,18682166),(16034303,18188717),(15000359,17810634),(14775432,17213007),(14517275,16382019),(14258540,15715167),(14026034,15274897),(12873171,14959001),(12662721,14679362),(12413769,14085143),(12197809,13532280),(11022814,13127268),(10834395,12829976),(10596434,12234300),(10343951,11680789),(10125512,11283187),(9959092,10996791),(8738685,10738427),(8518936,10494397),(8329895,9908397),(8117328,9368826),(7919017,8971345),(7719127,8698549),(7554841,8468173),(7370784,8253198),(7212126,8045049),(7067601,7853252),(6904894,7668335),(6743487,7493157),(6610512,7330165),(6512912,7170101),(6360148,7008904),(6247972,6856811),(4832883,6726651),(4732787,6594154),(4564081,6013831),(4414249,5456724),(4258312,5090750),(4125966,4865439),(3976666,4687683),(3840570,4521341),(3734329,4368258),(3597858,4219162),(3470544,4074597),(3343047,3944048),(3262104,3815388),(3137176,3686076),(3037431,3556668),(2942378,3444242),(2830713,3332249),(2700683,3223288),(2647490,3119334),(2585374,3013980),(2510661,2898632),(2413725,2802342),(2320843,2724187),(2285749,2651604),(2232083,2569033),(2130108,2479361),(2027417,2407296),(1970132,2347876),(1936483,2274537),(1854600,2184946),(1802983,2103022),(1742117,2042524),(1684580,1979540),(1632082,1917812),(1605692,1856560),(1514675,1796668),(1462891,1739210),(1409465,1692638),(1383033,1633653),(1323296,1572355),(1300807,1513541),(1214076,1467677),(1189831,1420255),(1134181,1379052),(1076019,1323501),(1018608,1275137),(993731,1226728),(970164,1173586),(914422,1117194),(894591,1072735),(873039,1038988),(852925,999096),(833999,963031),(816709,934024),(758213,909865),(742190,887781),(726856,867055),(668732,832856),(653107,800816),(636559,775660),(622989,741757),(563728,710489),(549892,685776),(534931,666201),(521363,633999),(506880,603628),(494599,580193),(482490,562165),(469704,546569),(459253,531620),(397410,517632),(387867,504493),(375903,491644),(364823,461514),(352651,433052),(343671,412593),(279505,397992),(269776,385460),(257670,373203),(246836,342457),(237164,313992),(227845,293667),(218492,279137),(208639,266743),(201070,255505),(193745,245149),(185293,235293),(176218,225492),(171031,216418),(165482,208126),(158759,199935),(152458,191351),(145439,183810),(139939,177303),(134312,170929),(130094,164454),(125167,157701),(120260,151296),(114686,145295),(111622,139972),(106771,134933),(102730,129916),(96571,124667),(93589,120089),(90471,115620),(85273,111230),(81476,106182),(78506,101677),(76637,97853),(72652,93681),(71059,89430),(66897,85645),(64247,82693),(60334,79531),(58855,76755),(55908,73593),(54444,70460),(51863,67038),(47775,64230),(45163,61560),(43855,59311),(42635,56976),(41338,53983),(40190,50897),(37619,48467),(36660,46651),(35651,45169),(33038,43807),(32116,41994),(31183,40295),(30326,38907),(27746,37177),(27041,35565),(24454,34253),(23653,33162),(22760,31570),(22098,30075),(19502,28277),(18790,26751),(18078,25562),(17375,24564),(16719,23039),(16101,21632),(15524,20528),(14948,19665),(14454,18897),(11790,18172),(11349,17497),(10732,16859),(10197,16246),(9732,14894),(9311,13637),(8884,12726),(8440,12042),(8023,11444),(7626,10888),(7300,10397),(6962,9934),(6687,9481),(6337,9032),(6040,8608),(5731,8207),(5463,7843),(5157,7525),(4946,7200),(4802,6877),(4562,6555),(4311,6254),(4076,5954),(3949,5687),(3702,5459),(3556,5233),(3350,4994),(3208,4751),(3002,4538),(2833,4325),(2674,4132),(2598,3936),(2482,3769),(2313,3586),(2191,3407),(2074,3230),(1968,3089),(1859,2964),(1795,2817),(1682,2673),(1622,2548),(1511,2426),(1409,2306),(1300,2204),(1257,2102),(1214,2016),(1174,1926),(1129,1826),(959,1725),(923,1637),(883,1568),(848,1510),(820,1456),(790,1363),(755,1275),(723,1210)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition132 : [727,733,739,743].foldl update row132 = row136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish136 : remaining136.foldl update row136 = row136 := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish132 : remaining132.foldl update row132 = row136 := (congrArg (remaining136.foldl update ·) transition132).trans finish136
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish128 : remaining128.foldl update row128 = row136 := (congrArg (remaining132.foldl update ·) transition128).trans finish132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish124 : remaining124.foldl update row124 = row136 := (congrArg (remaining128.foldl update ·) transition124).trans finish128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish120 : remaining120.foldl update row120 = row136 := (congrArg (remaining124.foldl update ·) transition120).trans finish124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish116 : remaining116.foldl update row116 = row136 := (congrArg (remaining120.foldl update ·) transition116).trans finish120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish112 : remaining112.foldl update row112 = row136 := (congrArg (remaining116.foldl update ·) transition112).trans finish116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish108 : remaining108.foldl update row108 = row136 := (congrArg (remaining112.foldl update ·) transition108).trans finish112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish104 : remaining104.foldl update row104 = row136 := (congrArg (remaining108.foldl update ·) transition104).trans finish108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish100 : remaining100.foldl update row100 = row136 := (congrArg (remaining104.foldl update ·) transition100).trans finish104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish96 : remaining96.foldl update row96 = row136 := (congrArg (remaining100.foldl update ·) transition96).trans finish100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish92 : remaining92.foldl update row92 = row136 := (congrArg (remaining96.foldl update ·) transition92).trans finish96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish88 : remaining88.foldl update row88 = row136 := (congrArg (remaining92.foldl update ·) transition88).trans finish92
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish84 : remaining84.foldl update row84 = row136 := (congrArg (remaining88.foldl update ·) transition84).trans finish88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish80 : remaining80.foldl update row80 = row136 := (congrArg (remaining84.foldl update ·) transition80).trans finish84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish76 : remaining76.foldl update row76 = row136 := (congrArg (remaining80.foldl update ·) transition76).trans finish80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish72 : remaining72.foldl update row72 = row136 := (congrArg (remaining76.foldl update ·) transition72).trans finish76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish68 : remaining68.foldl update row68 = row136 := (congrArg (remaining72.foldl update ·) transition68).trans finish72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish64 : remaining64.foldl update row64 = row136 := (congrArg (remaining68.foldl update ·) transition64).trans finish68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish60 : remaining60.foldl update row60 = row136 := (congrArg (remaining64.foldl update ·) transition60).trans finish64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish56 : remaining56.foldl update row56 = row136 := (congrArg (remaining60.foldl update ·) transition56).trans finish60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish52 : remaining52.foldl update row52 = row136 := (congrArg (remaining56.foldl update ·) transition52).trans finish56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish48 : remaining48.foldl update row48 = row136 := (congrArg (remaining52.foldl update ·) transition48).trans finish52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish44 : remaining44.foldl update row44 = row136 := (congrArg (remaining48.foldl update ·) transition44).trans finish48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish40 : remaining40.foldl update row40 = row136 := (congrArg (remaining44.foldl update ·) transition40).trans finish44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish36 : remaining36.foldl update row36 = row136 := (congrArg (remaining40.foldl update ·) transition36).trans finish40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish32 : remaining32.foldl update row32 = row136 := (congrArg (remaining36.foldl update ·) transition32).trans finish36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish28 : remaining28.foldl update row28 = row136 := (congrArg (remaining32.foldl update ·) transition28).trans finish32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish24 : remaining24.foldl update row24 = row136 := (congrArg (remaining28.foldl update ·) transition24).trans finish28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish20 : remaining20.foldl update row20 = row136 := (congrArg (remaining24.foldl update ·) transition20).trans finish24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish16 : remaining16.foldl update row16 = row136 := (congrArg (remaining20.foldl update ·) transition16).trans finish20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish12 : remaining12.foldl update row12 = row136 := (congrArg (remaining16.foldl update ·) transition12).trans finish16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish8 : remaining8.foldl update row8 = row136 := (congrArg (remaining12.foldl update ·) transition8).trans finish12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish4 : remaining4.foldl update row4 = row136 := (congrArg (remaining8.foldl update ·) transition4).trans finish8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish0 : remaining0.foldl update row0 = row136 := (congrArg (remaining4.foldl update ·) transition0).trans finish4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gridExact : mediumFactors.foldl update initial = row136 := by
  rw [mediumExact, initialExact]
  exact finish0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaaaaaa : prefixBounds row136 [13,16] 1 1 = (0,1210) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaaaaap : prefixBounds row136 [13,16] 12 11 = (0,1210) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaaaaa : prefixBounds row136 [11,13,16] 1 1 = (0,1210) := by
  exact prefixStep row136 11 [13,16] 1 1 (0, 1210) (0, 1210) (0,1210) (by decide) smallTreeaaaaaaa smallTreeaaaaaap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaaaapa : prefixBounds row136 [13,16] 10 9 = (0,1210) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaaaapp : prefixBounds row136 [13,16] 120 99 = (0,1210) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaaaap : prefixBounds row136 [11,13,16] 10 9 = (0,1210) := by
  exact prefixStep row136 11 [13,16] 10 9 (0, 1210) (0, 1210) (0,1210) (by decide) smallTreeaaaaapa smallTreeaaaaapp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaaaa : prefixBounds row136 [9,11,13,16] 1 1 = (0,1210) := by
  exact prefixStep row136 9 [11,13,16] 1 1 (0, 1210) (0, 1210) (0,1210) (by decide) smallTreeaaaaaa smallTreeaaaaap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaaapaa : prefixBounds row136 [13,16] 8 7 = (0,1210) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaaapap : prefixBounds row136 [13,16] 96 77 = (0,1210) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaaapa : prefixBounds row136 [11,13,16] 8 7 = (0,1210) := by
  exact prefixStep row136 11 [13,16] 8 7 (0, 1210) (0, 1210) (0,1210) (by decide) smallTreeaaaapaa smallTreeaaaapap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaaappa : prefixBounds row136 [13,16] 80 63 = (0,1210) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaaappp : prefixBounds row136 [13,16] 960 693 = (0,1210) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaaapp : prefixBounds row136 [11,13,16] 80 63 = (0,1210) := by
  exact prefixStep row136 11 [13,16] 80 63 (0, 1210) (0, 1210) (0,1210) (by decide) smallTreeaaaappa smallTreeaaaappp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaaap : prefixBounds row136 [9,11,13,16] 8 7 = (0,1210) := by
  exact prefixStep row136 9 [11,13,16] 8 7 (0, 1210) (0, 1210) (0,1210) (by decide) smallTreeaaaapa smallTreeaaaapp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaaa : prefixBounds row136 [7,9,11,13,16] 1 1 = (0,1210) := by
  exact prefixStep row136 7 [9,11,13,16] 1 1 (0, 1210) (0, 1210) (0,1210) (by decide) smallTreeaaaaa smallTreeaaaap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaapaaa : prefixBounds row136 [13,16] 6 5 = (0,1210) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaapaap : prefixBounds row136 [13,16] 72 55 = (0,1210) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaapaa : prefixBounds row136 [11,13,16] 6 5 = (0,1210) := by
  exact prefixStep row136 11 [13,16] 6 5 (0, 1210) (0, 1210) (0,1210) (by decide) smallTreeaaapaaa smallTreeaaapaap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaapapa : prefixBounds row136 [13,16] 60 45 = (0,1210) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaapapp : prefixBounds row136 [13,16] 720 495 = (92,1338) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaapap : prefixBounds row136 [11,13,16] 60 45 = (7,1221) := by
  exact prefixStep row136 11 [13,16] 60 45 (0, 1210) (92, 1338) (7,1221) (by decide) smallTreeaaapapa smallTreeaaapapp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaapa : prefixBounds row136 [9,11,13,16] 6 5 = (0,1212) := by
  exact prefixStep row136 9 [11,13,16] 6 5 (0, 1210) (7, 1221) (0,1212) (by decide) smallTreeaaapaa smallTreeaaapap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaappaa : prefixBounds row136 [13,16] 48 35 = (0,1210) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaappap : prefixBounds row136 [13,16] 576 385 = (840,2270) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaappa : prefixBounds row136 [11,13,16] 48 35 = (70,1299) := by
  exact prefixStep row136 11 [13,16] 48 35 (0, 1210) (840, 2270) (70,1299) (by decide) smallTreeaaappaa smallTreeaaappap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaapppa : prefixBounds row136 [13,16] 480 315 = (3887,5803) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaapppp : prefixBounds row136 [13,16] 5760 3465 = (968124,1086541) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaappp : prefixBounds row136 [11,13,16] 480 315 = (84240,95865) := by
  exact prefixStep row136 11 [13,16] 480 315 (3887, 5803) (968124, 1086541) (84240,95865) (by decide) smallTreeaaapppa smallTreeaaapppp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaapp : prefixBounds row136 [9,11,13,16] 48 35 = (8487,10756) := by
  exact prefixStep row136 9 [11,13,16] 48 35 (70, 1299) (84240, 95865) (8487,10756) (by decide) smallTreeaaappa smallTreeaaappp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaap : prefixBounds row136 [7,9,11,13,16] 6 5 = (1060,2405) := by
  exact prefixStep row136 7 [9,11,13,16] 6 5 (0, 1212) (8487, 10756) (1060,2405) (by decide) smallTreeaaapa smallTreeaaapp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaaa : prefixBounds row136 [5,7,9,11,13,16] 1 1 = (176,1410) := by
  exact prefixStep row136 5 [7,9,11,13,16] 1 1 (0, 1210) (1060, 2405) (176,1410) (by decide) smallTreeaaaa smallTreeaaap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaapaaaa : prefixBounds row136 [13,16] 5 4 = (0,1210) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaapaaap : prefixBounds row136 [13,16] 60 44 = (0,1210) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaapaaa : prefixBounds row136 [11,13,16] 5 4 = (0,1210) := by
  exact prefixStep row136 11 [13,16] 5 4 (0, 1210) (0, 1210) (0,1210) (by decide) smallTreeaapaaaa smallTreeaapaaap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaapaapa : prefixBounds row136 [13,16] 50 36 = (0,1210) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaapaapp : prefixBounds row136 [13,16] 600 396 = (2520,4381) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaapaap : prefixBounds row136 [11,13,16] 50 36 = (210,1475) := by
  exact prefixStep row136 11 [13,16] 50 36 (0, 1210) (2520, 4381) (210,1475) (by decide) smallTreeaapaapa smallTreeaapaapp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaapaa : prefixBounds row136 [9,11,13,16] 5 4 = (21,1237) := by
  exact prefixStep row136 9 [11,13,16] 5 4 (0, 1210) (210, 1475) (21,1237) (by decide) smallTreeaapaaa smallTreeaapaap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaapapaa : prefixBounds row136 [13,16] 40 28 = (16,1230) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaapapap : prefixBounds row136 [13,16] 480 308 = (17361,22691) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaapapa : prefixBounds row136 [11,13,16] 40 28 = (1461,3019) := by
  exact prefixStep row136 11 [13,16] 40 28 (16, 1230) (17361, 22691) (1461,3019) (by decide) smallTreeaapapaa smallTreeaapapap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaapappa : prefixBounds row136 [13,16] 400 252 = (60529,76052) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaapappp : prefixBounds row136 [13,16] 4800 2772 = (6145318,6846421) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaapapp : prefixBounds row136 [11,13,16] 400 252 = (567594,640250) := by
  exact prefixStep row136 11 [13,16] 400 252 (60529, 76052) (6145318, 6846421) (567594,640250) (by decide) smallTreeaapappa smallTreeaapappp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaapap : prefixBounds row136 [9,11,13,16] 40 28 = (58074,66743) := by
  exact prefixStep row136 9 [11,13,16] 40 28 (1461, 3019) (567594, 640250) (58074,66743) (by decide) smallTreeaapapa smallTreeaapapp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaapa : prefixBounds row136 [7,9,11,13,16] 5 4 = (7277,9426) := by
  exact prefixStep row136 7 [9,11,13,16] 5 4 (21, 1237) (58074, 66743) (7277,9426) (by decide) smallTreeaapaa smallTreeaapap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaappaaa : prefixBounds row136 [13,16] 30 20 = (1041,2592) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaappaap : prefixBounds row136 [13,16] 360 220 = (350464,412627) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaappaa : prefixBounds row136 [11,13,16] 30 20 = (30159,36762) := by
  exact prefixStep row136 11 [13,16] 30 20 (1041, 2592) (350464, 412627) (30159,36762) (by decide) smallTreeaappaaa smallTreeaappaap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaappapa : prefixBounds row136 [13,16] 300 180 = (1060287,1258781) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaappapp : prefixBounds row136 [13,16] 3600 1980 = (47165566,51400514) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaappap : prefixBounds row136 [11,13,16] 300 180 = (4902393,5437259) := by
  exact prefixStep row136 11 [13,16] 300 180 (1060287, 1258781) (47165566, 51400514) (4902393,5437259) (by decide) smallTreeaappapa smallTreeaappapp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaappa : prefixBounds row136 [9,11,13,16] 30 20 = (517382,576812) := by
  exact prefixStep row136 9 [11,13,16] 30 20 (30159, 36762) (4902393, 5437259) (517382,576812) (by decide) smallTreeaappaa smallTreeaappap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaapppaa : prefixBounds row136 [13,16] 240 140 = (4013396,4454538) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaapppap : prefixBounds row136 [13,16] 2880 1540 = (137165767,144395303) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaapppa : prefixBounds row136 [11,13,16] 240 140 = (15109426,16116269) := by
  exact prefixStep row136 11 [13,16] 240 140 (4013396, 4454538) (137165767, 144395303) (15109426,16116269) (by decide) smallTreeaapppaa smallTreeaapppap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaappppa : prefixBounds row136 [13,16] 2400 1260 = (247898165,253747748) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaappppp : prefixBounds row136 [13,16] 28800 13860 = (1000000000,1000000000) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaapppp : prefixBounds row136 [11,13,16] 2400 1260 = (310573317,315935436) := by
  exact prefixStep row136 11 [13,16] 2400 1260 (247898165, 253747748) (1000000000, 1000000000) (310573317,315935436) (by decide) smallTreeaappppa smallTreeaappppp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaappp : prefixBounds row136 [9,11,13,16] 240 140 = (44655815,46098186) := by
  exact prefixStep row136 9 [11,13,16] 240 140 (15109426, 16116269) (310573317, 315935436) (44655815,46098186) (by decide) smallTreeaapppa smallTreeaapppp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaapp : prefixBounds row136 [7,9,11,13,16] 30 20 = (6034686,6266984) := by
  exact prefixStep row136 7 [9,11,13,16] 30 20 (517382, 576812) (44655815, 46098186) (6034686,6266984) (by decide) smallTreeaappa smallTreeaappp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaap : prefixBounds row136 [5,7,9,11,13,16] 5 4 = (1011845,1052353) := by
  exact prefixStep row136 5 [7,9,11,13,16] 5 4 (7277, 9426) (6034686, 6266984) (1011845,1052353) (by decide) smallTreeaapa smallTreeaapp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeaa : prefixBounds row136 [4,5,7,9,11,13,16] 1 1 = (202509,211599) := by
  exact prefixStep row136 4 [5,7,9,11,13,16] 1 1 (176, 1410) (1011845, 1052353) (202509,211599) (by decide) smallTreeaaa smallTreeaap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapaaaaa : prefixBounds row136 [13,16] 4 3 = (0,1210) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapaaaap : prefixBounds row136 [13,16] 48 33 = (92,1338) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapaaaa : prefixBounds row136 [11,13,16] 4 3 = (7,1221) := by
  exact prefixStep row136 11 [13,16] 4 3 (0, 1210) (92, 1338) (7,1221) (by decide) smallTreeapaaaaa smallTreeapaaaap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapaaapa : prefixBounds row136 [13,16] 40 27 = (393,1729) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapaaapp : prefixBounds row136 [13,16] 480 297 = (177959,210386) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapaaap : prefixBounds row136 [11,13,16] 40 27 = (15190,19118) := by
  exact prefixStep row136 11 [13,16] 40 27 (393, 1729) (177959, 210386) (15190,19118) (by decide) smallTreeapaaapa smallTreeapaaapp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapaaa : prefixBounds row136 [9,11,13,16] 4 3 = (1525,3011) := by
  exact prefixStep row136 9 [11,13,16] 4 3 (7, 1221) (15190, 19118) (1525,3011) (by decide) smallTreeapaaaa smallTreeapaaap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapaapaa : prefixBounds row136 [13,16] 32 21 = (3887,5803) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapaapap : prefixBounds row136 [13,16] 384 231 = (968124,1086541) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapaapa : prefixBounds row136 [11,13,16] 32 21 = (84240,95865) := by
  exact prefixStep row136 11 [13,16] 32 21 (3887, 5803) (968124, 1086541) (84240,95865) (by decide) smallTreeapaapaa smallTreeapaapap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapaappa : prefixBounds row136 [13,16] 320 189 = (2376201,2673426) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapaappp : prefixBounds row136 [13,16] 3840 2079 = (78006390,83963018) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapaapp : prefixBounds row136 [11,13,16] 320 189 = (8678716,9447559) := by
  exact prefixStep row136 11 [13,16] 320 189 (2376201, 2673426) (78006390, 83963018) (8678716,9447559) (by decide) smallTreeapaappa smallTreeapaappp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapaap : prefixBounds row136 [9,11,13,16] 32 21 = (943687,1031035) := by
  exact prefixStep row136 9 [11,13,16] 32 21 (84240, 95865) (8678716, 9447559) (943687,1031035) (by decide) smallTreeapaapa smallTreeapaapp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapaa : prefixBounds row136 [7,9,11,13,16] 4 3 = (119295,131514) := by
  exact prefixStep row136 7 [9,11,13,16] 4 3 (1525, 3011) (943687, 1031035) (119295,131514) (by decide) smallTreeapaaa smallTreeapaap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapapaaa : prefixBounds row136 [13,16] 24 15 = (103808,123487) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapapaap : prefixBounds row136 [13,16] 288 165 = (8813240,10309042) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapapaa : prefixBounds row136 [11,13,16] 24 15 = (829594,972284) := by
  exact prefixStep row136 11 [13,16] 24 15 (103808, 123487) (8813240, 10309042) (829594,972284) (by decide) smallTreeapapaaa smallTreeapapaap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapapapa : prefixBounds row136 [13,16] 240 135 = (20894327,24288343) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapapapp : prefixBounds row136 [13,16] 2880 1485 = (343593775,349781886) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapapap : prefixBounds row136 [11,13,16] 240 135 = (47785947,51412805) := by
  exact prefixStep row136 11 [13,16] 240 135 (20894327, 24288343) (343593775, 349781886) (47785947,51412805) (by decide) smallTreeapapapa smallTreeapapapp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapapa : prefixBounds row136 [9,11,13,16] 24 15 = (5525229,6016337) := by
  exact prefixStep row136 9 [11,13,16] 24 15 (829594, 972284) (47785947, 51412805) (5525229,6016337) (by decide) smallTreeapapaa smallTreeapapap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapappaa : prefixBounds row136 [13,16] 192 105 = (57456758,61103012) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapappap : prefixBounds row136 [13,16] 2304 1155 = (603473207,659184921) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapappa : prefixBounds row136 [11,13,16] 192 105 = (102958128,110943172) := by
  exact prefixStep row136 11 [13,16] 192 105 (57456758, 61103012) (603473207, 659184921) (102958128,110943172) (by decide) smallTreeapappaa smallTreeapappap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapappp : prefixBounds row136 [11,13,16] 1920 945 = (1000000000,1000000000) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapapp : prefixBounds row136 [9,11,13,16] 192 105 = (192662315,199848855) := by
  exact prefixStep row136 9 [11,13,16] 192 105 (102958128, 110943172) (1000000000, 1000000000) (192662315,199848855) (by decide) smallTreeapappa smallTreeapappp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapap : prefixBounds row136 [7,9,11,13,16] 24 15 = (28917364,30245402) := by
  exact prefixStep row136 7 [9,11,13,16] 24 15 (5525229, 6016337) (192662315, 199848855) (28917364,30245402) (by decide) smallTreeapapa smallTreeapapp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapa : prefixBounds row136 [5,7,9,11,13,16] 4 3 = (4918973,5150496) := by
  exact prefixStep row136 5 [7,9,11,13,16] 4 3 (119295, 131514) (28917364, 30245402) (4918973,5150496) (by decide) smallTreeapaa smallTreeapap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeappaaaa : prefixBounds row136 [13,16] 20 12 = (1060287,1258781) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeappaaap : prefixBounds row136 [13,16] 240 132 = (47165566,51400514) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeappaaa : prefixBounds row136 [11,13,16] 20 12 = (4902393,5437259) := by
  exact prefixStep row136 11 [13,16] 20 12 (1060287, 1258781) (47165566, 51400514) (4902393,5437259) (by decide) smallTreeappaaaa smallTreeappaaap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeappaapa : prefixBounds row136 [13,16] 200 108 = (85144813,93204070) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeappaapp : prefixBounds row136 [13,16] 2400 1188 = (1000000000,1000000000) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeappaap : prefixBounds row136 [11,13,16] 200 108 = (161382745,168770398) := by
  exact prefixStep row136 11 [13,16] 200 108 (85144813, 93204070) (1000000000, 1000000000) (161382745,168770398) (by decide) smallTreeappaapa smallTreeappaapp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeappaa : prefixBounds row136 [9,11,13,16] 20 12 = (20550428,21770573) := by
  exact prefixStep row136 9 [11,13,16] 20 12 (4902393, 5437259) (161382745, 168770398) (20550428,21770573) (by decide) smallTreeappaaa smallTreeappaap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeappapaa : prefixBounds row136 [13,16] 160 84 = (247898165,253747748) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeappapap : prefixBounds row136 [13,16] 1920 924 = (1000000000,1000000000) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeappapa : prefixBounds row136 [11,13,16] 160 84 = (310573317,315935436) := by
  exact prefixStep row136 11 [13,16] 160 84 (247898165, 253747748) (1000000000, 1000000000) (310573317,315935436) (by decide) smallTreeappapaa smallTreeappapap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeappapp : prefixBounds row136 [11,13,16] 1600 756 = (1000000000,1000000000) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeappap : prefixBounds row136 [9,11,13,16] 160 84 = (379515985,384341893) := by
  exact prefixStep row136 9 [11,13,16] 160 84 (310573317, 315935436) (1000000000, 1000000000) (379515985,384341893) (by decide) smallTreeappapa smallTreeappapp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeappa : prefixBounds row136 [7,9,11,13,16] 20 12 = (65421122,67091988) := by
  exact prefixStep row136 7 [9,11,13,16] 20 12 (20550428, 21770573) (379515985, 384341893) (65421122,67091988) (by decide) smallTreeappaa smallTreeappap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeappp : prefixBounds row136 [7,9,11,13,16] 120 60 = (1000000000,1000000000) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeapp : prefixBounds row136 [5,7,9,11,13,16] 20 12 = (221184268,222576657) := by
  exact prefixStep row136 5 [7,9,11,13,16] 20 12 (65421122, 67091988) (1000000000, 1000000000) (221184268,222576657) (by decide) smallTreeappa smallTreeappp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreeap : prefixBounds row136 [4,5,7,9,11,13,16] 4 3 = (48172032,48635729) := by
  exact prefixStep row136 4 [5,7,9,11,13,16] 4 3 (4918973, 5150496) (221184268, 222576657) (48172032,48635729) (by decide) smallTreeapa smallTreeapp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreea : prefixBounds row136 [3,4,5,7,9,11,13,16] 1 1 = (12194889,12317632) := by
  exact prefixStep row136 3 [4,5,7,9,11,13,16] 1 1 (202509, 211599) (48172032, 48635729) (12194889,12317632) (by decide) smallTreeaa smallTreeap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepaaaaaa : prefixBounds row136 [13,16] 3 2 = (1041,2592) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepaaaaap : prefixBounds row136 [13,16] 36 22 = (350464,412627) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepaaaaa : prefixBounds row136 [11,13,16] 3 2 = (30159,36762) := by
  exact prefixStep row136 11 [13,16] 3 2 (1041, 2592) (350464, 412627) (30159,36762) (by decide) smallTreepaaaaaa smallTreepaaaaap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepaaaapa : prefixBounds row136 [13,16] 30 18 = (1060287,1258781) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepaaaapp : prefixBounds row136 [13,16] 360 198 = (47165566,51400514) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepaaaap : prefixBounds row136 [11,13,16] 30 18 = (4902393,5437259) := by
  exact prefixStep row136 11 [13,16] 30 18 (1060287, 1258781) (47165566, 51400514) (4902393,5437259) (by decide) smallTreepaaaapa smallTreepaaaapp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepaaaa : prefixBounds row136 [9,11,13,16] 3 2 = (517382,576812) := by
  exact prefixStep row136 9 [11,13,16] 3 2 (30159, 36762) (4902393, 5437259) (517382,576812) (by decide) smallTreepaaaaa smallTreepaaaap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepaaapaa : prefixBounds row136 [13,16] 24 14 = (4013396,4454538) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepaaapap : prefixBounds row136 [13,16] 288 154 = (137165767,144395303) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepaaapa : prefixBounds row136 [11,13,16] 24 14 = (15109426,16116269) := by
  exact prefixStep row136 11 [13,16] 24 14 (4013396, 4454538) (137165767, 144395303) (15109426,16116269) (by decide) smallTreepaaapaa smallTreepaaapap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepaaappa : prefixBounds row136 [13,16] 240 126 = (247898165,253747748) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepaaappp : prefixBounds row136 [13,16] 2880 1386 = (1000000000,1000000000) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepaaapp : prefixBounds row136 [11,13,16] 240 126 = (310573317,315935436) := by
  exact prefixStep row136 11 [13,16] 240 126 (247898165, 253747748) (1000000000, 1000000000) (310573317,315935436) (by decide) smallTreepaaappa smallTreepaaappp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepaaap : prefixBounds row136 [9,11,13,16] 24 14 = (44655815,46098186) := by
  exact prefixStep row136 9 [11,13,16] 24 14 (15109426, 16116269) (310573317, 315935436) (44655815,46098186) (by decide) smallTreepaaapa smallTreepaaapp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepaaa : prefixBounds row136 [7,9,11,13,16] 3 2 = (6034686,6266984) := by
  exact prefixStep row136 7 [9,11,13,16] 3 2 (517382, 576812) (44655815, 46098186) (6034686,6266984) (by decide) smallTreepaaaa smallTreepaaap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepaapaaa : prefixBounds row136 [13,16] 18 10 = (34970755,36756921) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepaapaap : prefixBounds row136 [13,16] 216 110 = (416629803,432562617) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepaapaa : prefixBounds row136 [11,13,16] 18 10 = (66775675,69740729) := by
  exact prefixStep row136 11 [13,16] 18 10 (34970755, 36756921) (416629803, 432562617) (66775675,69740729) (by decide) smallTreepaapaaa smallTreepaapaap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepaapap : prefixBounds row136 [11,13,16] 180 90 = (1000000000,1000000000) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepaapa : prefixBounds row136 [9,11,13,16] 18 10 = (160098107,162766657) := by
  exact prefixStep row136 9 [11,13,16] 18 10 (66775675, 69740729) (1000000000, 1000000000) (160098107,162766657) (by decide) smallTreepaapaa smallTreepaapap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepaapp : prefixBounds row136 [9,11,13,16] 144 70 = (1000000000,1000000000) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepaap : prefixBounds row136 [7,9,11,13,16] 18 10 = (265085843,267420825) := by
  exact prefixStep row136 7 [9,11,13,16] 18 10 (160098107, 162766657) (1000000000, 1000000000) (265085843,267420825) (by decide) smallTreepaapa smallTreepaapp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepaa : prefixBounds row136 [5,7,9,11,13,16] 3 2 = (49209878,49792625) := by
  exact prefixStep row136 5 [7,9,11,13,16] 3 2 (6034686, 6266984) (265085843, 267420825) (49209878,49792625) (by decide) smallTreepaaa smallTreepaap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepapaaaa : prefixBounds row136 [13,16] 15 8 = (143908959,151652606) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepapaaap : prefixBounds row136 [13,16] 180 88 = (1000000000,1000000000) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepapaaa : prefixBounds row136 [11,13,16] 15 8 = (215249879,222348223) := by
  exact prefixStep row136 11 [13,16] 15 8 (143908959, 151652606) (1000000000, 1000000000) (215249879,222348223) (by decide) smallTreepapaaaa smallTreepapaaap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepapaap : prefixBounds row136 [11,13,16] 150 72 = (1000000000,1000000000) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepapaa : prefixBounds row136 [9,11,13,16] 15 8 = (293724891,300113401) := by
  exact prefixStep row136 9 [11,13,16] 15 8 (215249879, 222348223) (1000000000, 1000000000) (293724891,300113401) (by decide) smallTreepapaaa smallTreepapaap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepapap : prefixBounds row136 [9,11,13,16] 120 56 = (1000000000,1000000000) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepapa : prefixBounds row136 [7,9,11,13,16] 15 8 = (382009279,387599226) := by
  exact prefixStep row136 7 [9,11,13,16] 15 8 (293724891, 300113401) (1000000000, 1000000000) (382009279,387599226) (by decide) smallTreepapaa smallTreepapap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepapp : prefixBounds row136 [7,9,11,13,16] 90 40 = (1000000000,1000000000) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepap : prefixBounds row136 [5,7,9,11,13,16] 15 8 = (485007732,489666022) := by
  exact prefixStep row136 5 [7,9,11,13,16] 15 8 (382009279, 387599226) (1000000000, 1000000000) (485007732,489666022) (by decide) smallTreepapa smallTreepapp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepa : prefixBounds row136 [4,5,7,9,11,13,16] 3 2 = (136369448,137767305) := by
  exact prefixStep row136 4 [5,7,9,11,13,16] 3 2 (49209878, 49792625) (485007732, 489666022) (136369448,137767305) (by decide) smallTreepaa smallTreepap (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreepp : prefixBounds row136 [4,5,7,9,11,13,16] 12 6 = (1000000000,1000000000) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTreep : prefixBounds row136 [3,4,5,7,9,11,13,16] 3 2 = (352277086,353325479) := by
  exact prefixStep row136 3 [4,5,7,9,11,13,16] 3 2 (136369448, 137767305) (1000000000, 1000000000) (352277086,353325479) (by decide) smallTreepa smallTreepp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallTree : prefixBounds row136 [2,3,4,5,7,9,11,13,16] 1 1 = (125555621,125986915) := by
  exact prefixStep row136 2 [3,4,5,7,9,11,13,16] 1 1 (12194889, 12317632) (352277086, 353325479) (125555621,125986915) (by decide) smallTreea smallTreep (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem resultExact : result = (125555621, 125986915) := by
  unfold result
  rw [gridExact, smallExact]
  exact smallTree
end A307820Compact

namespace InfinitaryDensity
open A307820Compact

/-- One telescoping step of the decreasing-power integral comparison, at step size h. -/
private theorem invPow_step {x h : ℝ} (hx : 0<x) (hh : 0<h) {j : ℕ} (hj : 0<j) :
    1/(x+h)^(j+1) ≤ 1/(h*j*x^j) - 1/(h*j*(x+h)^j) := by
  have hj' : (0:ℝ)<j := by exact_mod_cast hj
  have hz : 0≤h/x := by positivity
  have hb := one_add_mul_le_pow (by linarith : -2 ≤ h/x) j
  rw [show 1+h/x=(x+h)/x by field_simp, div_pow] at hb
  have hb' := (le_div_iff₀ (pow_pos hx j)).mp hb
  have haux : (j:ℝ)*h*x^j ≤ (x+h)*((x+h)^j - x^j) := by
    have hpos : 0 ≤ (x+h)^j - x^j :=
      sub_nonneg.mpr (pow_le_pow_left₀ hx.le (by linarith) j)
    have h1 : x*(1+(j:ℝ)*(h/x))*x^j ≤ x*(x+h)^j := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb' hx.le
    have heq : x*(1+(j:ℝ)*(h/x)) = x + (j:ℝ)*h := by field_simp
    rw [heq] at h1
    nlinarith only [h1,mul_nonneg hh.le hpos]
  rw [pow_succ]
  field_simp
  nlinarith only [haux]

/-- The sum over K points strictly after a along a positive arithmetic progression. -/
private theorem progression_after (a h j : ℕ) (ha : 0<a) (hh : 0<h) (hj : 0<j) (K : ℕ) :
    (∑ k ∈ Finset.range K, 1/((a:ℝ)+h*(k+1))^(j+1)) ≤ 1/((h:ℝ)*j*a^j) := by
  let F := fun k : ℕ => 1/((h:ℝ)*j*((a:ℝ)+h*k)^j)
  have H : (∑ k ∈ Finset.range K, 1/((a:ℝ)+h*(k+1))^(j+1)) ≤
      ∑ k ∈ Finset.range K, (F k - F (k+1)) := by
    apply Finset.sum_le_sum
    intro k hk
    have hd := invPow_step (x := (a:ℝ)+h*k) (h := (h:ℝ)) (by positivity) (by exact_mod_cast hh) hj
    have heq : (a:ℝ)+h*k+h = (a:ℝ)+h*(k+1) := by ring
    simpa [F,heq] using hd
  have telesc : (∑ k ∈ Finset.range K, (F k - F (k+1))) = F 0 - F K := by
    clear H
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ,ih]; ring
  rw [telesc] at H
  have hn : 0 ≤ F K := by dsimp [F]; positivity
  exact H.trans ((sub_le_self _ hn).trans_eq (by simp [F]))

private def wheelIndices : Finset ℕ := (Finset.range 210).filter (fun i => (751+i).gcd 210 = 1)
private def wheelEntry (j i : ℕ) :=
  ceilDiv (1000000*1801^j) ((751+i)^(j+1)) + ceilDiv (1000000*1801^j) (210*j*(751+i)^j)

private theorem wheelSum (j : ℕ) :
    wheelMoment j = ceilDiv (1000000*1801^j) ((2*j+1)*27^(2*j+1)) +
      ∑ i ∈ wheelIndices, wheelEntry j i := by
  let f := fun i : ℕ => if (751+i).gcd 210 = 1 then wheelEntry j i else 0
  have hf (l : List ℕ) (b : ℕ) :
      l.foldl (fun m i => if (751+i).gcd 210 == 1 then m+wheelEntry j i else m) b =
        b+(l.map f).sum := by
    induction l generalizing b with
    | nil => simp
    | cons a l ih =>
      rw [List.foldl_cons,ih]
      by_cases ha : (751+a).gcd 210 = 1 <;> simp [ha,f,Nat.add_assoc]
  unfold wheelMoment
  change (List.range 210).foldl (fun m i => if (751+i).gcd 210 == 1 then m+wheelEntry j i else m) _ = _
  rw [hf]
  apply congrArg (fun u : ℕ => ceilDiv (1000000*1801^j) ((2*j+1)*27^(2*j+1))+u)
  unfold wheelIndices
  rw [Finset.sum_filter]
  have eqRange (n : ℕ) : ((List.range n).map f).sum = ∑ i∈Finset.range n, f i := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]
  exact eqRange 210 

private theorem le_ceilDiv_real (a b : ℕ) (hb : 0<b) : (a:ℝ)/b ≤ ceilDiv a b := by
  apply (div_le_iff₀ (by exact_mod_cast hb)).mpr
  exact_mod_cast (show a ≤ ceilDiv a b * b by
    unfold ceilDiv
    have hm := Nat.mod_lt (a+b-1) hb
    have he := Nat.mod_add_div (a+b-1) b
    rw [Nat.mul_comm] at he
    omega)


private def progressionPoint (ik : ℕ×ℕ) := 751 + ik.1 + 210*ik.2
private def squarePoint (k : ℕ) := (28+k)^2

private theorem wheel_cover (s : Finset ℕ)
    (hs : ∀ r ∈ s, 750 < r ∧ ∃ p k : ℕ, p.Prime ∧ r=p^(2^k))
    (K : ℕ) (hK : ∀ r∈s, r<K) :
    s ⊆ ((Finset.range K).image squarePoint) ∪
        ((wheelIndices ×ˢ Finset.range K).image progressionPoint) := by
  intro r hr
  obtain ⟨hrlo,p,k,hp,he⟩ := hs r hr
  have hrK := hK r hr
  cases k with
  | zero =>
    have hpr : r.Prime := by simpa [he] using hp
    let i := (r-751)%210
    let k := (r-751)/210
    have hi : i<210 := Nat.mod_lt _ (by decide)
    have heq : r=751+i+210*k := by dsimp [i,k]; omega
    have hg := hpr.coprime_iff_not_dvd.mpr (show ¬r∣210 by
      intro hd; have := Nat.le_of_dvd (by decide : 0<210) hd; omega)
    have hiw : i∈wheelIndices := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,
      (Nat.coprime_add_mul_left_left _ _ _).mp (heq ▸ hg)⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,k),Finset.mem_product.mpr
      ⟨hiw,Finset.mem_range.mpr (by dsimp [k]; omega)⟩,heq.symm⟩)
  | succ k =>
    let m := p^(2^k)
    have heq : r=m^2 := by simpa [m,Nat.pow_succ,← pow_mul] using he
    have hm : 28 ≤ m := by
      by_contra! hh
      have h27 : m ≤ 27 := by omega
      have := Nat.pow_le_pow_left h27 2
      omega
    have hm' : m ≤ r := by rw [heq]; exact le_self_pow (by omega) (by decide)
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m-28,Finset.mem_range.mpr (by omega),
      by simp [squarePoint,show 28+(m-28)=m by omega,heq]⟩)

private theorem wheel_progression {j : ℕ} (hj : 0<j) (i K : ℕ) :
    (∑ k ∈ Finset.range K, 1/((progressionPoint (i,k):ℕ):ℝ)^(j+1)) ≤
        1/((751+i:ℕ):ℝ)^(j+1) + 1/(210*(j:ℝ)*((751+i:ℕ):ℝ)^j) := by
  cases K with
  | zero => simp; positivity
  | succ K =>
    rw [Finset.sum_range_succ']
    have H := progression_after (751+i) 210 j (by omega) (by decide) hj K
    simpa [progressionPoint,add_comm,add_left_comm,add_assoc] using
      (add_le_add_left H (1/((751+i:ℕ):ℝ)^(j+1)))

private theorem wheel_squares (j K : ℕ) :
    (∑ k ∈ Finset.range K, 1/((squarePoint k:ℕ):ℝ)^(j+1)) ≤
        1/((2*j+1:ℕ)*((27:ℝ)^(2*j+1))) := by
  have H := progression_after 27 1 (2*j+1) (by decide) (by decide) (by omega) K
  have hpow (k : ℕ) : ((squarePoint k:ℕ):ℝ)^(j+1) = (27+1*((k:ℝ)+1))^(2*j+1+1) := by
    simp only [squarePoint,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,← pow_mul]
    congr 1
    ring
  simpa only [hpow,Nat.cast_one,Nat.cast_ofNat,one_mul] using H


private theorem cover_sum {s : Finset ℕ}
    (hs : ∀ r∈s, 750<r ∧ ∃ p k : ℕ, p.Prime ∧ r=p^(2^k)) {j : ℕ} (hj : 0<j) :
    (∑ r∈s, 1/(r:ℝ)^(j+1)) ≤ 1/((2*j+1:ℕ)*(27:ℝ)^(2*j+1)) +
      ∑ i∈wheelIndices, (1/((751+i:ℕ):ℝ)^(j+1) + 1/(210*(j:ℝ)*((751+i:ℕ):ℝ)^j)) := by
  let K := s.sup id + 1
  let A := (Finset.range K).image squarePoint
  let G := wheelIndices ×ˢ Finset.range K
  let C := G.image progressionPoint
  let f := fun r : ℕ => 1/(r:ℝ)^(j+1)
  have h0 (r : ℕ) : 0 ≤ f r := by dsimp [f]; positivity
  have hc : s ⊆ A ∪ C := wheel_cover s hs K
    (fun r hr => Nat.lt_succ_of_le (Finset.le_sup (f := id) hr))
  have hu : (∑ r ∈ A ∪ C, f r) ≤ (∑ r∈A,f r) + ∑ r∈C,f r := by
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun r _ => h0 r))
  apply (Finset.sum_le_sum_of_subset_of_nonneg hc (fun r _ _ => h0 r)).trans
  apply hu.trans
  apply add_le_add
  · unfold A
    rw [Finset.sum_image (by
      intro a ha b hb he
      have h := (Nat.pow_left_injective (by decide : 2 ≠ 0)) he
      omega)]
    exact wheel_squares j K
  · unfold C
    rw [Finset.sum_image (by
      rintro ⟨i,k⟩ hik ⟨v,m⟩ hvm he
      have hi := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hik).1).1
      have hv := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hvm).1).1
      dsimp [progressionPoint] at he
      apply Prod.ext <;> dsimp <;> omega)]
    unfold G
    rw [Finset.sum_product]
    apply Finset.sum_le_sum
    exact fun i _ => wheel_progression hj i K

/-- Uniform comparison of the weighted finite tail with the kernel-evaluated wheel majorant. -/
theorem wheel_tail_bound (s : Finset ℕ)
    (hs : ∀ r ∈ s, 750 < r ∧ ∃ p k : ℕ, p.Prime ∧ r=p^(2^k)) {j : ℕ} (hj : 0<j) :
    (∑ r ∈ s, (1/((r:ℝ)+1))*(1801/(r:ℝ))^j) ≤ (wheelMoment j:ℝ)/1000000 := by
  apply (le_div_iff₀ (by norm_num)).mpr
  let W : ℝ := 1000000*1801^j
  have hW : 0≤W := by dsimp [W]; positivity
  calc
    _ ≤ W * ∑ r∈s, 1/(r:ℝ)^(j+1) := by
      rw [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro r hr
      have hr' : (0:ℝ)<r := by exact_mod_cast lt_trans (by decide : 0<750) (hs r hr).1
      have h := one_div_le_one_div_of_le hr' (show (r:ℝ)≤r+1 by linarith)
      calc
        _ ≤ (1/(r:ℝ))*(1801/(r:ℝ))^j*1000000 := by gcongr
        _ = _ := by rw [div_pow,pow_succ]; dsimp [W]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (cover_sum hs hj) hW
    _ ≤ (wheelMoment j:ℝ) := by
      rw [wheelSum]
      simp only [Nat.cast_add,Nat.cast_sum]
      rw [mul_add,Finset.mul_sum]
      apply add_le_add
      · have hc := le_ceilDiv_real (1000000*1801^j) ((2*j+1)*27^(2*j+1)) (by positivity)
        push_cast at hc ⊢
        simpa [W,div_eq_mul_inv] using hc
      · apply Finset.sum_le_sum
        intro i hi
        unfold wheelEntry
        simp only [mul_add,Nat.cast_add]
        have h1 := le_ceilDiv_real (1000000*1801^j) ((751+i)^(j+1)) (by positivity)
        have h2 := le_ceilDiv_real (1000000*1801^j) (210*j*(751+i)^j) (by positivity)
        push_cast at h1 h2 ⊢
        simpa [W,div_eq_mul_inv] using add_le_add h1 h2

/-- Exact bounds for the three weighted sums used by the compact numerical certificate. -/
theorem wheel_tail_moments (s : Finset ℕ)
    (hs : ∀ r ∈ s, 750 < r ∧ ∃ p k : ℕ, p.Prime ∧ r=p^(2^k)) :
    (∑ r ∈ s, (1/((r:ℝ)+1))*(1801/(r:ℝ))^1) ≤ 635994/1000000 ∧
    (∑ r ∈ s, (1/((r:ℝ)+1))*(1801/(r:ℝ))^2) ≤ 820389/1000000 ∧
    (∑ r ∈ s, (1/((r:ℝ)+1))*(1801/(r:ℝ))^3) ≤ 1374030/1000000 := by
  have H := A307820Compact.wheelMoments
  simp only [List.cons.injEq,and_true] at H
  exact ⟨by simpa only [H.1,Nat.cast_ofNat] using wheel_tail_bound s hs (by decide : 0<1),
    by simpa only [H.2.1,Nat.cast_ofNat] using wheel_tail_bound s hs (by decide : 0<2),
    by simpa only [H.2.2,Nat.cast_ofNat] using wheel_tail_bound s hs (by decide : 0<3)⟩

end InfinitaryDensity

namespace A307820Compact
open InfinitaryDensity

theorem trial_ok (n f d : ℕ) (h : n.sqrt < d+f) :
    trial n f d = true ↔ ∀ a, d ≤ a → a ≤ n.sqrt → ¬a ∣ n := by
  induction f generalizing d with
  | zero =>
    simp only [trial, true_iff]
    intro a ha has
    omega
  | succ f ih =>
    rw [trial]
    by_cases stop : d*d > n
    · rw [if_pos stop]
      simp only [true_iff]
      have := Nat.sqrt_lt.mpr stop
      omega
    · rw [if_neg stop]
      simp only [beq_iff_eq]
      have hds : d ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
      by_cases divides : n % d = 0
      · rw [if_pos divides]
        simp only [Bool.false_eq_true, false_iff]
        exact fun all => all d (by omega) hds (Nat.dvd_iff_mod_eq_zero.mpr divides)
      · rw [if_neg divides, ih (d+1) (by omega)]
        constructor
        · intro all a ha hsa
          rcases eq_or_ne a d with e|e
          · subst a; exact fun hd => divides (Nat.dvd_iff_mod_eq_zero.mp hd)
          · exact all a (by omega) hsa
        · exact fun all a ha hsa => all a (by omega) hsa

theorem primeTest_ok (n : ℕ) (hn : n ≤ 750) : isPrime n = true ↔ n.Prime := by
  rw [isPrime, Bool.and_eq_true, decide_eq_true_eq, Nat.prime_def_le_sqrt, trial_ok]
  exact Nat.sqrt_lt.mpr (by omega)

theorem factorTest_ok (f n : ℕ) (hn : n ≤ 750) :
    factorTest n f = true ↔ ∃ p j : ℕ, p.Prime ∧ j ≤ f ∧ n = p^(2^j) := by
  induction f generalizing n with
  | zero =>
    simp [factorTest, primeTest_ok n hn]
  | succ f ih =>
    rw [factorTest, Bool.or_eq_true, primeTest_ok n hn, Bool.and_eq_true, beq_iff_eq,
      ih (Nat.sqrt n) ((Nat.sqrt_le_self n).trans hn)]
    constructor
    · rintro (hp | ⟨hs,p,j,hp,hj,h⟩)
      · exact ⟨n,0,hp,by omega,by simp⟩
      · refine ⟨p,j+1,hp,by omega,?_⟩
        rw [Nat.pow_succ 2 j, Nat.pow_mul, Nat.pow_two, ← h]
        exact hs.symm
    · rintro ⟨p,j,hp,hj,rfl⟩
      cases j with
      | zero => exact Or.inl (by simpa)
      | succ j =>
        right
        rw [Nat.pow_succ 2 j, Nat.pow_mul, Nat.pow_two, Nat.sqrt_eq]
        exact ⟨rfl, p, j, hp, by omega, rfl⟩

theorem cert_factors : (factors 750).toFinset = primePowerBits 750 := by
  ext r
  simp only [factors, List.mem_toFinset, List.mem_filter, List.mem_map, List.mem_range,
    mem_primePowerBits]
  constructor
  · rintro ⟨⟨n,hn,rfl⟩,hr⟩
    obtain ⟨p,j,hp,-,he⟩ := (factorTest_ok 3 (n+2) (by omega)).mp hr
    exact ⟨by omega,p,j,hp,he⟩
  · rintro ⟨hr,p,j,hp,rfl⟩
    have hl := (le_self_pow hp.one_le (by positivity : (2:ℕ)^j ≠ 0))
    have hp2 := hp.two_le
    refine ⟨⟨p^(2^j)-2,by omega,by omega⟩, (factorTest_ok 3 _ hr).mpr ⟨p,j,hp,?_,rfl⟩⟩
    by_contra! hj
    have w : 2^16 ≤ p^(2^j) := by
      calc 2^16 ≤ p^16 := Nat.pow_le_pow_left hp.two_le _
           _ ≤ p^(2^j) := Nat.pow_le_pow_right hp.pos (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) hj)
    omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small_filter : factors 16 = (factors 750).filter (· ≤ 16) := by decide +kernel

theorem finite_split :
    (factors 750).toFinset = mediumFactors.toFinset ∪ (factors 16).toFinset := by
  rw [small_filter]
  ext r
  simp only [mediumFactors, List.mem_toFinset, Finset.mem_union, List.mem_filter, decide_eq_true_eq]
  grind

theorem full_split {B : ℕ} (hB : 750 ≤ B) :
    primePowerBits B = ((primePowerBits B).filter (750 < ·) ∪ mediumFactors.toFinset) ∪
      (factors 16).toFinset := by
  rw [Finset.union_assoc, ← finite_split, cert_factors]
  ext r
  simp only [Finset.mem_union, Finset.mem_filter, mem_primePowerBits]
  grind

end A307820Compact

namespace A307820Compact

def gridLE (num den i : Nat) : Prop := den * 1801^i ≤ num * 1800^i

theorem search_bracket (num den fuel lo hi : Nat) (hne : lo < hi)
    (hwidth : hi ≤ lo + 2^fuel) (hl : gridLE num den lo)
    (hu : hi = top+1 ∨ ¬gridLE num den hi) :
    let k := search num den fuel lo hi
    lo ≤ k ∧ k < hi ∧ gridLE num den k ∧ (k+1 = top+1 ∨ ¬gridLE num den (k+1)) := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [Nat.pow_zero] at hwidth
    have hh : lo+1 = hi := by omega
    simpa [search, hh, hl, hne] using hu
  | succ f ih =>
    simp only [search]
    split
    next h =>
      have hh : lo+1 = hi := by omega
      simpa [hh, hl, hne] using hu
    next h =>
      split
      next hmid =>
        have wb := hwidth
        rw [Nat.pow_succ] at wb
        have res := ih ((lo+hi)/2) hi (by omega) (by omega) hmid hu
        exact ⟨by omega, res.2⟩
      next hmid =>
        have wb := hwidth
        rw [Nat.pow_succ] at wb
        have res := ih lo ((lo+hi)/2) (by omega) (by omega) hl (Or.inr hmid)
        exact ⟨res.1, by omega, res.2.2⟩

theorem indices_bracket (num den : Nat) (h : den ≤ num) :
    let k := (indices num den).1
    k ≤ top ∧ gridLE num den k ∧ (k=top ∨ ¬gridLE num den (k+1)) := by
  have res := search_bracket num den 10 0 (top+1) (by decide) (by decide)
    (by simpa [gridLE] using h) (Or.inl rfl)
  change search num den 10 0 (top+1) ≤ top ∧ _
  exact ⟨by omega, res.2.2.1, by
    change search num den 10 0 (top+1) = top ∨ _
    rcases res.2.2.2 with w | w
    · exact Or.inl (by omega)
    · exact Or.inr w⟩

end A307820Compact

namespace A307820Compact

def rowAt (row : Row) (i : Nat) : Bounds := (row[i]?).getD (0,0)

def padAt (row : Row) (shift index : Nat) : Bounds :=
  if index < shift then (q,q) else rowAt row (index-shift)

theorem row_length (r : Nat) (a l u : Row) (h₁ : a.length ≤ l.length) (h₂ : a.length ≤ u.length) :
    (stepList r a l u).length = a.length := by
  induction a generalizing l u with
  | nil => rfl
  | cons x xs ih =>
    cases l <;> cases u <;> simp_all [stepList]

theorem row_read (r i : Nat) (a l u : Row) (h₁ : i < a.length) (h₂ : i < l.length)
    (h₃ : i < u.length) :
    rowAt (stepList r a l u) i = mix r (rowAt a i) ((rowAt l i).1, (rowAt u i).2) := by
  induction i generalizing a l u with
  | zero => cases a <;> cases l <;> cases u <;> simp_all [stepList, rowAt]
  | succ i ih =>
    cases a <;> cases l <;> cases u <;> simp_all [stepList, rowAt]

theorem pad_read (row : Row) (d i : Nat) : rowAt (List.replicate d (q,q) ++ row) i = padAt row d i := by
  unfold padAt rowAt
  by_cases h : i < d
  · simpa [h] using congrArg (fun v : Option Bounds => v.getD (0,0))
      (List.getElem?_append_left (l₂ := row) (by simpa using h : i < (List.replicate d (q,q)).length))
  · simp [h, List.getElem?_append_right, Nat.le_of_not_gt h]

theorem medium_length (row : Row) (r l u : Nat) : (mediumStep row r l u).length = row.length :=
  row_length _ _ _ _ (by simp) (by simp)

theorem medium_read (row : Row) (r l u i : Nat) (hi : i < row.length) :
    rowAt (mediumStep row r l u) i = mix r (rowAt row i) ((padAt row l i).1, (padAt row u i).2) := by
  unfold mediumStep
  rw [row_read _ _ _ _ _ hi (by simp; omega) (by simp; omega), pad_read, pad_read]

end A307820Compact

namespace A307820Compact
open InfinitaryDensity

noncomputable def gridUnit : ℝ := Real.log (1801/1800)
noncomputable def bitWeight (r : ℕ) : ℝ := Real.log (1 + 1/(r:ℝ))
noncomputable def closedTail (s : Finset ℕ) (t : ℝ) : ℝ :=
  blockMean s bitWeight (fun v => if t ≤ v then 1 else 0)

theorem gridUnit_pos : 0 < gridUnit := Real.log_pos (by norm_num)
theorem bitWeight_nonneg (r : ℕ) : 0 ≤ bitWeight r :=
  Real.log_nonneg (le_add_of_nonneg_right (by positivity))

theorem oneMean (s : Finset ℕ) : blockMean s bitWeight (fun _ => 1) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [blockMean, configMass]
  | insert r s hr ih => rw [blockMean_insert _ hr, ih]; field_simp

theorem mass_nonneg (s a : Finset ℕ) : 0 ≤ configMass s a := by
  apply Finset.prod_nonneg
  intro r _
  split <;> positivity

theorem closedTail_nonpos (s : Finset ℕ) {t : ℝ} (ht : t ≤ 0) : closedTail s t = 1 := by
  rw [← oneMean s]
  unfold closedTail blockMean
  apply Finset.sum_congr rfl
  intro a _
  dsimp only
  rw [if_pos (ht.trans (Finset.sum_nonneg fun r _ => bitWeight_nonneg r))]

theorem closedTail_nonneg (s : Finset ℕ) (t : ℝ) : 0 ≤ closedTail s t := by
  exact Finset.sum_nonneg fun a _ => mul_nonneg (mass_nonneg s a) (by dsimp only; split <;> norm_num)

theorem closedTail_anti (s : Finset ℕ) : Antitone (closedTail s) := by
  intro x y h
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg s a)
  dsimp only
  split_ifs <;> grind

theorem closedTail_insert (s : Finset ℕ) {r : ℕ} (hr : r ∉ s) (t : ℝ) :
    closedTail (insert r s) t =
      (r : ℝ)/(r+1)*closedTail s t + 1/((r:ℝ)+1)*closedTail s (t-bitWeight r) := by
  unfold closedTail
  rw [blockMean_insert _ hr]
  congr 3
  funext v
  simp only [sub_le_iff_le_add']
  
def Encloses (b : Bounds) (x : ℝ) : Prop := (b.1 : ℝ) ≤ q*x ∧ q*x ≤ b.2

theorem ceilDiv_mul (a r : ℕ) : a ≤ ceilDiv a (r+1) * (r+1) := by
  unfold ceilDiv
  have h := Nat.mod_lt (a+r) (Nat.zero_lt_succ r)
  change (a+r) % (r+1) < r+1 at h
  have e := Nat.mod_add_div (a+r) (r+1)
  rw [Nat.mul_comm (r+1)] at e
  rw [show a+(r+1)-1 = a+r by omega]
  omega

theorem mix_sound (r : ℕ) {a b : Bounds} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (mix r a b) ((r:ℝ)/(r+1)*x + 1/((r:ℝ)+1)*y) := by
  have rp : 0 < (r:ℝ)+1 := by positivity
  have h₁ : ((mix r a b).1 : ℝ)*((r:ℝ)+1) ≤ (r:ℝ)*a.1+b.1 := by
    exact_mod_cast Nat.div_mul_le_self (r*a.1+b.1) (r+1)
  have h₂ : (r:ℝ)*a.2+b.2 ≤ ((mix r a b).2:ℝ)*((r:ℝ)+1) := by
    exact_mod_cast ceilDiv_mul (r*a.2+b.2) r
  rcases ha with ⟨hal,hau⟩
  rcases hb with ⟨hbl,hbu⟩
  constructor
  · field_simp
    nlinarith only [h₁, hbl, mul_le_mul_of_nonneg_left hal (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  · field_simp
    nlinarith only [h₂, hbu, mul_le_mul_of_nonneg_left hau (Nat.cast_nonneg r : (0:ℝ) ≤ r)]


theorem gridLE_log {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (k : ℕ) :
    gridLE n d k ↔ (k:ℝ)*gridUnit ≤ Real.log ((n:ℝ)/d) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  unfold gridUnit
  rw [← Real.log_pow, Real.log_le_log_iff (by positivity) (by positivity), div_pow,
    div_le_div_iff₀ (by positivity) hd']
  unfold gridLE
  rw [mul_comm (1801^k : ℝ)]
  exact_mod_cast Iff.rfl

theorem indices_lower {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) :
    ((indices n d).1:ℝ)*gridUnit ≤ Real.log ((n:ℝ)/d) :=
  (gridLE_log (hd.trans_le hn) hd _).mp (indices_bracket n d hn).2.1

theorem indices_upper {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) (htop : (indices n d).2 ≤ top) :
    Real.log ((n:ℝ)/d) ≤ ((indices n d).2:ℝ)*gridUnit := by
  let k := (indices n d).1
  have br := (indices_bracket n d hn).2
  change gridLE n d k ∧ (k = top ∨ ¬gridLE n d (k+1)) at br
  have he : (indices n d).2 = if d*1801^k = n*1800^k then k else k+1 := by
    simp [indices,k]
  rw [he] at htop ⊢
  by_cases heq : d*1801^k = n*1800^k
  · rw [if_pos heq]
    have hn' : (0:ℝ) < n := by exact_mod_cast hd.trans_le hn
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    unfold gridUnit
    rw [← Real.log_pow, Real.log_le_log_iff (by positivity) (by positivity), div_pow,
      div_le_div_iff₀ hd' (by positivity)]
    rw [mul_comm (1801^k : ℝ)]
    exact_mod_cast heq.ge
  · rw [if_neg heq] at htop ⊢
    rcases br.2 with hk | hk
    · omega
    · exact le_of_not_ge (fun h => hk ((gridLE_log (hd.trans_le hn) hd _).mpr h))


theorem closedTail_le_one (s : Finset ℕ) (t : ℝ) : closedTail s t ≤ 1 := by
  by_cases ht : t ≤ 0
  · exact (closedTail_nonpos s ht).le
  · exact (closedTail_anti s (le_of_not_ge ht)).trans (closedTail_nonpos s (le_refl 0)).le

def GridOK (s : Finset ℕ) (row : Row) : Prop :=
  row.length = top+1 ∧ ∀ i ≤ top, Encloses (rowAt row i) (closedTail s ((i:ℝ)*gridUnit))

theorem medium_sound (s : Finset ℕ) (row : Row) (r l u : ℕ) (hr : r ∉ s)
    (hgrid : GridOK s row) (hlo : (l:ℝ)*gridUnit ≤ bitWeight r)
    (hhi : bitWeight r ≤ (u:ℝ)*gridUnit) :
    GridOK (insert r s) (mediumStep row r l u) := by
  refine ⟨(medium_length _ _ _ _).trans hgrid.1, ?_⟩
  intro i hi
  rw [medium_read _ _ _ _ _ (by rw [hgrid.1]; omega), closedTail_insert _ hr]
  apply mix_sound r (hgrid.2 i hi)
  have hq : (0:ℝ) ≤ q := Nat.cast_nonneg _
  constructor
  · by_cases h : i < l
    · rw [padAt, if_pos h]
      have hx : (i:ℝ)*gridUnit-bitWeight r ≤ 0 := by
        have := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ l by exact_mod_cast h.le) gridUnit_pos.le
        linarith
      rw [closedTail_nonpos s hx]; simp
    · rw [padAt, if_neg h]
      apply (hgrid.2 (i-l) (by omega)).1.trans
      apply mul_le_mul_of_nonneg_left _ hq
      apply closedTail_anti s
      rw [Nat.cast_sub (by omega : l ≤ i)]
      linarith
  · change (q:ℝ) * closedTail s ((i:ℝ)*gridUnit-bitWeight r) ≤ (padAt row u i).2
    by_cases h : i < u
    · rw [padAt, if_pos h]
      simpa using mul_le_mul_of_nonneg_left (closedTail_le_one s ((i:ℝ)*gridUnit-bitWeight r)) hq
    · rw [padAt, if_neg h]
      apply le_trans _ (hgrid.2 (i-u) (by omega)).2
      apply mul_le_mul_of_nonneg_left _ hq
      apply closedTail_anti s
      rw [Nat.cast_sub (by omega : u ≤ i)]
      linarith

end A307820Compact

namespace A307820Compact

def TailMarkov (s : Finset ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ top →
    let x := closedTail s ((i:ℝ)*gridUnit)
    x ≤ 64 / (100*(i:ℝ)) ∧ x ≤ 123 / (100*(i:ℝ)^2) ∧ x ≤ 320 / (100*(i:ℝ)^3)

private theorem round_bound (n d : ℕ) (hd : 0 < d) (x : ℝ) (hx : x ≤ (n:ℝ)/d) :
    (q:ℝ)*x ≤ ceilDiv (q*n) d := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hd' : 0 < (d:ℝ)+1 := by positivity
  have h := ceilDiv_mul (q*n) d
  have h₀ : (q:ℝ)*n ≤ ceilDiv (q*n) (d+1)*((d:ℝ)+1) := by exact_mod_cast h
  rw [Nat.cast_succ] at hx
  have hh := mul_le_mul_of_nonneg_left ((le_div_iff₀ hd').mp hx) (Nat.cast_nonneg q (α := ℝ))
  exact le_of_mul_le_mul_right (by nlinarith only [hh,h₀]) hd'

theorem initial_sound (s : Finset ℕ) (h : TailMarkov s) : GridOK s initial := by
  refine ⟨by simp [initial], ?_⟩
  intro i hi
  cases i with
  | zero =>
    simp [rowAt, initial, Encloses, closedTail_nonpos s (le_refl 0)]
  | succ i =>
    have hm := h (i+1) (by omega) hi
    have hh : i < top := by omega
    have r₁ := round_bound 64 (100*(i+1)) (by positivity) (closedTail s (((i+1:ℕ):ℝ)*gridUnit)) (by exact_mod_cast hm.1)
    have r₂ := round_bound 123 (100*(i+1)^2) (by positivity) (closedTail s (((i+1:ℕ):ℝ)*gridUnit)) (by exact_mod_cast hm.2.1)
    have r₃ := round_bound 320 (100*(i+1)^3) (by positivity) (closedTail s (((i+1:ℕ):ℝ)*gridUnit)) (by exact_mod_cast hm.2.2)
    have r₀ := mul_le_mul_of_nonneg_left (closedTail_le_one s (((i+1:ℕ):ℝ)*gridUnit)) (Nat.cast_nonneg q (α := ℝ))
    rw [mul_one] at r₀
    simp only [rowAt, initial, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem (by simpa using hh : i < (List.range top).length), List.getElem_range, Option.map_some, Option.getD_some]
    constructor
    · simp only [Prod.fst, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (closedTail_nonneg _ _)
    · push_cast at r₀ r₁ r₂ r₃ ⊢
      exact le_min r₀ (le_min r₁ (le_min r₂ r₃))

end A307820Compact

namespace A307820Compact

private theorem leaf_sound (s : Finset ℕ) (row : Row) (hr : GridOK s row) (n d : ℕ)
    (hd : 0 < d) (hnd : d ≤ n) :
    let z := indices n d
    Encloses (((row[z.2]?).getD (0,0)).1, row[z.1]!.2) (closedTail s (Real.log ((n:ℝ)/d))) := by
  dsimp only
  have hk := (indices_bracket n d hnd).1
  have hq : (0:ℝ) ≤ q := Nat.cast_nonneg _
  constructor
  · by_cases hu : (indices n d).2 ≤ top
    · apply (hr.2 (indices n d).2 hu).1.trans
      exact mul_le_mul_of_nonneg_left (closedTail_anti s (indices_upper hd hnd hu)) hq
    · have hnone : row[(indices n d).2]? = none := List.getElem?_eq_none (by rw [hr.1]; omega)
      simp only [hnone, Option.getD_none, Nat.cast_zero]
      exact mul_nonneg hq (closedTail_nonneg s _)
  · apply le_trans (mul_le_mul_of_nonneg_left (closedTail_anti s (indices_lower hd hnd)) hq)
    have hrow : (indices n d).1 < row.length := by rw [hr.1]; omega
    simpa only [rowAt, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hrow, Option.getD_some] using (hr.2 (indices n d).1 hk).2

private theorem log_shift (n d r : ℕ) (hn : 0 < n) (hd : 0 < d) (hr : 0 < r) :
    Real.log (2*(d*r:ℕ)/(n*(r+1):ℕ) : ℝ) =
      Real.log (2*(d:ℝ)/n)-bitWeight r := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  unfold bitWeight
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1
  push_cast
  field_simp

private theorem succeed {n d : ℕ} (hn : 0 < n) (u : Finset ℕ) (h : 2*d ≤ n) :
      Encloses (q,q) (closedTail u (Real.log (2*(d:ℝ)/n))) := by
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have he : (2*(d:ℝ)/n) ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast h)
    rw [closedTail_nonpos u (Real.log_nonpos (by positivity) he)]
    simp [Encloses]

theorem prefix_sound (s : Finset ℕ) (row : Row) (hgrid : GridOK s row) (rs : List ℕ)
    (hnd : rs.Nodup) (hs : ∀ r ∈ rs, r ∉ s ∧ 0 < r) (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    Encloses (prefixBounds row rs n d) (closedTail (s ∪ rs.toFinset) (Real.log (2*(d:ℝ)/n))) := by
  induction rs generalizing n d with
  | nil =>
    rw [prefixBounds]
    split
    next h => exact succeed hn _ h
    next h =>
      simpa using leaf_sound s row hgrid (2*d) n hn (by omega)
  | cons r rs ih =>
    rw [prefixBounds]
    split
    next h => exact succeed hn _ h
    next h =>
      have hr := hs r (by simp)
      have tail := fun a (ha : a ∈ rs) => hs a (by simp [ha])
      have hnew : r ∉ s ∪ rs.toFinset := by simpa [hr.1] using (List.nodup_cons.mp hnd).1
      rw [List.toFinset_cons, Finset.union_insert, closedTail_insert _ hnew]
      apply mix_sound r (ih (List.nodup_cons.mp hnd).2 tail n d hn hd)
      rw [← log_shift n d r hn hd hr.2]
      exact ih (List.nodup_cons.mp hnd).2 tail (n*(r+1)) (d*r) (by positivity) (Nat.mul_pos hd hr.2)

end A307820Compact

namespace A307820Compact
open InfinitaryDensity

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem medium_ok_list : mediumFactors.Nodup ∧ mediumFactors.all (fun r =>
    decide (16 < r ∧ r ≤ 750 ∧ (indices (r+1) r).2 ≤ top)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small_ok_list : (factors 16).Nodup ∧ (factors 16).all (fun r =>
    decide (0 < r ∧ r ≤ 16)) = true := by decide +kernel

theorem medium_fold (s : Finset ℕ) (row : Row) (hgrid : GridOK s row) (rs : List ℕ)
    (hn : rs.Nodup) (hs : ∀ r ∈ rs, r ∉ s ∧ 0 < r ∧ (indices (r+1) r).2 ≤ top) :
    GridOK (s ∪ rs.toFinset) (rs.foldl update row) := by
  induction rs generalizing s row with
  | nil => simpa using hgrid
  | cons r rs ih =>
    have h := hs r (by simp)
    have hr' : (0:ℝ) < r := by exact_mod_cast h.2.1
    have he : Real.log (((r+1:ℕ):ℝ)/r) = bitWeight r := by
      unfold bitWeight
      congr 1
      push_cast
      field_simp
    have lo := indices_lower h.2.1 (Nat.le_succ r)
    have up := indices_upper h.2.1 (Nat.le_succ r) h.2.2
    rw [he] at lo up
    have hg : GridOK (insert r s) (update row r) := medium_sound s row r _ _ h.1 hgrid lo up
    have hh : ∀ a ∈ rs, a ∉ insert r s ∧ 0 < a ∧ (indices (a+1) a).2 ≤ top := by
      intro a ha
      obtain ⟨hna,hp⟩ := hs a (List.mem_cons_of_mem r ha)
      have hn' : a ≠ r := by rintro rfl; exact (List.nodup_cons.mp hn).1 ha
      exact ⟨by simp [hn',hna],hp⟩
    simpa [Finset.insert_union, Finset.union_insert] using ih (insert r s) (update row r) hg (List.nodup_cons.mp hn).2 hh

theorem finite_certificate {B : ℕ} (hB : 750 ≤ B)
    (hm : TailMarkov ((primePowerBits B).filter (750 < ·))) :
    (125555621 : ℝ)/1000000000 ≤ closedTail (primePowerBits B) (Real.log 2) ∧
    closedTail (primePowerBits B) (Real.log 2) ≤ (125986915 : ℝ)/1000000000 := by
  let t := (primePowerBits B).filter (750 < ·)
  have med (r : ℕ) (hr : r ∈ mediumFactors) :
      16 < r ∧ r ≤ 750 ∧ (indices (r+1) r).2 ≤ top := of_decide_eq_true (List.all_eq_true.mp medium_ok_list.2 r hr)
  have sm (r : ℕ) (hr : r ∈ factors 16) : 0 < r ∧ r ≤ 16 :=
    of_decide_eq_true (List.all_eq_true.mp small_ok_list.2 r hr)
  have mdisj : ∀ r ∈ mediumFactors, r ∉ t ∧ 0 < r ∧ (indices (r+1) r).2 ≤ top := by
    intro r hr
    have h := med r hr
    exact ⟨fun ht => (Nat.not_lt.mpr h.2.1) (Finset.mem_filter.mp ht).2, by omega, h.2.2⟩
  have rowgood := medium_fold t initial (initial_sound _ hm) mediumFactors medium_ok_list.1 mdisj
  have sdisj : ∀ r ∈ factors 16, r ∉ t ∪ mediumFactors.toFinset ∧ 0 < r := by
    intro r hr
    have h := sm r hr
    refine ⟨?_,h.1⟩
    intro hm'
    rcases Finset.mem_union.mp hm' with ht | hmed
    · have := (Finset.mem_filter.mp ht).2
      omega
    · have := (med r (List.mem_toFinset.mp hmed)).1
      omega
  have en := prefix_sound (t ∪ mediumFactors.toFinset) _ rowgood _ small_ok_list.1 sdisj 1 1 (by decide) (by decide)
  change Encloses result _ at en
  rw [resultExact] at en
  rw [full_split hB]
  change (125555621:ℝ)/1000000000 ≤ closedTail ((t ∪ _) ∪ _) (Real.log 2) ∧ _
  norm_num [Encloses,q] at en
  rw [← Finset.union_assoc] at en
  change _ ≤ closedTail ((t ∪ mediumFactors.toFinset) ∪ (factors 16).toFinset) (Real.log 2) ∧
    closedTail ((t ∪ mediumFactors.toFinset) ∪ (factors 16).toFinset) (Real.log 2) ≤ _
  constructor <;> linarith only [en.1,en.2]

end A307820Compact

namespace A307820Compact
open InfinitaryDensity

set_option maxRecDepth 6000 in
theorem omitted_grid_bounds (B i : ℕ) (hi : 0 < i) :
    let s := primePowerBits B \ primePowerBits 750
    let x := closedTail s ((i:ℝ)*gridUnit)
    x ≤ 64/(100*(i:ℝ)) ∧ x ≤ 123/(100*(i:ℝ)^2) ∧ x ≤ 320/(100*(i:ℝ)^3) := by
  let s := primePowerBits B \ primePowerBits 750
  have hs (r) (hr : r ∈ s) : 750 < r ∧ ∃ p k : ℕ, p.Prime ∧ r = p^(2^k) := by
    change r ∈ primePowerBits B \ primePowerBits 750 at hr
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hr
    have h := (mem_primePowerBits.mp hm).2
    rw [mem_primePowerBits] at hn
    exact ⟨by by_contra! hle; exact hn ⟨hle,h⟩,h⟩
  obtain ⟨h₁,h₂,h₃⟩ := wheel_tail_moments s hs
  have hw : A307820Compact.bitWeight = (fun r : ℕ => Real.log (1 + 1/(r:ℝ))) := by funext r; rfl
  have H := compact_tail_bounds s (i:ℝ) (by exact_mod_cast hi)
    (le_trans h₁ (by norm_num)) (le_trans h₂ (by norm_num)) (le_trans h₃ (by norm_num))
  simp only [s, closedTail, gridUnit, hw, pow_one] at H ⊢
  exact H

end A307820Compact

open InfinitaryDensity A307820Compact Filter

theorem OMA.solution : type_of% @OMA.S_oeis_a307820.main := by
  apply registered_of_model_bounds (125555621/1000000000) (125986915/1000000000)
    (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop 750] with B hB
  apply finite_certificate hB
  have he : (primePowerBits B).filter (750 < ·) = primePowerBits B \ primePowerBits 750 := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_sdiff, mem_primePowerBits]
    grind
  rw [he]
  intro i hi _
  exact omitted_grid_bounds B i hi
