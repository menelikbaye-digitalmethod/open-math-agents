import OMAStatements.S_mo_361432

/-!
For each positive width w, shifting a block one prime to the right strictly
increases its sum. Chebyshev's lower bound supplies a contribution of at least
a constant times x / (w log x). We will add these contributions for finitely
many widths, bounding their pairwise intersections along a common sequence of x.
-/
namespace ConsecutivePrimeSums

open Finset Asymptotics Filter Real
open OMA.S_mo_361432

noncomputable abbrev primeAt := Nat.nth Nat.Prime

noncomputable def block (w i : ℕ) := ∑ j ∈ range w, primeAt (i + j)

lemma block_strict {w : ℕ} (hw : 0 < w) : StrictMono (block w) := by
  intro i j hij
  apply Finset.sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hw.ne')
  intro k hk
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : i + k < j + k)

lemma block_eq_interval {w : ℕ} (hw : 0 < w) (i : ℕ) :
    block w i = ∑ k ∈ Icc i (i + w - 1), primeAt k := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp [block, show i + w - 1 + 1 = i + w by omega]

def starts (w x : ℕ) := range ((x / w).primeCounting + 1 - w)

noncomputable def values (w x : ℕ) := (starts w x).image (block w)

lemma prime_le_of_start {i j w x : ℕ} (hi : i ∈ starts w x) (hj : j < w) :
    primeAt (i + j) ≤ x / w := by
  have hi' := mem_range.mp hi
  apply Nat.lt_succ_iff.mp
  apply Nat.nth_lt_of_lt_count
  change i + j < (x / w).primeCounting
  omega

lemma values_card {w : ℕ} (hw : 0 < w) (x : ℕ) :
    (values w x).card = (x / w).primeCounting + 1 - w := by
  simp [values, card_image_of_injective _ (block_strict hw).injective, starts]

noncomputable def counted (x : ℕ) : Finset ℕ := by
  classical
  exact (range (x + 1)).filter fun m =>
    ∃ i j : ℕ, i ≤ j ∧ (∑ k ∈ Icc i j, primeAt k) = m

lemma count_eq (x : ℕ) : countSums (x : ℝ) = (counted x).card := by
  simp [countSums, counted]

lemma values_subset {w : ℕ} (hw : 0 < w) (x : ℕ) : values w x ⊆ counted x := by
  classical
  intro s hs
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
  have h : block w i ≤ w * (x / w) := by
    calc block w i ≤ ∑ _j ∈ range w, x / w := by
          exact sum_le_sum fun j hj => prime_le_of_start hi (mem_range.mp hj)
      _ = _ := by simp
  have := Nat.mul_div_le x w
  apply mem_filter.mpr
  exact ⟨mem_range.mpr (by omega), i, i+w-1, by omega, (block_eq_interval hw _).symm⟩

lemma many_values (w : ℕ) (hw : 0 < w) :
    ∀ᶠ x : ℕ in atTop, (Real.log 2 / (4 * w)) * x ≤
      (values w x).card * Real.log x := by
  have hw' : 0 < (w : ℝ) := by exact_mod_cast hw
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < Real.log 2 / (8 * w * (w + 1)) := by positivity
  have ht : Tendsto (fun x : ℕ => (x : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have he := ht.eventually (Real.isLittleO_log_id_atTop.bound hc)
  filter_upwards [he, eventually_ge_atTop (2 * w)] with x hlog hx
  have hq : 2 ≤ x / w := (Nat.le_div_iff_mul_le hw).2 hx
  have hupper : x / w ≤ x := Nat.div_le_self ..
  have hround : x < (x / w + 1) * w := by simpa [mul_comm] using Nat.lt_mul_div_succ x hw
  have hround' : (x : ℝ) ≤ 2 * (x / w : ℕ) * w := by
    exact_mod_cast (show x ≤ 2 * (x / w) * w by nlinarith [Nat.mul_le_mul_right w (show x / w + 1 ≤ 2 * (x / w) by omega)])
  have hlq : 0 < Real.log (x / w : ℕ) := Real.log_pos (by exact_mod_cast (show 1 < x / w by omega))
  have hlx : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg _
  have hlog' : Real.log (x + 1 : ℝ) ≤ Real.log 2 / (8 * w * (w + 1)) * (x + 1) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by simp : (1:ℝ) ≤ x+1)),
      abs_of_nonneg (by positivity : 0 ≤ (x:ℝ) + 1)] using hlog
  have hsmall : (w + 1 : ℝ) * Real.log (x + 1 : ℝ) ≤ Real.log 2 * x / (4 * w) := by
    have hh := mul_le_mul_of_nonneg_left hlog' (by positivity : 0 ≤ (w : ℝ) + 1)
    field_simp at hh ⊢
    nlinarith [mul_nonneg htwo.le (by exact_mod_cast (show 0 ≤ x-1 by omega) : (0:ℝ) ≤ ((x-1:ℕ):ℝ)),
      show (1:ℝ) ≤ x by exact_mod_cast (show 1 ≤ x by omega)]
  have hp := (div_le_iff₀ hlq).mp (Chebyshev.pi_ge (x / w))
  have hlogqx : Real.log (x / w : ℕ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hupper)
  have hlogqx' : Real.log ((x / w : ℕ) + 1 : ℝ) ≤ Real.log (x + 1 : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (Nat.add_le_add_right hupper 1))
  have hlogsucc : Real.log (x : ℝ) ≤ Real.log (x + 1 : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < x by omega)) (by linarith)
  have hn : (x / w).primeCounting ≤ (values w x).card + w := by rw [values_card hw]; omega
  have hn' : ((x / w).primeCounting : ℝ) * Real.log (x / w : ℕ) ≤
      ((values w x).card + w : ℝ) * Real.log x := by
    gcongr
    exact_mod_cast hn
  have h1 : Real.log 2 * x / (2 * w) ≤ (x / w : ℕ) * Real.log 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hround' htwo.le]
  nlinarith [mul_le_mul_of_nonneg_left hlogsucc hw'.le,
    show Real.log 2 / (4 * w) * x = Real.log 2 * x / (4*w) by ring,
    show Real.log 2 * x / (2 * w) = 2 * (Real.log 2 * x / (4 * w)) by ring]

/-- The distance between the first and last primes of a block. -/
noncomputable def gap (w i : ℕ) : ℕ := primeAt (i + (w-1)) - primeAt i

noncomputable def goodStarts (w x z b : ℕ) :=
  (starts w x).filter fun i => z < primeAt i ∧ w * gap w i ≤ b

noncomputable def goodValues (w x z b : ℕ) := (goodStarts w x z b).image (block w)

-- Summing the spans of sliding blocks counts each consecutive gap at most k times.
lemma shift_gap_sum {y : ℕ} {f : ℕ → ℕ} (hf : Monotone f) (hy : ∀ i, f i ≤ y) (n k : ℕ) :
    ∑ i ∈ range n, (f (i+k) - f i) ≤ k*y := by
  induction k with
  | zero => simp
  | succ k ih =>
    have H (i : ℕ) : f (i+(k+1)) - f i =
        (f (i+k) - f i) + (f (i+k+1) - f (i+k)) := by
      have := hf (show i ≤ i+k by omega)
      have := hf (show i+k ≤ i+k+1 by omega)
      rw [← Nat.add_assoc]; omega
    simp_rw [H, sum_add_distrib]
    have h1 : ∑ i ∈ range n, (f (i+k+1) - f (i+k)) = f (n+k) - f k := by
      simpa [add_assoc, add_comm 1 k] using (sum_range_tsub (f := fun i => f (i+k))
        (fun i j hij => hf (by omega)) n)
    rw [h1, Nat.succ_mul]; have := hy (n+k); omega

lemma gap_sum {w : ℕ} (hw : 0 < w) (x : ℕ) :
    ∑ i ∈ starts w x, gap w i ≤ w*x := by
  let f i := min (primeAt i) x
  have hm := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
  have H := shift_gap_sum (f := f) (fun i j hij => min_le_min_right _ (hm hij))
    (fun _ => min_le_right _ _) ((x/w).primeCounting+1-w) (w-1)
  have h (i : ℕ) (hi : i ∈ starts w x) (j : ℕ) (hj : j < w) : f (i+j) = primeAt (i+j) :=
    min_eq_left ((prime_le_of_start hi hj).trans (Nat.div_le_self ..))
  change (∑ i ∈ starts w x, _) ≤ _ at H
  refine le_trans (le_of_eq (sum_congr rfl (g := fun i => f (i+(w-1)) - f i) ?_)) (H.trans (Nat.mul_le_mul_right x (by omega)))
  intro i hi
  rw [h i hi _ (by omega), show f i = primeAt i by simpa using h i hi 0 hw]
  rfl

lemma good_card {w : ℕ} (hw : 0 < w) (x z b : ℕ) :
    (values w x).card ≤ (goodValues w x z b).card + (z+1) + (w*w*x / (b+1)) := by
  classical
  let s := starts w x
  let early := s.filter fun i => primeAt i ≤ z
  let wide := s.filter fun i => b < w*gap w i
  have hwide : wide.card*(b+1) ≤ w*w*x := by
    calc _ = ∑ _i ∈ wide, (b+1) := by simp
         _ ≤ ∑ i ∈ wide, w*gap w i := sum_le_sum fun i hi => (show b < w*gap w i from (mem_filter.mp hi).2)
         _ ≤ ∑ i ∈ s, w*gap w i := sum_le_sum_of_subset (filter_subset ..)
         _ ≤ _ := by rw [← mul_sum, mul_assoc]; exact Nat.mul_le_mul_left _ (gap_sum hw x)
  have hearly : early ⊆ range (z+1) := by
    intro i hi
    have := (mem_filter.mp hi).2
    have := Nat.add_two_le_nth_prime i
    apply mem_range.mpr; dsimp [primeAt] at *; omega
  have hsub : s ⊆ goodStarts w x z b ∪ early ∪ wide := by
    intro i hi
    simp only [mem_union, goodStarts, early, wide, mem_filter]
    change i ∈ s at hi
    grind
  have hsmall := (card_le_card hearly).trans_eq (card_range _)
  have hbig := (Nat.le_div_iff_mul_le (by omega : 0 < b+1)).mpr hwide
  have hct := card_le_card hsub
  have hu1 := card_union_le (goodStarts w x z b ∪ early) wide
  have hu2 := card_union_le (goodStarts w x z b) early
  simp only [values, goodValues, card_image_of_injective _ (block_strict hw).injective]
  change s.card ≤ _
  omega

/-- For a block of sum s, record w*p + b - s for each of its primes p.
On the retained blocks these offsets lie between zero and 2*b and sum to w*b.
Thus the first w-1 offsets determine the last. -/
noncomputable def offsets (w i b : ℕ) := (range w).image (fun j => w*primeAt (i+j)+b-block w i)

lemma offset_spec {w i b : ℕ} (hw : 0 < w) (hg : w*gap w i ≤ b) {j : ℕ} (hj : j < w) :
    block w i ≤ w*primeAt (i+j)+b ∧ w*primeAt (i+j)+b-block w i ≤ 2*b := by
  let lo := primeAt i
  let hi := primeAt (i+(w-1))
  have hm := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
  have hh (k : ℕ) (hk : k < w) : lo ≤ primeAt (i+k) ∧ primeAt (i+k) ≤ hi :=
    ⟨hm (by omega),hm (by omega)⟩
  have h1 : w*lo ≤ block w i := by
    simpa [block] using sum_le_sum (s := range w) (fun k hk => (hh k (mem_range.mp hk)).1)
  have h2 : block w i ≤ w*hi := by
    simpa [block] using sum_le_sum (s := range w) (fun k hk => (hh k (mem_range.mp hk)).2)
  change w*(hi-lo) ≤ b at hg
  rw [Nat.mul_sub] at hg
  have := Nat.mul_le_mul_left w (hh j hj).1
  have := Nat.mul_le_mul_left w (hh j hj).2
  omega

lemma offsets_card {w i b : ℕ} (hw : 0 < w) (hg : w*gap w i ≤ b) : (offsets w i b).card = w := by
  rw [offsets, card_image_of_injOn, card_range]
  intro j hj k hk he
  have h1 := (offset_spec hw hg (mem_range.mp hj)).1
  have h2 := (offset_spec hw hg (mem_range.mp hk)).1
  simp only at he
  have hh : w*primeAt (i+j) = w*primeAt (i+k) := by omega
  have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective (Nat.eq_of_mul_eq_mul_left hw hh)
  omega

def patterns (w b : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (univ : Finset (Fin w → Fin (2*b+1))).image fun v =>
    insert ((w+1)*b - ∑ j, (v j).val) (univ.image fun j => (v j).val)

lemma patterns_card (w b : ℕ) : (patterns w b).card ≤ (2*b+1)^w := by
  classical
  exact card_image_le.trans_eq (by simp)

lemma offsets_mem {w i b : ℕ} (hg : (w+1)*gap (w+1) i ≤ b) :
    offsets (w+1) i b ∈ patterns w b := by
  classical
  let s := block (w+1) i
  let d j := (w+1)*primeAt (i+j)+b-s
  have hd (j : ℕ) (hj : j < w+1) := offset_spec (by omega : 0 < w+1) hg hj
  let v : Fin w → Fin (2*b+1) := fun j => ⟨d j, Nat.lt_succ_of_le (hd _ (by omega)).2⟩
  have hsum : ∑ j ∈ range (w+1), d j = (w+1)*b := by
    have h : ∑ j ∈ range (w+1), (d j + s) = ∑ j ∈ range (w+1), ((w+1)*primeAt (i+j)+b) :=
      sum_congr rfl fun j hj => Nat.sub_add_cancel (hd j (mem_range.mp hj)).1
    simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum] at h
    change _ + (w+1)*s = (w+1)*s + _ at h
    omega
  have hlast : (w+1)*b - ∑ j : Fin w, (v j).val = d w := by
    change (w+1)*b - ∑ j : Fin w, d j = d w
    rw [Fin.sum_univ_eq_sum_range]; rw [sum_range_succ] at hsum; omega
  apply mem_image.mpr
  refine ⟨v, mem_univ _, ?_⟩
  rw [hlast]
  change insert (d w) (univ.image (fun j : Fin w => d j)) = (range (w+1)).image d
  ext u
  simp only [mem_insert, mem_image, mem_univ, true_and, mem_range, Fin.exists_iff]
  constructor
  · rintro (rfl | ⟨j,hj,h⟩)
    · exact ⟨w, by omega, rfl⟩
    · exact ⟨j,by omega,h⟩
  · rintro ⟨j,hj,rfl⟩
    by_cases h : j = w
    · simp [h]
    · exact Or.inr ⟨j,by omega,rfl⟩

-- A shared offset for a collision would give v*p = w*q. Both primes exceed
-- the widths, so divisibility first forces p = q and then v = w.
lemma offsets_disjoint {v w i j b z : ℕ} (hv : 0 < v) (hw : 0 < w)
    (hne : v ≠ w) (hvw : v ≤ z ∧ w ≤ z) (hi : z < primeAt i) (_hj : z < primeAt j)
    (hgv : v*gap v i ≤ b) (hgw : w*gap w j ≤ b) (he : block v i = block w j) :
    Disjoint (offsets v i b) (offsets w j b) := by
  apply disjoint_left.mpr
  intro u hu hu'
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨c,hc,heq⟩ := mem_image.mp hu'
  have h1 := (offset_spec hv hgv (mem_range.mp ha)).1
  have h2 := (offset_spec hw hgw (mem_range.mp hc)).1
  have H : v*primeAt (i+a) = w*primeAt (j+c) := by omega
  have hp := Nat.prime_nth_prime (i+a)
  have hq := Nat.prime_nth_prime (j+c)
  have Hdiv : primeAt (i+a) ∣ w*primeAt (j+c) := H ▸ dvd_mul_left _ _
  rcases hp.dvd_mul.mp Hdiv with h | h
  · have hle : primeAt (i+a) ≤ w := Nat.le_of_dvd hw h
    have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_add_right i a)
    change primeAt i ≤ primeAt (i+a) at this; omega
  · have hh := (Nat.prime_dvd_prime_iff_eq hp hq).mp h
    change primeAt (i+a) = primeAt (j+c) at hh
    rw [hh] at H
    exact hne (Nat.eq_of_mul_eq_mul_right hq.pos H)

def residues (b : ℕ) (Q : Finset ℕ) (p : ℕ) : Finset (ZMod p) :=
  Q.image (fun u : ℕ => (b : ZMod p) - u)

lemma residues_card {b p : ℕ} {Q : Finset ℕ} (hQ : ∀ u ∈ Q, u < p) :
    (residues b Q p).card = Q.card := by
  apply card_image_of_injOn
  intro u hu v hv h
  have he : (u : ZMod p) = v := sub_right_inj.mp h
  have hm := (ZMod.natCast_eq_natCast_iff ..).mp he
  change u % p = v % p at hm
  simpa only [Nat.mod_eq_of_lt (hQ _ hu), Nat.mod_eq_of_lt (hQ _ hv)] using hm

def avoiding (P Q : Finset ℕ) (x b : ℕ) :=
  (range (x+1)).filter fun n => ∀ p ∈ P, (n : ZMod p) ∉ residues b Q p

lemma avoid_offset {w i b z p : ℕ} (hw : 0 < w) (hg : w*gap w i ≤ b) (hp : p.Prime)
    (hpw : w < p) (hpz : p ≤ z) (hi : z < primeAt i) :
    (block w i : ZMod p) ∉ residues b (offsets w i b) p := by
  intro h
  obtain ⟨_,hu,hcast⟩ := mem_image.mp h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
  have hh := (offset_spec hw hg (mem_range.mp hj)).1
  rw [Nat.cast_sub hh, Nat.cast_add, Nat.cast_mul] at hcast
  have he : (w : ZMod p)*primeAt (i+j) = 0 := by linear_combination -hcast
  have hdiv := (ZMod.natCast_eq_zero_iff (w*primeAt (i+j)) p).mp (by simpa using he)
  rcases hp.dvd_mul.mp hdiv with h | h
  · exact hpw.not_ge (Nat.le_of_dvd hw h)
  · have he := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_nth_prime _)).mp h
    have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_add_right i j)
    change primeAt i ≤ primeAt (i+j) at this
    change p = primeAt (i+j) at he
    omega

-- For a pair of offset patterns, each offset rules out one residue modulo
-- every sifting prime. Sum the sieve bound over all possible pattern pairs.
lemma pair_bound {P : Finset ℕ} {x w v z b N : ℕ} (hne : v ≠ w)
    (hvw : v+1 ≤ z ∧ w+1 ≤ z)
    (hP : ∀ p ∈ P, p.Prime ∧ max (v+1) (w+1) < p ∧ p ≤ z)
    (hsieve : ∀ Q : Finset ℕ, Q.card = v+w+2 → (∀ u ∈ Q, u ≤ 2*b) →
      (avoiding P Q x b).card ≤ N) :
    (goodValues (v+1) x z b ∩ goodValues (w+1) x z b).card ≤ (2*b+1)^(v+w)*N := by
  classical
  let U := (patterns v b) ×ˢ (patterns w b)
  let f (i : Finset ℕ × Finset ℕ) := if (i.1 ∪ i.2).card = v+w+2 ∧ (∀ u ∈ i.1 ∪ i.2, u ≤ 2*b)
    then avoiding P (i.1 ∪ i.2) x b else ∅
  have hsub : goodValues (v+1) x z b ∩ goodValues (w+1) x z b ⊆ U.biUnion f := by
    intro s hs
    obtain ⟨hs,hs'⟩ := mem_inter.mp hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    obtain ⟨j,hj,he⟩ := mem_image.mp hs'
    obtain ⟨hi,hip,hgi⟩ := mem_filter.mp hi
    obtain ⟨hj,hjp,hgj⟩ := mem_filter.mp hj
    let A := offsets (v+1) i b
    let B := offsets (w+1) j b
    have hd : Disjoint A B := offsets_disjoint (by omega) (by omega) (by omega) hvw hip hjp hgi hgj he.symm
    have hcard : (A ∪ B).card = v+w+2 := by
      rw [card_union_of_disjoint hd,offsets_card (by omega) hgi,offsets_card (by omega) hgj]; omega
    have hbound {l k : ℕ} (hl : 0 < l) (hg : l*gap l k ≤ b) {u} (hu : u ∈ offsets l k b) : u ≤ 2*b := by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu; exact (offset_spec hl hg (mem_range.mp hj)).2
    have hbounds (u) (hu : u ∈ A ∪ B) := (mem_union.mp hu).elim
      (fun h => hbound (by omega) hgi h) (fun h => hbound (by omega) hgj h)
    apply mem_biUnion.mpr
    refine ⟨(A,B),mem_product.mpr ⟨offsets_mem hgi,offsets_mem hgj⟩,?_⟩
    simp only [f, if_pos (And.intro hcard hbounds)]
    apply mem_filter.mpr
    refine ⟨(mem_filter.mp (values_subset (by omega : 0 < v+1) x (mem_image.mpr ⟨i,hi,rfl⟩))).1,?_⟩
    intro p hp h
    obtain ⟨u,hu,hu'⟩ := mem_image.mp h
    obtain ha | hb := mem_union.mp hu
    · exact avoid_offset (by omega) hgi (hP p hp).1 ((le_max_left ..).trans_lt (hP p hp).2.1)
        (hP p hp).2.2 hip (mem_image.mpr ⟨u,ha,hu'⟩)
    · rw [← he] at hu'
      exact avoid_offset (by omega) hgj (hP p hp).1 ((le_max_right ..).trans_lt (hP p hp).2.1)
        (hP p hp).2.2 hjp (mem_image.mpr ⟨u,hb,hu'⟩)
  have hf (i : Finset ℕ × Finset ℕ) (_ : i ∈ U) : (f i).card ≤ N := by
    dsimp [f]
    split_ifs with h
    · exact hsieve _ h.1 h.2
    · simp
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ N hf).trans ?_)
  dsimp [U]
  rw [card_product,pow_add]
  gcongr <;> exact patterns_card _ _

end ConsecutivePrimeSums

namespace PrimeBlockSieve

open Finset Real

/-!
The upper-bound sieve uses inclusion-exclusion through even order. The Chinese
remainder theorem gives the intersection densities over a complete period.
Each incomplete period contributes an error bounded by its length.
-/
lemma periodic_sum (f : ℕ → ℝ) (d : ℕ) (hf : ∀ n, f (n+d) = f n) (q : ℕ) :
    ∑ n ∈ range (q*d), f n = q * ∑ n ∈ range d, f n := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, add_comm (q*d) d, sum_range_add, Nat.cast_succ, add_mul, ← ih]
    simp only [show (fun i => f (d+i)) = f from funext (fun i => by rw [add_comm, hf]), one_mul]
    ac_rfl

lemma periodic_estimate (f : ℕ → ℝ) {d : ℕ} (hd : 0 < d)
    (hf : ∀ n, f (n+d) = f n) (hb : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (x : ℕ) :
    |∑ n ∈ range x, f n - (x : ℝ) / d * ∑ n ∈ range d, f n| ≤ d := by
  have H (s : Finset ℕ) : 0 ≤ ∑ n ∈ s, f n ∧ ∑ n ∈ s, f n ≤ s.card :=
    ⟨sum_nonneg fun i _ => (hb i).1, by simpa using sum_le_sum (s := s) (fun i _ => (hb i).2)⟩
  have hrem : x % d ≤ d := (Nat.mod_lt x hd).le
  have hx := Nat.div_add_mod' x d
  have hp := periodic_sum f d hf (x/d)
  have hsplit := sum_range_add f (x / d * d) (x % d)
  rw [hx] at hsplit
  have hpart : 0 ≤ ∑ j ∈ range (x % d), f (x/d*d+j) := sum_nonneg fun j _ => (hb _).1
  have hpart' : ∑ j ∈ range (x % d), f (x/d*d+j) ≤ d := by
    calc _ ≤ ∑ _j ∈ range (x % d), (1:ℝ) := sum_le_sum fun _ _ => (hb _).2
         _ ≤ _ := by simpa
  have h2 : (x : ℝ) / d = (x/d : ℕ) + (x%d : ℕ) / d := by
    field_simp
    simpa [mul_comm] using (show (x:ℝ) = (x / d : ℕ) * (d : ℝ) + (x % d : ℕ) by exact_mod_cast hx.symm)
  have hmul : ((x%d : ℕ):ℝ) / d * (∑ n ∈ range d, f n) ≤ d := by
    calc _ ≤ ((x%d : ℕ):ℝ) / d * d := by gcongr; simpa using (H (range d)).2
         _ ≤ _ := by rw [div_mul_cancel₀ _ (by positivity)]; exact_mod_cast hrem
  rw [hsplit, hp, h2, add_mul, abs_le]
  have := (H (range d)).1
  constructor <;> nlinarith [mul_nonneg (show 0 ≤ ((x%d : ℕ):ℝ) / d by positivity) this]

lemma zmod_range {d : ℕ} [NeZero d] (g : ZMod d → ℝ) :
    ∑ i ∈ range d, g i = ∑ a, g a := by
  rw [← Fin.sum_univ_eq_sum_range]
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ d =>
    convert (ZMod.finEquiv (d+1)).toEquiv.sum_comp g using 2 with i
    exact congrArg g (ZMod.natCast_zmod_val (n := d+1) i)

lemma crt_sum {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (f : (p : ℕ) → ZMod p → ℝ) :
    ∑ n ∈ range (∏ p ∈ s, p), ∏ p ∈ s, f p n =
      ∏ p ∈ s, ∑ a ∈ range p, f p a := by
  classical
  let m := ∏ p : s, (p : ℕ)
  have hm : m = ∏ p ∈ s, p := Finset.prod_coe_sort s id
  have hpos : 0 < m := by rw [hm]; exact prod_pos fun p hp => (hs p hp).pos
  let : NeZero m := ⟨hpos.ne'⟩
  let (p : s) : NeZero (p : ℕ) := ⟨(hs p p.2).ne_zero⟩
  have hc : Pairwise (Function.onFun Nat.Coprime fun p : s => (p : ℕ)) := by
    intro i j hij
    exact (Nat.coprime_primes (hs i i.2) (hs j j.2)).mpr (Subtype.coe_ne_coe.mpr hij)
  let e := ZMod.prodEquivPi (fun p : s => (p : ℕ)) hc
  have hcrt := e.toEquiv.sum_comp (fun v => ∏ p : s, f p (v p))
  rw [← Fintype.prod_sum] at hcrt
  rw [← hm, ← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ a : Fin m, ∏ p : s, f p ((e ((a : ℕ) : ZMod m)) p) := by
      apply Fintype.sum_congr
      intro i
      rw [← Finset.prod_coe_sort]
      apply Fintype.prod_congr
      intro p
      rw [map_natCast]
      rfl
    _ = ∑ a : ZMod m, ∏ p : s, f p (e a p) := by
      exact (Fin.sum_univ_eq_sum_range (fun n : ℕ => ∏ p : s, f p (e (n : ZMod m) p)) m).trans
        (zmod_range (fun a : ZMod m => ∏ p : s, f p (e a p)))
    _ = _ := by
      refine hcrt.trans ?_
      rw [← Finset.prod_coe_sort s]
      exact Fintype.prod_congr _ _ fun i => (zmod_range (f i)).symm

lemma truncated_sum {α : Type*} (s : Finset α) (k : ℕ) (f : Finset α → ℝ) :
    (∑ j ∈ range k, ∑ a ∈ s.powersetCard j, f a) =
    ∑ a ∈ s.powerset with a.card < k, f a := by
  classical
  simp_rw [powersetCard_eq_filter, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  simp [eq_comm]

lemma binomial_upper (n k : ℕ) :
    (if n = 0 then (1:ℝ) else 0) ≤
      ∑ j ∈ range (2*k+1), (-1:ℝ)^j * n.choose j := by
  cases n with
  | zero => simp [sum_range_succ', Nat.choose_zero_succ]
  | succ n =>
    have h : (∑ j ∈ range (2*k+1), (-1:ℝ)^j * ((n+1).choose j : ℝ)) =
        (-1:ℝ)^(2*k) * n.choose (2*k) := by
      exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := n) (m := 2*k))
    rw [h, pow_mul]
    simp

noncomputable def hit (R : (p : ℕ) → Finset (ZMod p)) (p : ℕ) (v : ZMod p) : ℝ := by
  classical
  exact if v ∈ R p then 1 else 0

lemma intersection_estimate (R : (p : ℕ) → Finset (ZMod p)) {s : Finset ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p) (x : ℕ) :
    |∑ n ∈ range x, (∏ p ∈ s, hit R p n) -
      x * ∏ p ∈ s, ((R p).card / (p:ℝ))| ≤ ∏ p ∈ s, (p:ℝ) := by
  classical
  let d := ∏ p ∈ s, p
  have hd : 0 < d := prod_pos fun p hp => (hs p hp).pos
  have h := periodic_estimate (fun n => ∏ p ∈ s, hit R p n) hd (by
    intro n
    apply prod_congr rfl
    intro p hp
    have hh : p ∣ d := dvd_prod_of_mem id hp
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff d p).mpr hh, add_zero])
    (fun n => ⟨prod_nonneg (fun p _ => by simp [hit]; split <;> norm_num),
      prod_le_one (fun p _ => by simp [hit]; split <;> norm_num)
        (fun p _ => by simp [hit]; split <;> norm_num)⟩) x
  have hr (p : ℕ) (hpp : p.Prime) : ∑ n ∈ range p, hit R p n = (R p).card := by
    let : NeZero p := ⟨hpp.ne_zero⟩
    rw [zmod_range]
    simp [hit]
  rw [show d = ∏ p ∈ s, p from rfl, crt_sum hs, prod_congr rfl (fun p hp => hr p (hs p hp))] at h
  simpa [prod_div_distrib, Nat.cast_prod, div_mul_eq_mul_div, mul_div_assoc] using h

lemma bonferroni (P : Finset ℕ) (R : (p : ℕ) → Finset (ZMod p)) (n k : ℕ) :
    (if ∀ p ∈ P, (n : ZMod p) ∉ R p then (1:ℝ) else 0) ≤
    ∑ s ∈ P.powerset with s.card < 2*k+1, (-1:ℝ)^s.card * ∏ p ∈ s, hit R p n := by
  classical
  let b := P.filter fun p => (n : ZMod p) ∈ R p
  have hb : (∀ p ∈ P, (n : ZMod p) ∉ R p) ↔ b.card = 0 := by
    simp [b, filter_eq_empty_iff]
  simp only [hb]
  rw [← truncated_sum]
  refine (binomial_upper b.card k).trans_eq ?_
  apply sum_congr rfl
  intro j hj
  have hprod (s : Finset ℕ) (hs : s ∈ P.powersetCard j) :
      ∏ p ∈ s, hit R p n = if s ⊆ b then 1 else 0 := by
    by_cases h : s ⊆ b
    · simp only [if_pos h]
      exact prod_eq_one fun p hp => by simp [hit, (mem_filter.mp (h hp)).2]
    · obtain ⟨p,hp,hpb⟩ := not_subset.mp h
      have hp' : (n : ZMod p) ∉ R p := fun hh => hpb (mem_filter.mpr ⟨(mem_powersetCard.mp hs).1 hp, hh⟩)
      rw [if_neg h, prod_eq_zero hp (by simp [hit, hp'])]
  have he : (P.powersetCard j).filter (· ⊆ b) = b.powersetCard j := by
    ext s
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans (filter_subset ..), h.2⟩,h.1⟩⟩
  calc _ = ∑ _s ∈ b.powersetCard j, (-1:ℝ)^j := by simp [mul_comm]
       _ = _ := by
         rw [← he, sum_filter]
         apply sum_congr rfl
         intro s hs
         rw [(mem_powersetCard.mp hs).2, hprod s hs]
         split <;> simp

-- Multiplying each density by 2 weights every omitted term by at least 2^k.
-- This bounds the absolute tail by a product with positive coefficients.
lemma truncated_product_upper {α : Type*} (s : Finset α) (k : ℕ) (a : α → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ u ∈ s.powerset with u.card < k, (-1:ℝ)^u.card * ∏ p ∈ u, a p) ≤
      (∏ p ∈ s, (1-a p)) + (∏ p ∈ s, (1+2*a p)) / 2^k := by
  classical
  let F := fun u : Finset α => (-1:ℝ)^u.card * ∏ p ∈ u, a p
  have h : ∑ u ∈ s.powerset, F u = ∏ p ∈ s, (1-a p) := by
    simp only [sub_eq_add_neg, prod_one_add]
    apply sum_congr rfl
    intro u _
    simp [F, ← Finset.prod_neg]
  have ht := sum_filter_add_sum_filter_not s.powerset (fun u : Finset α => u.card < k) F
  have hb : -∑ u ∈ s.powerset with ¬u.card < k, F u ≤ (∏ p ∈ s, (1+2*a p)) / 2^k := by
    rw [le_div_iff₀ (by positivity), prod_one_add, ← sum_neg_distrib, sum_mul]
    refine (sum_le_sum (g := fun u => ∏ p ∈ u, 2*a p) ?_).trans ?_
    · intro u hu
      have hsub := mem_powerset.mp (mem_filter.mp hu).1
      have hpow : (2:ℝ)^k ≤ 2^u.card := pow_le_pow_right₀ (by norm_num) (by simpa using (mem_filter.mp hu).2)
      have hp : 0 ≤ ∏ p ∈ u, a p := prod_nonneg fun p hp => ha p (hsub hp)
      have hn : -F u ≤ ∏ p ∈ u, a p := by
        calc -F u ≤ |F u| := neg_le_abs _
             _ = _ := by simp [F, abs_mul, abs_pow, abs_of_nonneg hp]
      rw [prod_mul_distrib, prod_const]
      exact (mul_le_mul hn hpow (by positivity) hp).trans_eq (mul_comm ..)
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset ..)
        fun u hu _ => prod_nonneg fun p hp => mul_nonneg (by norm_num) (ha p (mem_powerset.mp hu hp))
  rw [h] at ht
  change (∑ u ∈ s.powerset with u.card < k, F u) ≤ _
  linarith

lemma sift_bound (P : Finset ℕ) (R : (p : ℕ) → Finset (ZMod p)) (x k z : ℕ)
    (hp : ∀ p ∈ P, p.Prime) (hz : ∀ p ∈ P, p ≤ z) (hcard : P.card ≤ z) (hz1 : 1 ≤ z) :
    ((range x).filter (fun n => ∀ p ∈ P, (n : ZMod p) ∉ R p)).card ≤
      (x:ℝ) * ((∏ p ∈ P, (1-(R p).card/(p:ℝ))) +
        (∏ p ∈ P, (1+2*((R p).card/(p:ℝ)))) / 2^(2*k+1)) +
      (2*k+1 : ℕ) * ((z:ℝ)^(2*k))^2 := by
  classical
  let T := 2*k+1
  let A := P.powerset.filter fun s => s.card < T
  let a (p : ℕ) : ℝ := (R p).card / (p:ℝ)
  have H : ∀ s ∈ A,
      (-1:ℝ)^s.card * (∑ n ∈ range x, ∏ p ∈ s, hit R p n) ≤
      x * ((-1:ℝ)^s.card * ∏ p ∈ s, a p) + (z:ℝ)^(2*k) := by
    intro s hs
    have hsub := mem_powerset.mp (mem_filter.mp hs).1
    have h := intersection_estimate R (fun p h => hp p (hsub h)) x
    have he : ∏ p ∈ s, (p:ℝ) ≤ (z:ℝ)^(2*k) := by
      calc _ ≤ ∏ _p ∈ s, (z:ℝ) := by gcongr with p hp'; exact_mod_cast hz p (hsub hp')
           _ ≤ _ := by
             rw [prod_const]; exact pow_le_pow_right₀ (by exact_mod_cast hz1) (Nat.le_of_lt_succ (mem_filter.mp hs).2)
    have hh := (le_abs_self ((-1:ℝ)^s.card * ((∑ n ∈ range x, ∏ p ∈ s, hit R p n) -
        x * ∏ p ∈ s, a p)))
    rw [abs_mul, abs_pow] at hh
    norm_num only [abs_neg, abs_one, one_pow, one_mul] at hh
    dsimp only [a] at *
    linarith [hh.trans (h.trans he)]
  have hA : (A.card:ℝ) ≤ (T:ℝ) * (z:ℝ)^(2*k) := by
    calc _ = ∑ s ∈ A, (1:ℝ) := by simp
         _ = ∑ j ∈ range T, ∑ _s ∈ P.powersetCard j, (1:ℝ) := (truncated_sum ..).symm
         _ ≤ ∑ _j ∈ range T, (z:ℝ)^(2*k) := by
           gcongr with j hj
           simp only [sum_const, nsmul_eq_mul, mul_one, card_powersetCard]
           exact_mod_cast (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left hcard _).trans
             (Nat.pow_le_pow_right hz1 (Nat.le_of_lt_succ (mem_range.mp hj))))
         _ = _ := by simp
  calc _ = ∑ n ∈ range x, (if ∀ p ∈ P, (n : ZMod p) ∉ R p then (1:ℝ) else 0) := by simp
       _ ≤ ∑ n ∈ range x, ∑ s ∈ A, (-1:ℝ)^s.card * ∏ p ∈ s, hit R p n := sum_le_sum fun n _ => bonferroni P R n k
       _ = ∑ s ∈ A, (-1:ℝ)^s.card * ∑ n ∈ range x, ∏ p ∈ s, hit R p n := by
         rw [sum_comm]; simp_rw [mul_sum]
       _ ≤ _ := (sum_le_sum H).trans (by
         rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
         have hh := truncated_product_upper P T a (fun _ _ => by dsimp [a]; positivity)
         have h1 := mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ x)
         have h2 := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ (z:ℝ)^(2*k))
         dsimp only [T, A, a] at *
         nlinarith only [h1,h2])

open Filter

-- The finite Euler product includes the reciprocals of all positive integers
-- below z. Summing those reciprocals gives the logarithm needed in the sieve.
lemma euler_lower (z : ℕ) :
    log z ≤ ∏ p ∈ z.primesBelow, (1-(p:ℝ)⁻¹)⁻¹ := by
  let f : ℕ →* ℝ := { toFun := fun n => (n:ℝ)⁻¹, map_one' := by simp, map_mul' := by simp [mul_comm] }
  have hs := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) (fun {p} hp => by
      change ‖(p:ℝ)⁻¹‖ < 1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) z
  change log z ≤ ∏ p ∈ z.primesBelow, (1-f p)⁻¹
  rw [← hs.2.tsum_eq]
  by_cases hz : z = 0
  · subst z; simp [f]; exact tsum_nonneg fun _ => by positivity
  have h (i : Fin (z-1)) : i.val + 1 ∈ z.smoothNumbers :=
    Nat.mem_smoothNumbers_of_lt (by omega) (by have := i.isLt; omega)
  let e : Fin (z-1) ↪ z.smoothNumbers := ⟨fun i => ⟨i.val+1,h i⟩, by
    intro i j hh; exact Fin.ext (by simpa using congrArg Subtype.val hh)⟩
  calc log z = log ((z-1+1:ℕ):ℝ) := by rw [Nat.sub_add_cancel (by omega)]
       _ ≤ harmonic (z-1) := log_add_one_le_harmonic _
       _ = ∑ i : Fin (z-1), f (e i).val := by
         simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
         exact (Fin.sum_univ_eq_sum_range _ _).symm
       _ = ∑ y ∈ univ.map e, f y.val := by rw [sum_map]
       _ ≤ _ := hs.2.summable.sum_le_tsum _ fun y _ => by dsimp [f]; positivity

noncomputable def reciprocal (b : ℕ) : ℝ := (2^b : ℕ).primesBelow.sum fun p => (p:ℝ)⁻¹

lemma dyadic_prime_count : ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℕ,
    (((2^(b+1):ℕ).primeCounting:ℝ) / (2:ℝ)^b) ≤ C / (b+1) := by
  have ht : Tendsto (fun b : ℕ => (2:ℝ)^(b+1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp (tendsto_add_atTop_nat 1)
  have he := ht.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1))
  let c := 2*(log 4+1)/log 2
  have hc : ∀ᶠ b : ℕ in atTop, (((2^(b+1):ℕ).primeCounting:ℝ) / (2:ℝ)^b) * (b+1) ≤ c := by
    filter_upwards [he] with b hb
    rw [show (2:ℝ)^(b+1) = ((2^(b+1):ℕ):ℝ) by norm_cast, Nat.floor_natCast] at hb
    push_cast at hb
    dsimp [c]
    rw [Real.log_pow, Nat.cast_succ] at hb
    have hl : 0 < log 2 := log_pos (by norm_num)
    have H := (le_div_iff₀ (by positivity)).mp hb
    rw [show (2:ℝ)^(b+1) = 2^b * 2 by ring] at H
    field_simp
    nlinarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  let F (b : ℕ) := (((2^(b+1):ℕ).primeCounting:ℝ) / (2:ℝ)^b) * (b+1)
  refine ⟨|c| + ∑ i ∈ range N, F i, by dsimp [F]; positivity, fun b => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  by_cases hb : b < N
  · have hh := single_le_sum (f := F) (fun _ _ => by dsimp [F]; positivity) (mem_range.mpr hb)
    exact le_trans hh (le_add_of_nonneg_left (abs_nonneg c))
  · exact (hN b (by omega)).trans ((le_abs_self _).trans (le_add_of_nonneg_right (sum_nonneg fun i _ => by dsimp [F]; positivity)))

lemma reciprocal_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ b, reciprocal b ≤ C * (1 + log b) := by
  obtain ⟨C,hC,H⟩ := dyadic_prime_count
  refine ⟨C,hC,fun b => ?_⟩
  have hh (b : ℕ) : reciprocal b ≤ C * (harmonic b : ℝ) := by
    induction b with
    | zero => simp [reciprocal, harmonic]
    | succ b ih =>
      let S := (2^(b+1):ℕ).primesBelow \ (2^b:ℕ).primesBelow
      have hs : (2^b:ℕ).primesBelow ⊆ (2^(b+1):ℕ).primesBelow := Nat.primesBelow_mono (by rw [pow_succ]; omega)
      have hc : S.card ≤ (2^(b+1):ℕ).primeCounting := by
        exact (card_le_card (sdiff_subset ..)).trans (card_le_card (Nat.primesBelow_mono (Nat.le_succ _)) |>.trans_eq (Nat.primesLE_card_eq_primeCounting _))
      have hs' (p : ℕ) (hp : p ∈ S) : 2^b ≤ p := by
        obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
        exact le_of_not_gt fun h => hn (Nat.mem_primesBelow.mpr ⟨h, (Nat.mem_primesBelow.mp hp).2⟩)
      have hinc : ∑ p ∈ S, (p:ℝ)⁻¹ ≤ C / (b+1) := by
        calc _ ≤ ∑ _p ∈ S, ((2:ℝ)^b)⁻¹ := by
               exact sum_le_sum fun p hp => (inv_le_inv₀ (by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 2^b) (hs' p hp))) (by positivity)).mpr (by exact_mod_cast hs' p hp)
             _ ≤ _ := by
               simp only [sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
               exact (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)).trans (H b)
      have hu := sum_sdiff hs (f := fun p : ℕ => (p:ℝ)⁻¹)
      unfold reciprocal
      rw [← hu]
      simp only [harmonic, sum_range_succ, Rat.cast_add, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one] at ih ⊢
      dsimp only [S,reciprocal] at *
      linarith [show C / (b+1) = C * ((b:ℝ)+1)⁻¹ by ring]
  exact (hh b).trans (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log b) hC)

def band (b q : ℕ) := (2^q : ℕ).primesBelow \ (2^b : ℕ).primesBelow

lemma prime_factor_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - (p:ℝ)⁻¹ :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))

lemma first_product (b : ℕ) :
    ∏ p ∈ (2^b : ℕ).primesBelow, (1-(p:ℝ)⁻¹)⁻¹ ≤ exp (2*reciprocal b) := by
  rw [reciprocal, mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro p hp; exact (inv_pos.mpr (prime_factor_pos (Nat.prime_of_mem_primesBelow hp))).le
  intro p hp
  have h := Nat.prime_of_mem_primesBelow hp
  have ht : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
  have hh := prime_factor_pos h
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [inv_le_iff_one_le_mul₀ hh]
  field_simp
  nlinarith

lemma band_main (b q m : ℕ) (hb : b ≤ q) (hm : m ≤ 2^b) (hq : 0 < q) :
    ∏ p ∈ band b q, (1 - (m:ℝ)/p) ≤
      (exp (2*reciprocal b) / ((q:ℝ)*log 2)) ^ m := by
  have hs : (2^b:ℕ).primesBelow ⊆ (2^q:ℕ).primesBelow :=
    Nat.primesBelow_mono (Nat.pow_le_pow_right (by decide) hb)
  have hp (p : ℕ) (h : p ∈ band b q) : Nat.Prime p := Nat.prime_of_mem_primesBelow (mem_sdiff.mp h).1
  have hmin (p : ℕ) (h : p ∈ band b q) : m ≤ p := by
    refine hm.trans (le_of_not_gt fun hn => (mem_sdiff.mp h).2 ?_)
    exact Nat.mem_primesBelow.mpr ⟨hn,hp p h⟩
  have hlog : 0 < (q:ℝ)*log 2 := by positivity
  have hfull := euler_lower (2^q)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, ← prod_sdiff hs] at hfull
  have hB : 0 < ∏ p ∈ band b q, (1-(p:ℝ)⁻¹) :=
    prod_pos fun p h => prime_factor_pos (hp p h)
  have hr : (∏ p ∈ band b q, (1-(p:ℝ)⁻¹)) ≤ exp (2*reciprocal b) / ((q:ℝ)*log 2) := by
    rw [le_div_iff₀ hlog]
    rw [show (2^q:ℕ).primesBelow \ (2^b:ℕ).primesBelow = band b q by rfl, prod_inv_distrib] at hfull
    have := (le_inv_mul_iff₀ hB).mp hfull
    exact this.trans (first_product b)
  calc _ ≤ ∏ p ∈ band b q, (1-(p:ℝ)⁻¹)^m := by
          apply Finset.prod_le_prod
          · intro p h; apply sub_nonneg.mpr; rw [div_le_one (by exact_mod_cast (hp p h).pos)]; exact_mod_cast hmin p h
          intro p h
          have H := one_add_mul_le_pow (show -2 ≤ -(p:ℝ)⁻¹ by linarith [prime_factor_pos (hp p h)]) m
          simpa [sub_eq_add_neg, div_eq_mul_inv] using H
       _ ≤ _ := by rw [prod_pow]; exact pow_le_pow_left₀ hB.le hr _

lemma band_tail (b q m : ℕ) :
    ∏ p ∈ band b q, (1 + 2*((m:ℝ)/p)) ≤ exp (2*m*reciprocal q) := by
  calc _ ≤ ∏ p ∈ band b q, exp (2*((m:ℝ)/p)) := by
          apply Finset.prod_le_prod (fun p _ => by positivity)
          intro p _; simpa [add_comm] using Real.add_one_le_exp (2*((m:ℝ)/p))
       _ ≤ _ := by
          rw [← Real.exp_sum]
          apply Real.exp_le_exp.mpr
          rw [reciprocal, mul_sum]
          simp_rw [div_eq_mul_inv, ← mul_assoc]
          exact sum_le_sum_of_subset_of_nonneg (sdiff_subset ..) fun _ _ _ => by positivity

def D (t : ℕ) : ℕ := 2^t

lemma D_pos (t : ℕ) : 0 < D t := by dsimp [D]; positivity

lemma exp_small (L : ℕ) (hL : 0 < L) :
    ∀ᶠ t : ℕ in atTop, exp (2*reciprocal (L*t)) ≤ D t := by
  obtain ⟨C,hC,H⟩ := reciprocal_bound
  have hl : 0 < log 2 := log_pos (by norm_num)
  have he := tendsto_natCast_atTop_atTop.eventually (Real.isLittleO_log_id_atTop.bound
    (show 0 < log 2 / (4*(C+1)) by positivity))
  have hK := tendsto_natCast_atTop_atTop.eventually_ge_atTop ((4*C*(1+log L))/log 2)
  filter_upwards [he,hK,eventually_ge_atTop 1] with t ht hk ht1
  rw [← Real.log_le_log_iff (Real.exp_pos _) (by exact_mod_cast D_pos t), Real.log_exp]
  change 2 * reciprocal (L*t) ≤ log ((2^t : ℕ):ℝ)
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
  have h := H (L*t)
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at h
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg t), id_eq,
    abs_of_nonneg (Nat.cast_nonneg t : 0 ≤ (t:ℝ))] at ht
  have hc : 0 < 4*(C+1) := by positivity
  have hh : log t * (4*(C+1)) ≤ log 2 * t := by
    calc _ ≤ (log 2 / (4*(C+1)) * t) * (4*(C+1)) := by gcongr
         _ = _ := by field_simp
  have := (div_le_iff₀ hl).mp hk
  nlinarith [Real.log_natCast_nonneg t]

lemma tail_small (a m : ℕ) :
    ∀ᶠ t : ℕ in atTop, exp (2*m*reciprocal (D t^(a+2))) ≤ (2:ℝ)^(t^2) := by
  obtain ⟨C,hC,H⟩ := reciprocal_bound
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hK := tendsto_natCast_atTop_atTop.eventually_ge_atTop
    ((2*m*C*(1+(a+2:ℕ)*log 2))/log 2)
  filter_upwards [hK,eventually_ge_atTop 1] with t ht ht1
  have hb := H (D t^(a+2))
  simp only [D, Nat.cast_pow, Nat.cast_ofNat, log_pow] at hb
  rw [← Real.log_le_log_iff (exp_pos _) (by positivity), log_exp, log_pow]
  have h1 : (1:ℝ) ≤ t := by exact_mod_cast ht1
  have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hl).mp ht) (Nat.cast_nonneg t)
  dsimp [D]
  push_cast at *
  nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*(m:ℝ) by positivity),
    mul_nonneg (show 0 ≤ 2*m*C by positivity) (sub_nonneg.mpr h1)]

lemma eventually_poly (K : ℕ) : ∀ᶠ t : ℕ in atTop, K*(t+1)^2 ≤ D t := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ) < 2)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 / (4*(K+1)) by positivity))
  filter_upwards [h,eventually_ge_atTop 1] with t ht ht1
  change (t:ℝ)^2 / 2^t < 1 / (4*(K+1)) at ht
  have h0 : 0 < (4*((K:ℝ)+1)) := by positivity
  have hh := (div_lt_div_iff₀ (by positivity) h0).mp ht
  change K*(t+1)^2 ≤ 2^t
  exact_mod_cast (show (K:ℝ)*((t:ℝ)+1)^2 ≤ 2^t by
    have hh' : (1:ℝ) ≤ t := by exact_mod_cast ht1
    nlinarith [
      mul_nonneg (show 0 ≤ (K:ℝ) by positivity) (show 0 ≤ ((2*t:ℝ)^2 - (t+1)^2) by nlinarith [sq_nonneg ((t:ℝ)-1)])])

-- With d = 2^t, sample has logarithm proportional to d^(a+3). Its sifting
-- primes are below high, and the allowed scaled block span is spread.
def sample (a t : ℕ) := 2^(D t^(a+3))
def high (a t : ℕ) := 2^(D t^(a+2))
def spread (a t : ℕ) := D t^(a+4)
def primes (a t : ℕ) := band ((a+6)*t) (D t^(a+2))

-- Each of the m forbidden residue classes saves a factor d^a. Truncate
-- inclusion-exclusion at order 2*t^2 so that both remainder terms fit.
lemma band_uniform (a m : ℕ) : ∀ᶠ t : ℕ in atTop,
    ∀ R : (p : ℕ) → Finset (ZMod p), (∀ p ∈ primes a t, (R p).card = m) →
    (((range (sample a t+1)).filter (fun n => ∀ p ∈ primes a t, (n : ZMod p) ∉ R p)).card : ℝ) *
      ((D t:ℝ)^a)^m ≤ 5*sample a t := by
  let K := 10+a*m+a+6+m
  have hL : 0 < a+6 := by omega
  filter_upwards [eventually_poly K, exp_small (a+6) hL,tail_small a m,
    eventually_ge_atTop (a*m+4)] with t ht hsmall htail ht0
  let d := D t
  have hd0 : 0 < d := D_pos _
  have hd : 2 ≤ d := by dsimp [d,D]; exact Nat.le_self_pow (by omega) 2
  have hp1 : 1 ≤ d^(a+2) := Nat.succ_le_of_lt (pow_pos hd0 _)
  have hp2 : d ≤ d^(a+2) := Nat.le_self_pow (by omega) _
  change K*(t+1)^2 ≤ d at ht
  have hpar : (a+6)*t ≤ d ∧ m ≤ d ∧ (2*t^2+1 + 4*t^2 + t*(a*m)) ≤ d := by
    refine ⟨le_trans ?_ ht,le_trans ?_ ht,le_trans ?_ ht⟩ <;> dsimp [K] <;> zify <;> apply sub_nonneg.mp <;> ring_nf <;> positivity
  have hsub : m ≤ 2^((a+6)*t) := by
    refine hpar.2.1.trans ?_
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
  have hpos : 0 < d^(a+2) := by positivity
  have hlower : (1:ℝ) ≤ d*log 2 := by
    have h2 := Real.log_two_gt_d9
    nlinarith [mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ d by exact_mod_cast hd) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  have main := band_main ((a+6)*t) (d^(a+2)) m (hpar.1.trans hp2) hsub hpos
  have hdiv : exp (2*reciprocal ((a+6)*t)) / ((d^(a+2):ℕ)*log 2) * (d:ℝ)^a ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    push_cast
    calc _ ≤ d*(d:ℝ)^a := by gcongr
         _ ≤ _ := by rw [pow_add]; nlinarith [mul_le_mul_of_nonneg_left hlower (by positivity : 0 ≤ d*(d:ℝ)^a)]
  have hmain : (∏ p ∈ primes a t, (1-(m:ℝ)/p)) * ((d:ℝ)^a)^m ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right main (by positivity)).trans ?_
    rw [← mul_pow]; simpa using pow_le_pow_left₀ (by positivity) hdiv m
  have hmult : ((d:ℝ)^a)^m ≤ (2:ℝ)^(t^2) := by
    simp only [d,D,Nat.cast_pow,Nat.cast_ofNat,←pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    nlinarith [Nat.mul_le_mul_left t (show a*m ≤ t by omega)]
  have htail' := band_tail ((a+6)*t) (d^(a+2)) m
  have htail2 : (∏ p ∈ primes a t, (1+2*((m:ℝ)/p))) / 2^(2*t^2+1) * ((d:ℝ)^a)^m ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    calc _ ≤ (2:ℝ)^(t^2) * 2^(t^2) := mul_le_mul (htail'.trans htail) hmult (by positivity) (by positivity)
         _ ≤ _ := by rw [← pow_add]; apply pow_le_pow_right₀ (by norm_num); omega
  intro R hR
  have hpr {p} (h : p ∈ primes a t) := Nat.mem_primesBelow.mp (mem_sdiff.mp h).1
  have hcard : (primes a t).card ≤ high a t :=
    (card_le_card (show primes a t ⊆ range (high a t) from fun p h => mem_range.mpr (hpr h).1)).trans_eq (card_range _)
  have h := sift_bound (primes a t) R (sample a t+1) (t^2) (high a t)
    (fun p hp => (hpr hp).2) (fun p hp => (hpr hp).1.le) hcard (Nat.succ_le_of_lt (by dsimp [high]; positivity))
  have hR1 := prod_congr (s₁ := primes a t) rfl (fun p hp => congrArg (fun u : ℕ => 1-(u:ℝ)/p) (hR p hp))
  have hR2 := prod_congr (s₁ := primes a t) rfl (fun p hp => congrArg (fun u : ℕ => 1+2*((u:ℝ)/p)) (hR p hp))
  rw [hR1,hR2] at h
  have herr : (2*t^2+1) * ((high a t)^(2*t^2))^2 * (d^a)^m ≤ sample a t := by
    have hle : 2*t^2+1 ≤ 2^(2*t^2+1) := Nat.le_of_lt (Nat.lt_two_pow_self)
    calc _ ≤ 2^(2*t^2+1) * ((high a t)^(2*t^2))^2 * (d^a)^m := by gcongr
         _ ≤ _ := by
           simp only [sample,high,d,D,←pow_mul,←pow_add]
           apply Nat.pow_le_pow_right (by decide)
           rw [show t*(a+3) = t*(a+2)+t by ring, pow_add]
           have hh := Nat.mul_le_mul_left (d^(a+2)) hpar.2.2
           have hh1 := Nat.mul_le_mul_right (2*t^2+1+t*(a*m)) hp1
           dsimp [d,D] at hh hh1
           simp only [← pow_mul] at hh hh1
           nlinarith
  have herr' : ((2*t^2+1:ℕ):ℝ)*((high a t:ℝ)^(2*t^2))^2*((d:ℝ)^a)^m ≤ sample a t := by exact_mod_cast herr
  have hs0 : 1 ≤ sample a t := Nat.succ_le_of_lt (by dsimp [sample]; positivity)
  have hs1 : (1:ℝ) ≤ sample a t := by exact_mod_cast hs0
  have hsum := add_le_add hmain htail2
  have hh := mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ) ≤ (sample a t+1:ℕ))
  have hhh := mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ ((d:ℝ)^a)^m)
  change _ * ((d:ℝ)^a)^m ≤ _
  push_cast at hh hhh herr'
  nlinarith only [hh,hhh,herr',hs1]

end PrimeBlockSieve

namespace ConsecutivePrimeSums
open Finset Filter Asymptotics Real PrimeBlockSieve OMA.S_mo_361432

lemma D_atTop : Tendsto D atTop atTop := by
  apply tendsto_atTop_mono (f := id) _ tendsto_id
  intro t; exact (Nat.lt_two_pow_self).le

lemma sample_atTop (a : ℕ) : Tendsto (sample a) atTop atTop := by
  apply tendsto_atTop_mono (f := D) _ D_atTop
  intro t
  have h := Nat.le_self_pow (a := D t) (by omega : a+3 ≠ 0)
  exact h.trans (Nat.lt_two_pow_self.le)

lemma high_small (a : ℕ) : ∀ᶠ t : ℕ in atTop,
    (high a t+1)*spread a t ≤ 2*sample a t := by
  filter_upwards [eventually_poly (a+6),eventually_ge_atTop 1] with t h ht
  have hd : 2 ≤ D t := Nat.le_self_pow (by omega) _
  have hlin : t*(a+4) ≤ D t := by
    refine le_trans ?_ h; zify; apply sub_nonneg.mp; ring_nf; positivity
  have hq : D t ≤ D t^(a+2) := Nat.le_self_pow (by omega) _
  have h1 : high a t * spread a t ≤ sample a t := by
    dsimp only [high,spread,sample]
    rw [show D t^(a+4) = 2^(t*(a+4)) by simp [D,pow_mul], ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [show a+3 = a+2+1 by omega,pow_succ _ (a+2)]
    nlinarith [Nat.mul_le_mul_left (D t^(a+2)) hd, hlin.trans hq]
  have h2 : 1 ≤ high a t := Nat.succ_le_of_lt (by dsimp [high]; positivity)
  nlinarith [Nat.mul_le_mul_right (spread a t) h2]

-- Two widths v+1 and w+1 have v+w free offsets and v+w+2 forbidden
-- classes. Choosing a large enough leaves an intersection bound of 5*x/spread.
lemma pair_small (v w a : ℕ) (hne : v ≠ w) (ha : 5*(v+w)+4 ≤ a) :
    ∀ᶠ t : ℕ in atTop,
      (goodValues (v+1) (sample a t) (high a t) (spread a t) ∩
       goodValues (w+1) (sample a t) (high a t) (spread a t)).card * spread a t ≤ 5 * sample a t := by
  let m := v+w+2
  filter_upwards [band_uniform a m,D_atTop.eventually_ge_atTop (max (v+1) (w+1)+4)] with t h hd
  let d := D t
  let b := spread a t
  let x := sample a t
  let z := high a t
  let P := primes a t
  have hd3 : 3 ≤ d := by omega
  have hb : 1 ≤ b := Nat.succ_le_of_lt (by dsimp [b,spread]; positivity [D_pos t])
  have hlim : 2^((a+6)*t) = d^(a+6) := by dsimp [d,D]; rw [← pow_mul,mul_comm]
  have hsz : 2*b < d^(a+6) := by
    change 2*d^(a+4) < _
    rw [show a+6 = (a+4)+2 by omega,pow_add d (a+4) 2]
    change 1 ≤ d^(a+4) at hb
    nlinarith [Nat.mul_le_mul_left (d^(a+4)) (show 3 ≤ d^2 by nlinarith),hb]
  have hP {p} (hp : p ∈ P) : p.Prime ∧ d^(a+6) ≤ p ∧ p ≤ z := by
    have h1 := Nat.mem_primesBelow.mp (mem_sdiff.mp hp).1
    have h2 := (mem_sdiff.mp hp).2
    refine ⟨h1.2, ?_,h1.1.le⟩
    rw [← hlim]
    exact le_of_not_gt fun hn => h2 (Nat.mem_primesBelow.mpr ⟨hn,h1.2⟩)
  have hdlim : d ≤ d^(a+6) := Nat.le_self_pow (by omega) _
  have hdhigh : d ≤ z := (Nat.le_self_pow (a := d) (by omega : a+2 ≠ 0)).trans Nat.lt_two_pow_self.le
  let N := 5*x / ((d^a)^m)
  have hdpos : 0 < (d^a)^m := by positivity
  have hvw : v+1 ≤ z ∧ w+1 ≤ z := by change max (v+1) (w+1)+4 ≤ d at hd; omega
  have hpbound := pair_bound (x := x) (b := b) (P := P) (N := N) hne hvw (fun p hp =>
    ⟨(hP hp).1, lt_of_lt_of_le (by change max (v+1) (w+1)+4 ≤ d at hd; omega : max (v+1) (w+1) < d)
      (hdlim.trans (hP hp).2.1), (hP hp).2.2⟩) (by
    intro Q hc hq
    have H := h (residues b Q) (fun p hp => (residues_card (fun u hu => (hq u hu).trans_lt (hsz.trans_le (hP hp).2.1))).trans hc)
    apply (Nat.le_div_iff_mul_le hdpos).mpr
    exact_mod_cast H)
  have hfactor : (2*b+1)^(v+w)*b ≤ (d^a)^m := by
    have hs : 2*b+1 ≤ d^(a+5) := by
      change 2*d^(a+4)+1 ≤ d^(a+4+1); rw [pow_succ d (a+4)]
      change 1 ≤ d^(a+4) at hb
      nlinarith [Nat.mul_le_mul_left (d^(a+4)) hd3, hb]
    calc _ ≤ (d^(a+5))^(v+w)*d^(a+4) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs _)
         _ ≤ _ := by
           simp only [← pow_mul, ← pow_add]
           apply Nat.pow_le_pow_right (by omega)
           dsimp [m]; nlinarith
  refine (Nat.mul_le_mul_right b hpbound).trans ?_
  calc _ = N*((2*b+1)^(v+w)*b) := by ring
       _ ≤ N*((d^a)^m) := Nat.mul_le_mul_left _ hfactor
       _ ≤ _ := Nat.div_mul_le_self .. 

lemma cardinal_union_bound (n b M : ℕ) (S : ℕ → Finset ℕ)
    (h : ∀ i < n, ∀ j < n, i ≠ j → (S i ∩ S j).card * b ≤ M) :
    (∑ i ∈ range n, (S i).card)*b ≤ ((range n).biUnion S).card*b + n^2*M := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih fun i hi j hj hij => h i (by omega) j (by omega) hij
    have h2 : (S n ∩ (range n).biUnion S).card*b ≤ n*M := by
      rw [inter_biUnion]
      calc _ ≤ (∑ i ∈ range n, (S n ∩ S i).card)*b := Nat.mul_le_mul_right _ card_biUnion_le
           _ = _ := sum_mul ..
           _ ≤ ∑ _i ∈ range n, M := sum_le_sum fun i hi => h n (by omega) i (by have := mem_range.mp hi; omega) (by have := mem_range.mp hi; omega)
           _ = _ := by simp
    rw [sum_range_succ,range_add_one,biUnion_insert]
    have hcard := congrArg (fun k : ℕ => k*b) (card_union_add_card_inter (S n) ((range n).biUnion S))
    nlinarith

-- Add the contributions of all widths up to n. The discarded starts and
-- the pairwise intersections cost at most a constant depending on n times x/spread.
lemma sum_values_bound (n a : ℕ) (ha : 10*n+4 ≤ a) :
    ∀ᶠ t : ℕ in atTop,
      (∑ i ∈ range n, (values (i+1) (sample a t)).card)*spread a t ≤
      (counted (sample a t)).card*spread a t + (n*(2+n*n)+n^2*5)*sample a t := by
  have hP : ∀ᶠ t : ℕ in atTop, ∀ i ∈ range n, ∀ j ∈ range n, i ≠ j →
      (goodValues (i+1) (sample a t) (high a t) (spread a t) ∩
       goodValues (j+1) (sample a t) (high a t) (spread a t)).card * spread a t ≤ 5*sample a t := by
    apply (eventually_all_finset _).mpr
    intro i hi
    apply (eventually_all_finset _).mpr
    intro j hj
    by_cases he : i = j
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    · exact (pair_small i j a he (by have := mem_range.mp hi; have := mem_range.mp hj; omega)).mono fun _ h _ => h
  filter_upwards [hP,high_small a] with t hP hz
  let x := sample a t
  let z := high a t
  let b := spread a t
  let S i := goodValues (i+1) x z b
  have hcard := cardinal_union_bound n b (5*x) S (fun i hi j hj => hP i (mem_range.mpr hi) j (mem_range.mpr hj))
  have hu : (range n).biUnion S ⊆ counted x := by
    intro s hs
    obtain ⟨i,_,his⟩ := mem_biUnion.mp hs
    apply values_subset (w := i+1) (by omega) x
    obtain ⟨k,hk,rfl⟩ := mem_image.mp his
    exact mem_image.mpr ⟨k,(mem_filter.mp hk).1,rfl⟩
  have hU := Nat.mul_le_mul_right b (card_le_card hu)
  have hdiff (i) (hi : i ∈ range n) :
      (values (i+1) x).card*b ≤ (S i).card*b + (2+n*n)*x := by
    have h := Nat.mul_le_mul_right b (good_card (w := i+1) (by omega) x z b)
    have hn : (i+1)*(i+1)*x ≤ n*n*x := by gcongr <;> exact mem_range.mp hi
    have hdiv := Nat.div_mul_le_self ((i+1)*(i+1)*x) (b+1)
    have hd := Nat.mul_le_mul_left (((i+1)*(i+1)*x)/(b+1)) (Nat.le_succ b)
    change (z+1)*b ≤ 2*x at hz
    change _ ≤ (S i).card*b + _
    dsimp only [S] at *
    nlinarith only [h,hz,hn,hdiv,hd]
  have hsum := sum_le_sum hdiff
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_const, card_range, smul_eq_mul] at hsum
  change _ * b ≤ (counted x).card * b + _*x
  nlinarith only [hsum,hcard,hU]

lemma harmonic_large (c : ℝ) : ∃ n : ℕ, c < (log 2 / 4) * (harmonic n : ℝ) := by
  have hl : 0 < log 2 / 4 := by positivity
  have h := (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1
    (tendsto_natCast_atTop_atTop (R := ℝ)))).eventually_gt_atTop (c/(log 2/4))
  obtain ⟨n,hn⟩ := h.exists
  refine ⟨n,?_⟩
  have hh := log_add_one_le_harmonic n
  push_cast at hh
  have hr := (div_lt_iff₀ hl).mp (lt_of_lt_of_le hn hh)
  linarith

lemma harmonic_bound (n : ℕ) : ∀ᶠ x : ℕ in atTop,
    (log 2/4) * harmonic n * x ≤ ((∑ i ∈ range n, (values (i+1) x).card):ℕ) * log x := by
  have h := (eventually_all_finset (range n)).mpr fun i _ => many_values (i+1) (by omega)
  filter_upwards [h] with x hx
  have hh := sum_le_sum hx
  simp only [← sum_mul,← Nat.cast_sum] at hh
  refine le_trans (le_of_eq ?_) hh
  congr 1
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, mul_sum]
  apply sum_congr rfl
  intro i _
  push_cast
  field_simp

-- Fix n after seeing the proposed upper bound. The harmonic contribution
-- exceeds that bound, while the normalized error tends to zero as t increases.
lemma impossible {r : ℝ} (hr : 1 ≤ r)
    (he : countSums ~[atTop] (fun x : ℝ => r*x/log x)) : False := by
  obtain ⟨c,hc⟩ := he.isBigO.bound
  obtain ⟨n,hn⟩ := harmonic_large (c*r+1)
  let a := 10*n+4
  let K := n*(2+n*n)+n^2*5
  have ht := sample_atTop a
  have hupper := (tendsto_natCast_atTop_atTop.comp ht).eventually hc
  have hEv : ∀ᶠ t : ℕ in atTop, False := by
    filter_upwards [hupper, ht.eventually (harmonic_bound n), sum_values_bound n a le_rfl,
      D_atTop.eventually_ge_atTop K, ht.eventually_ge_atTop 2] with t hU hL hS hK hx
    let x := sample a t
    let b := spread a t
    let V := ∑ i ∈ range n, (values (i+1) x).card
    let C := (counted x).card
    have hlog : 0 < log (x:ℝ) := log_pos (by exact_mod_cast (show 1 < x from hx))
    have hx0 : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have hR : 0 ≤ r*x/log x := by positivity
    change ‖countSums (x:ℝ)‖ ≤ c * ‖r*x/log x‖ at hU
    rw [count_eq, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs, abs_of_nonneg hR] at hU
    have hC : (C:ℝ)*log x ≤ c*r*x := by
      change (C:ℝ) ≤ c*(r*x/log x) at hU
      rw [← mul_div_assoc, le_div_iff₀ hlog] at hU
      linarith
    change V*b ≤ C*b + K*x at hS
    have hS' : (V:ℝ)*b ≤ C*b + (K:ℝ)*x := by exact_mod_cast hS
    have hlogB : (K:ℝ)*log x ≤ b := by
      change (K:ℝ)*log ((2^(D t^(a+3)):ℕ):ℝ) ≤ ((D t^(a+4):ℕ):ℝ)
      push_cast
      rw [log_pow,show a+4 = (a+3)+1 by omega,pow_succ _ (a+3)]
      push_cast
      have hlog2 : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
      have hkt : (K:ℝ) ≤ D t := by exact_mod_cast hK
      calc _ ≤ (D t:ℝ)*((D t:ℝ)^(a+3)*1) := by gcongr
           _ = _ := by ring
    have hL' := mul_le_mul_of_nonneg_right hL (show (0:ℝ) ≤ b by positivity)
    have hS'' := mul_le_mul_of_nonneg_right hS' hlog.le
    have hC' := mul_le_mul_of_nonneg_right hC (show (0:ℝ) ≤ b by positivity)
    have hB' := mul_le_mul_of_nonneg_right hlogB hx0.le
    change (log 2/4 * (harmonic n:ℝ) * x) * b ≤ ((V:ℝ)*log x)*b at hL'
    have hb : (0:ℝ) < b := by dsimp [b,spread,D]; positivity
    have hcontra := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hn hx0) hb
    nlinarith only [hL',hS'',hC',hB',hcontra]
  exact hEv.exists.choose_spec

end ConsecutivePrimeSums

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361432.main) := by
  rintro ⟨r, hr, he⟩
  exact ConsecutivePrimeSums.impossible hr he
