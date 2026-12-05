import OMAReductions.R_Erdos830_erdos_830_parts_ii_R1
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Combinatorics.Pigeonhole

/-!
Compare the crossing count with the largest common divisor-sum fiber.
A split into primes below and above the cutoff removes a common smooth
factor from a large class. The remaining numbers have ratio n / σ(n)
greater than 9/10, so the fixed multipliers 220 and 284 apply.
-/

open scoped ArithmeticFunction.sigma Topology
open Filter Finset

namespace OMA.R_Erdos830_erdos_830_parts_ii_R1_H1_R1

/-- Near-linear maximum multiplicity of a divisor-sum value bounded by x. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    ∃ (s : ℕ) (F : Finset ℕ), s ≤ ⌊x⌋₊ ∧ x ^ (1 - ε) < (F.card : ℝ) ∧
      ∀ n ∈ F, 0 < n ∧ σ 1 n = s

/-- A cutoff with few small-prime parts and a uniform upper bound on
abundancy for positive large-prime parts. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    ∃ k : ℕ, 285 ≤ k ∧ ((Nat.smoothNumbersUpTo ⌊x⌋₊ k).card : ℝ) ≤ x ^ ε ∧
      ∀ n : ℕ, 0 < n → n ≤ ⌊x⌋₊ → (∀ p ∈ n.primeFactors, k ≤ p) →
        9 * σ 1 n < 10 * n

section Proof

private lemma self_le_sigma (n : ℕ) : n ≤ σ 1 n := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma split_small_primes (n k : ℕ) (hn : 0 < n) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a * b = n ∧ a.Coprime b ∧
      a ∈ Nat.smoothNumbers k ∧ (∀ p ∈ b.primeFactors, k ≤ p) := by
  classical
  let f := n.factorization.filter (· < k)
  let g := n.factorization.filter (fun p => ¬ p < k)
  let a := f.prod (· ^ ·)
  let b := g.prod (· ^ ·)
  have hmul : a * b = n := by
    dsimp only [a,b,f,g]
    rw [Finsupp.prod_filter_mul_prod_filter_not, Nat.prod_factorization_pow_eq_self hn.ne']
  have ha : 0 < a := Nat.pos_of_ne_zero (fun hz => hn.ne' (by simpa [hz] using hmul.symm))
  have hb : 0 < b := Nat.pos_of_ne_zero (fun hz => hn.ne' (by simpa [hz] using hmul.symm))
  have hf : f ≤ n.factorization := by
    intro p
    by_cases h : p < k <;> simp [f,h]
  have hg : g ≤ n.factorization := by
    intro p
    by_cases h : p < k
    · simp [g,h]
    · simp [g,le_of_not_gt h]
  have fit (p : ℕ) (hp : p ∈ a.primeFactors) : p < k := by
    have h : p ∈ a.factorization.support := Nat.support_factorization a ▸ hp
    rw [show a.factorization = f from Nat.factorization_prod_pow_eq_self_of_le_factorization hf,
      Finsupp.support_filter] at h
    exact (mem_filter.mp h).2
  have large (p : ℕ) (hp : p ∈ b.primeFactors) : k ≤ p := by
    have h : p ∈ b.factorization.support := Nat.support_factorization b ▸ hp
    rw [show b.factorization = g from Nat.factorization_prod_pow_eq_self_of_le_factorization hg,
      Finsupp.support_filter] at h
    exact le_of_not_gt (mem_filter.mp h).2
  refine ⟨a,b,ha,hb,hmul,?_,?_,large⟩
  · by_contra hc
    obtain ⟨p,pp,pa,pb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact (not_lt_of_ge (large p (Nat.mem_primeFactors.mpr ⟨pp,pb,hb.ne'⟩)))
      (fit p (Nat.mem_primeFactors.mpr ⟨pp,pa,ha.ne'⟩))
  · apply Nat.mem_smoothNumbers_of_primeFactors_subset ha.ne'
    intro p hp
    exact Finset.mem_range.mpr (fit p hp)

private lemma coprime_small {n k c : ℕ} (hn : 0 < n) (hc : 0 < c) (hck : c < k)
    (rough : ∀ p ∈ n.primeFactors, k ≤ p) : n.Coprime c := by
  by_contra h
  obtain ⟨p,pp,pn,pc⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact (not_lt_of_ge (rough p (Nat.mem_primeFactors.mpr ⟨pp,pn,hn.ne'⟩)))
    ((Nat.le_of_dvd hc pc).trans_lt hck)

private lemma cut_fiber (x : ℝ) (k s : ℕ) (F : Finset ℕ) (t : ℝ)
    (ht : 0 ≤ t) (hcut : 285 ≤ k) (hs : s ≤ ⌊x⌋₊)
    (fiber : ∀ n ∈ F, 0 < n ∧ σ 1 n = s)
    (rough : ∀ n : ℕ, 0 < n → n ≤ ⌊x⌋₊ → (∀ p ∈ n.primeFactors, k ≤ p) →
      9 * σ 1 n < 10 * n)
    (size : ((Nat.smoothNumbersUpTo ⌊x⌋₊ k).card : ℝ) * t < F.card) :
    ∃ (s' : ℕ) (G : Finset ℕ), s' ≤ s ∧ t < (G.card : ℝ) ∧
      ∀ n ∈ G, 0 < n ∧ n ≤ s' ∧ 9*s' < 10*n ∧
        n.Coprime 220 ∧ n.Coprime 284 ∧ σ 1 n = s' := by
  classical
  choose a b pa pb prod cop smooth hp using fun n : F =>
    split_small_primes n.val k (fiber _ n.property).1
  have below (n : F) : n.val ≤ ⌊x⌋₊ := by
    have h := self_le_sigma n.val
    rw [(fiber _ n.property).2] at h
    exact h.trans hs
  have maps (n : F) (_hn : n ∈ F.attach) : a n ∈ Nat.smoothNumbersUpTo ⌊x⌋₊ k := by
    refine Nat.mem_smoothNumbersUpTo.mpr ⟨?_,smooth n⟩
    exact (Nat.le_of_dvd (fiber _ n.property).1 ⟨b n,(prod n).symm⟩).trans (below n)
  have big : (Nat.smoothNumbersUpTo ⌊x⌋₊ k).card * ⌊t⌋₊ < F.attach.card := by
    have h : ((Nat.smoothNumbersUpTo ⌊x⌋₊ k).card : ℝ) * (⌊t⌋₊ : ℝ) < F.card :=
      (mul_le_mul_of_nonneg_left (Nat.floor_le ht) (by positivity)).trans_lt size
    simpa only [card_attach] using (show (Nat.smoothNumbersUpTo ⌊x⌋₊ k).card * ⌊t⌋₊ < F.card by
      exact_mod_cast h)
  obtain ⟨a₀,_,hG⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps big
  let U := F.attach.filter fun n => a n = a₀
  have hU : t < (U.card : ℝ) := Nat.lt_of_floor_lt hG
  have posU : 0 < U.card := by
    exact_mod_cast (ht.trans_lt hU)
  obtain ⟨n₀, hn₀⟩ := card_pos.mp posU
  let s' := σ 1 (b n₀)
  have inpart (n : F) (hn : n ∈ U) : a n = a₀ := (mem_filter.mp hn).2
  have sig (n : F) (hn : n ∈ U) : σ 1 a₀ * σ 1 (b n) = s := by
    rw [← inpart n hn, ← ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cop n),
      prod n, (fiber _ n.property).2]
  have apos : 0 < σ 1 a₀ := by
    rw [← inpart n₀ hn₀]
    exact ArithmeticFunction.sigma_pos_iff.mpr (pa n₀)
  have sig_eq (n : F) (hn : n ∈ U) : σ 1 (b n) = s' :=
    Nat.eq_of_mul_eq_mul_left apos ((sig n hn).trans (sig n₀ hn₀).symm)
  have cap : s' ≤ s := by
    rw [← sig n₀ hn₀]
    exact Nat.le_mul_of_pos_left _ apos
  let G := U.image b
  have hCard : G.card = U.card := by
    apply card_image_of_injOn
    intro n hn m hm he
    apply Subtype.ext
    rw [← prod n, ← prod m, inpart n hn, inpart m hm, he]
  refine ⟨s',G,cap,by simpa only [hCard] using hU,?_⟩
  intro u hu
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hu
  have bound : b n ≤ ⌊x⌋₊ :=
    (Nat.le_of_dvd (fiber _ n.property).1 ⟨a n, (prod n).symm.trans (mul_comm _ _)⟩).trans (below n)
  refine ⟨pb n, (self_le_sigma _).trans_eq (sig_eq n hn), ?_,
    coprime_small (pb n) (by decide) (by omega) (hp n),
    coprime_small (pb n) (by decide) (by omega) (hp n),sig_eq n hn⟩
  simpa only [sig_eq n hn] using rough (b n) (pb n) bound (hp n)

private lemma eventually_scaled_power {c a b : ℝ} (hc : 0 < c) (hab : a < b) :
    ∀ᶠ x : ℝ in atTop, x ^ a < (x / c) ^ b := by
  have hlarge : ∀ᶠ x : ℝ in atTop, c ^ b + 1 ≤ x ^ (b - a) :=
    (tendsto_atTop.1 (tendsto_rpow_atTop (sub_pos.mpr hab))) _
  filter_upwards [hlarge,eventually_gt_atTop (0 : ℝ)] with x h hx
  rw [Real.div_rpow hx.le hc.le,lt_div_iff₀ (Real.rpow_pos_of_pos hc _)]
  calc
    x ^ a * c ^ b < x ^ a * x ^ (b - a) := mul_lt_mul_of_pos_left (by linarith)
      (Real.rpow_pos_of_pos hx _)
    _ = x ^ b := by rw [← Real.rpow_add hx]; congr 1; ring

private lemma scaling_tends {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => x / c) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [eventually_ge_atTop (a * c)] with x hx
  exact (le_div_iff₀ hc).mpr hx

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → OMA.R_Erdos830_erdos_830_parts_ii_R1.H1 := by
  intro h₁ h₂ ε hε
  classical
  let δ := ε / 8
  have δpos : 0 < δ := by dsimp [δ]; positivity
  have scale := scaling_tends (show (0 : ℝ) < 504 by norm_num)
  have thick := scale.eventually (h₁ δ δpos)
  have rough := scale.eventually (h₂ δ δpos)
  have gap := eventually_scaled_power (c:=504) (a:=2-ε) (b:=2*(1-3*δ))
    (by norm_num) (by dsimp [δ]; linarith)
  filter_upwards [thick,rough,gap,scale.eventually (eventually_ge_atTop (1:ℝ))] with x a b power h
  let y := x/504
  have hy : 0 < y := zero_lt_one.trans_le h
  obtain ⟨s,F,hs,hF,hσ⟩ := a
  obtain ⟨k,hk,hc,hrough⟩ := b
  have lower : ((Nat.smoothNumbersUpTo ⌊y⌋₊ k).card : ℝ) * y ^ (1-3*δ) < F.card := by
    have hmul : ((Nat.smoothNumbersUpTo ⌊y⌋₊ k).card : ℝ) * y ^ (1-3*δ) ≤
        y ^ δ * y ^ (1-3*δ) := mul_le_mul_of_nonneg_right hc (by positivity)
    rw [← Real.rpow_add hy, show δ+(1-3*δ)=1-2*δ by ring] at hmul
    exact (hmul.trans (Real.rpow_le_rpow_of_exponent_le h (by linarith))).trans_lt hF
  obtain ⟨s',G,hs',cardG,good⟩ :=
    cut_fiber y k s F (y ^ (1-3*δ)) (by positivity) hk hs hσ hrough lower
  have hcapReal : (504*s' : ℝ) ≤ x := by
    have hsy : (s' : ℝ) ≤ y := (by exact_mod_cast hs'.trans hs : (s' : ℝ) ≤ (⌊y⌋₊ : ℝ)).trans
      (Nat.floor_le hy.le)
    dsimp only [y] at hsy
    linarith
  have hcap : 504*s' ≤ ⌊x⌋₊ :=
    Nat.le_floor (by exact_mod_cast hcapReal)
  have num := OMA.R_Erdos830_erdos_830_parts_ii_R1.candidate_count_of_fiber x s' G hcap good
  have hnum : (G.card : ℝ) * G.card ≤ ((Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter fun (a,b) =>
      σ 1 a = σ 1 b ∧ 2*a < σ 1 a ∧ σ 1 a < 2*b ∧ σ 1 a ≤ 2*⌊x⌋₊).card := by exact_mod_cast num
  refine power.trans_le ?_
  refine le_trans ?_ hnum
  rw [mul_comm (2 : ℝ), Real.rpow_mul hy.le, Real.rpow_two]
  nlinarith only [cardG,show 0 ≤ y ^ (1-3*δ) by positivity]

private lemma large_raw_fiber (x ε : ℝ) (hx : 1 ≤ x) (h :
    x ^ (2-ε) < (((Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter fun (a,b) =>
      σ 1 a = σ 1 b ∧ 2*a < σ 1 a ∧ σ 1 a < 2*b ∧ σ 1 a ≤ 2*⌊x⌋₊).card : ℝ)) :
    ∃ (s : ℕ) (F : Finset ℕ), s ≤ 2*⌊x⌋₊ ∧ x ^ (1-ε) < (F.card : ℝ) ∧
      ∀ n ∈ F, 0 < n ∧ σ 1 n = s := by
  classical
  let S := Finset.Icc 1 ⌊x⌋₊
  let C := (S ×ˢ S).filter fun (a,b) =>
    σ 1 a = σ 1 b ∧ 2*a < σ 1 a ∧ σ 1 a < 2*b ∧ σ 1 a ≤ 2*⌊x⌋₊
  let T := ⌊x ^ (1-ε)⌋₊
  have hc : (S.card : ℝ) ≤ x := by
    have hcard : S.card = ⌊x⌋₊ := by simp [S]
    rw [hcard]
    exact Nat.floor_le (by linarith)
  have hmul : (S.card : ℝ) * (T : ℝ) ≤ x ^ (2-ε) := calc
    _ ≤ x * x ^ (1-ε) := mul_le_mul hc (Nat.floor_le (by positivity)) (by positivity) (by linarith)
    _ = _ := by
      nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_add (by linarith : 0 < x)]
      congr 1
      ring
  have bound : S.card * T < C.card := by exact_mod_cast (hmul.trans_lt h)
  have maps (p : ℕ × ℕ) (hp : p ∈ C) : p.1 ∈ S :=
    (mem_product.mp (mem_filter.mp hp).1).1
  obtain ⟨a,_,ha⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps bound
  let D := C.filter fun p => p.1 = a
  let F := D.image Prod.snd
  have cardF : F.card = D.card := by
    apply card_image_of_injOn
    intro p hp q hq he
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
  have big : x ^ (1-ε) < (F.card : ℝ) := by
    rw [cardF]
    exact Nat.lt_of_floor_lt ha
  have hD : D.Nonempty := card_pos.mp ((Nat.zero_le T).trans_lt ha)
  obtain ⟨g,hg⟩ := hD
  have eq : g.1 = a := (mem_filter.mp hg).2
  have hcand := (mem_filter.mp (mem_filter.mp hg).1).2
  change σ 1 g.1 = σ 1 g.2 ∧ 2*g.1 < σ 1 g.1 ∧ σ 1 g.1 < 2*g.2 ∧
    σ 1 g.1 ≤ 2*⌊x⌋₊ at hcand
  refine ⟨σ 1 a,F,eq ▸ hcand.2.2.2,big,?_⟩
  intro n hn
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
  have hfirst : p.1 = a := (mem_filter.mp hp).2
  have hPc := mem_filter.mp (mem_filter.mp hp).1
  have hn := (mem_Icc.mp (mem_product.mp hPc.1).2).1
  have eqσ : σ 1 p.1 = σ 1 p.2 := hPc.2.1
  exact ⟨by omega,eqσ.symm.trans (congrArg (σ 1) hfirst)⟩

/-- The crossing count forces a near-linear fiber even without the cutoff hypothesis. -/
theorem near_linear_fiber_of_candidates : OMA.R_Erdos830_erdos_830_parts_ii_R1.H1 → H1 := by
  intro h ε hε
  have scale := scaling_tends (by norm_num : (0 : ℝ) < 2)
  have power := eventually_scaled_power (c:=2) (a:=1-ε) (b:=1-ε/2)
    (by norm_num) (by linarith)
  filter_upwards [scale.eventually (h (ε/2) (by positivity)), power,
    scale.eventually (eventually_ge_atTop (1:ℝ))] with x hx hp hpos
  obtain ⟨s,F,hs,hF,hfiber⟩ := large_raw_fiber (x/2) (ε/2) hpos hx
  have hf : 2*⌊x/2⌋₊ ≤ ⌊x⌋₊ := by
    have real : (⌊x/2⌋₊ : ℝ) ≤ x/2 := Nat.floor_le (by linarith)
    refine Nat.le_floor ?_
    push_cast
    linarith
  exact ⟨s,F,hs.trans hf,hp.trans hF,hfiber⟩

private lemma smooth_sqrt_count (n k : ℕ) :
    (Nat.smoothNumbersUpTo n k).card ≤
      2 ^ k * (Nat.smoothNumbersUpTo n.sqrt k).card := by
  classical
  let E := k.primesBelow.powerset ×ˢ Nat.smoothNumbersUpTo n.sqrt k
  let f (p : Finset ℕ × ℕ) := p.2 ^ 2 * p.1.prod id
  have sub : Nat.smoothNumbersUpTo n k ⊆ E.image f := by
    intro a ha
    obtain ⟨han,has⟩ := Nat.mem_smoothNumbersUpTo.mp ha
    obtain ⟨S,hS,v,hv⟩ := Nat.eq_prod_primes_mul_sq_of_mem_smoothNumbers has
    have dvd : v ∣ a := ⟨v * S.prod id, by rw [hv]; ring⟩
    have hs := Nat.mem_smoothNumbers_of_dvd has dvd
    have pv : 1 ≤ S.prod id := Finset.one_le_prod' fun p hp =>
      (Nat.prime_of_mem_primesBelow (Finset.mem_powerset.mp hS hp)).one_le
    have sq : v ^ 2 ≤ n := by
      have := Nat.mul_le_mul_left (v ^ 2) pv
      simpa only [mul_one] using this.trans (hv ▸ han)
    exact Finset.mem_image.mpr ⟨(S,v),Finset.mem_product.mpr ⟨hS,
      Nat.mem_smoothNumbersUpTo.mpr ⟨Nat.le_sqrt'.mpr sq,hs⟩⟩,hv.symm⟩
  have pw : k.primesBelow.card ≤ k := by
    simpa only [Finset.card_range] using
      Finset.card_le_card (show k.primesBelow ⊆ Finset.range k from Finset.filter_subset _ _)
  calc
    _ ≤ E.card := (Finset.card_le_card sub).trans Finset.card_image_le
    _ ≤ _ := by
      simp only [E,Finset.card_product,Finset.card_powerset]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) pw)

private lemma smooth_power_count (m n k : ℕ) :
    ((Nat.smoothNumbersUpTo n k).card : ℝ) ≤
      (2 : ℝ) ^ (k*m) * (n : ℝ) ^ ((1/2 : ℝ) ^ m) := by
  induction m generalizing n with
  | zero =>
    have hs := Nat.smoothNumbersUpTo_card_add_roughNumbersUpTo_card n k
    simp only [mul_zero,pow_zero,Real.rpow_one,one_mul]
    exact_mod_cast (show (Nat.smoothNumbersUpTo n k).card ≤ n by omega)
  | succ m ih =>
    have hsqrt : (n.sqrt : ℝ) ≤ (n : ℝ) ^ (1/2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by exact_mod_cast (Nat.le_sqrt'.mp (le_refl n.sqrt)))
    have hs := smooth_sqrt_count n k
    have hs' : ((Nat.smoothNumbersUpTo n k).card : ℝ) ≤
        (2 : ℝ)^k * (Nat.smoothNumbersUpTo n.sqrt k).card := by exact_mod_cast hs
    refine hs'.trans ?_
    calc
      _ ≤ (2 : ℝ)^k * ((2 : ℝ)^(k*m) * (n.sqrt : ℝ)^((1/2 : ℝ)^m)) :=
        mul_le_mul_of_nonneg_left (ih n.sqrt) (by positivity)
      _ ≤ (2 : ℝ)^k * ((2 : ℝ)^(k*m) * ((n : ℝ)^(1/2 : ℝ))^((1/2 : ℝ)^m)) := by
        gcongr
      _ = _ := by
        rw [← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ)), ← pow_succ', Nat.mul_succ, pow_add]
        ring

private lemma sigma_geometric_bound {p k e : ℕ} (hk : 2 ≤ k) (hp : k ≤ p) :
    (∑ i ∈ Finset.range (e+1), (p : ℝ)^i) ≤
      (((k : ℝ)-1)⁻¹ + 1) * (p : ℝ)^e := by
  have kp : (k : ℝ) ≤ p := by exact_mod_cast hp
  have kp₂ : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have pk : 0 < (p : ℝ)-1 := by linarith
  have kk : 0 < (k : ℝ)-1 := by linarith
  have h : (∑ i ∈ Finset.range (e+1), (p : ℝ)^i) ≤
      (((p : ℝ)-1)⁻¹ + 1) * (p : ℝ)^e := by
    apply (le_of_mul_le_mul_right ?_ pk)
    rw [geom_sum_mul,pow_succ]
    have eq : ((((p : ℝ)-1)⁻¹ + 1) * (p : ℝ)^e) * ((p : ℝ)-1) =
        (p : ℝ)^e * p := by
      have hi := inv_mul_cancel₀ pk.ne'
      calc
        _ = ((p : ℝ)^e) * ((((p : ℝ)-1)⁻¹+1)*((p : ℝ)-1)) := by ring
        _ = _ := by rw [add_mul,hi,one_mul]; ring
    linarith
  exact h.trans (mul_le_mul_of_nonneg_right
    (add_le_add (inv_anti₀ kk (sub_le_sub_right kp 1)) le_rfl) (by positivity))

private lemma rough_ratio {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (primeCut : ∀ p ∈ n.primeFactors, k ≤ p)
    (bound : Real.log n ≤ ((k : ℝ)-1) * Real.log k / 20) :
    9 * σ 1 n < 10 * n := by
  have kn : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have logk : 0 < Real.log k := Real.log_pos (by linarith)
  have kp : 0 < (k : ℝ)-1 := by linarith
  have nr : (0 : ℝ) < n := by exact_mod_cast hn
  have pr (p : ℕ) (hp : p ∈ n.primeFactors) : p ≤ p ^ n.factorization p := by
    exact le_self_pow (Nat.prime_of_mem_primeFactors hp).one_le
      (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
  have pow_bound : k ^ n.primeFactors.card ≤ n := by
    calc
      _ = ∏ _p ∈ n.primeFactors, k := by simp
      _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Finset.prod_le_prod' fun p hp => (primeCut p hp).trans (pr p hp)
      _ = n := by
        rw [← Nat.support_factorization]
        exact Nat.prod_factorization_pow_eq_self hn.ne'
  have log_bound : (n.primeFactors.card : ℝ) * Real.log k ≤ Real.log n := by
    have p : ((k : ℝ)^n.primeFactors.card) ≤ n := by exact_mod_cast pow_bound
    have h := Real.log_le_log (by positivity : 0 < (k:ℝ)^n.primeFactors.card) p
    rwa [Real.log_pow] at h
  have count_bound : (n.primeFactors.card : ℝ) * ((k : ℝ)-1)⁻¹ ≤ 1/20 := by
    rw [← div_eq_mul_inv, div_le_iff₀ kp]
    have h := (le_div_iff₀ logk).mpr log_bound
    have comp := (div_le_div_of_nonneg_right bound logk.le)
    have eq : (((k : ℝ)-1) * Real.log k / 20) / Real.log k = ((k : ℝ)-1) / 20 := by
      field_simp
    rw [eq] at comp
    convert h.trans comp using 1 <;> ring
  have sig : (σ 1 n : ℝ) ≤ ((((k : ℝ)-1)⁻¹+1)^n.primeFactors.card) * n := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne']
    push_cast
    simp only [Nat.mul_one]
    calc
      _ ≤ ∏ p ∈ n.primeFactors, ((((k : ℝ)-1)⁻¹+1) * (p : ℝ) ^ n.factorization p) :=
        Finset.prod_le_prod (fun _ _ => by positivity) fun p hp =>
          sigma_geometric_bound hk (primeCut p hp)
      _ = _ := by
        rw [Finset.prod_mul_distrib]
        have hn' : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = n := by
          exact_mod_cast (show (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n by
            rw [← Nat.support_factorization]; exact Nat.prod_factorization_pow_eq_self hn.ne')
        simp [hn']
  have hExp : Real.exp (1/20 : ℝ) < 10 / 9 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (10/9 : ℝ))
    have l : (1/20 : ℝ) < Real.log (10/9) := by
      norm_num at h ⊢
      linarith
    simpa only [Real.exp_log (by norm_num : 0 < (10/9 : ℝ))] using Real.exp_strictMono l
  have hPow : ((((k : ℝ)-1)⁻¹+1)^n.primeFactors.card) < 10/9 := calc
    _ ≤ (Real.exp ((k : ℝ)-1)⁻¹)^n.primeFactors.card :=
      pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    _ = Real.exp ((n.primeFactors.card : ℝ) * ((k : ℝ)-1)⁻¹) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (1/20) := Real.exp_le_exp.mpr count_bound
    _ < _ := hExp
  have hb := sig.trans_lt (mul_lt_mul_of_pos_right hPow nr)
  have hr : 9 * (σ 1 n : ℝ) < 10 * (n : ℝ) := by linarith only [hb]
  exact_mod_cast hr

/-- A cutoff proportional to log x has subpower smooth count. The logarithm
of the cutoff bounds the number of large prime factors. -/
theorem logarithmic_cutoff : H2 := by
  intro ε hε
  have decay : Tendsto (fun m : ℕ => (1/2 : ℝ)^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨m,hm⟩ := (decay.eventually (eventually_lt_nhds (show (0:ℝ) < ε/2 by positivity))).exists
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := ε / (2 * ((m : ℝ)+1) * Real.log 2)
  have cpos : 0 < c := by dsimp [c]; positivity
  have rate : c * ((m : ℝ) * Real.log 2) ≤ ε/2 := by
    have eq : c * (2 * ((m : ℝ)+1) * Real.log 2) = ε := by
      dsimp only [c]
      field_simp
    nlinarith only [eq, mul_pos cpos log2]
  let K : ℕ := max 285 ⌈Real.exp (40/c)⌉₊
  have hlog := (tendsto_atTop.1 Real.tendsto_log_atTop) (((K:ℝ)+4)/c)
  filter_upwards [hlog,eventually_ge_atTop (1:ℝ)] with x hx hx₁
  have xpos : 0 < x := zero_lt_one.trans_le hx₁
  have logx := Real.log_nonneg hx₁
  let k := ⌊c * Real.log x⌋₊
  have kUpper : (k : ℝ) ≤ c * Real.log x := Nat.floor_le (mul_nonneg cpos.le logx)
  have size : (K : ℝ) + 4 ≤ c * Real.log x := by
    have h := (div_le_iff₀ cpos).mp hx
    simpa only [mul_comm (Real.log x)] using h
  have kK : K ≤ k := Nat.le_floor (by linarith)
  have k285 : 285 ≤ k := (le_max_left _ _).trans kK
  have khalf : (c/2)*Real.log x ≤ (k : ℝ)-1 := by
    have h := Nat.lt_floor_add_one (c * Real.log x)
    change c * Real.log x < (k : ℝ)+1 at h
    have hK : (0:ℝ) ≤ K := by positivity
    linarith
  have klog : 40/c ≤ Real.log k := by
    have ex : Real.exp (40/c) ≤ (K : ℝ) := by
      have h : ⌈Real.exp (40/c)⌉₊ ≤ K := le_max_right _ _
      exact (Nat.le_ceil _).trans (by exact_mod_cast h)
    have h := Real.log_le_log (Real.exp_pos _) (ex.trans (by exact_mod_cast kK : (K:ℝ) ≤ k))
    simpa only [Real.log_exp] using h
  have bound : Real.log x ≤ ((k : ℝ)-1)*Real.log k/20 := by
    have h := mul_le_mul khalf klog (by positivity) (by linarith : 0 ≤ (k : ℝ)-1)
    have eq : (c/2 * Real.log x) * (40/c) = 20*Real.log x := by
      field_simp
      <;> ring
    rw [eq] at h
    linarith
  refine ⟨k,k285,?_,?_⟩
  · have count := smooth_power_count m ⌊x⌋₊ k
    have smallPow : (2 : ℝ)^(k*m) ≤ x ^ (ε/2) := by
      rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
        Real.rpow_def_of_pos xpos,Real.exp_le_exp,Nat.cast_mul]
      have h := mul_le_mul_of_nonneg_right kUpper (by positivity : 0 ≤ (m : ℝ)*Real.log 2)
      have r := mul_le_mul_of_nonneg_right rate logx
      nlinarith only [h,r]
    have smaller : (⌊x⌋₊ : ℝ) ^ ((1/2 : ℝ)^m) ≤ x ^ (ε/2) :=
      (Real.rpow_le_rpow (by positivity) (Nat.floor_le xpos.le) (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le hx₁ hm.le)
    refine count.trans ?_
    rw [show ε = ε/2 + ε/2 by ring,Real.rpow_add xpos]
    exact mul_le_mul smallPow smaller (by positivity) (by positivity)
  · intro n hn nBound allPrime
    have nreal : (n : ℝ) ≤ x :=
      (by exact_mod_cast nBound : (n:ℝ) ≤ ⌊x⌋₊).trans (Nat.floor_le xpos.le)
    have nlog := (Real.log_le_log (by exact_mod_cast hn : (0:ℝ) < n) nreal).trans bound
    exact rough_ratio hn (by omega) allPrime nlog

/-- Near-linear fibers are exactly the remaining condition. -/
theorem candidate_supply_iff : H1 ↔ OMA.R_Erdos830_erdos_830_parts_ii_R1.H1 :=
  ⟨fun h => main h logarithmic_cutoff, near_linear_fiber_of_candidates⟩

end Proof
end OMA.R_Erdos830_erdos_830_parts_ii_R1_H1_R1
