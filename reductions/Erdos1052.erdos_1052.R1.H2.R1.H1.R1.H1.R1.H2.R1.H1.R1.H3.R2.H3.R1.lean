import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2
import Mathlib

/-! A compactness reduction from dyadic exponents to the size of prime forests.
Parent arithmetic uses the merged prime-donor facts in the R1.H2.R1.H1.R1 ancestor. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2_H3_R1

open Filter Set Finset
open scoped Topology Pointwise BigOperators

theorem bounded_support (m : ℕ) : ∃ A : ℕ, ∀ (a : ℕ) (R : Finset ℕ),
    R.card ≤ m → (∀ p ∈ R, p % 2 = 1) →
    (2^a+1)*2^18*(∏ p ∈ R, (p+1)) = 2^(a+1)*(3^6*257)*(∏ p ∈ R, p) →
    a ≤ A := by
  classical
  let base : Set ℝ := insert 1 (Set.range fun n : ℕ => 1 + ((2 * (n : ℝ) + 1)⁻¹))
  let products : ℕ → Set ℝ := Nat.rec {1} (fun _ s => base * s)
  let oddDen : ℝ → Prop := fun x => ∃ u v : ℕ, v % 2 = 1 ∧ x * (v : ℝ) = (u : ℝ)
  have base_compact  : IsCompact base := by
    have hd : Tendsto (fun n : ℕ => 2 * (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n] : ∀ n : ℕ, (n : ℝ) ≤ 2 * (n : ℝ) + 1)
        tendsto_natCast_atTop_atTop
    have hi := tendsto_inv_atTop_zero.comp hd
    have h : Tendsto (fun n : ℕ => 1 + (2 * (n : ℝ) + 1)⁻¹) atTop (𝓝 (1 : ℝ)) := by
      simpa only [Function.comp_apply, add_zero] using tendsto_const_nhds.add hi
    exact h.isCompact_insert_range

  have products_compact (m : ℕ) : IsCompact (products m) := by
    induction m with
    | zero => exact isCompact_singleton
    | succ m ih => exact base_compact.mul ih

  have base_one  : (1 : ℝ) ∈ base := by
    simp [base]

  have odd_ratio_mem {p : ℕ} (hp : p % 2 = 1) : ((p : ℝ) + 1) / p ∈ base := by
    have h : p = 2 * (p / 2) + 1 := by omega
    have hc : (p : ℝ) = 2 * ((p / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h
    have hp0n : p ≠ 0 := by omega
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp0n
    apply Set.mem_insert_of_mem
    refine ⟨p / 2, ?_⟩
    dsimp only
    rw [← hc]
    field_simp

  have products_one (m : ℕ) : (1 : ℝ) ∈ products m := by
    induction m with
    | zero => simp [products]
    | succ m ih => exact Set.mem_mul.mpr ⟨1, base_one, 1, ih, one_mul _⟩

  have prod_mem (m : ℕ) (R : Finset ℕ) (hc : R.card ≤ m)
    (ho : ∀ p ∈ R, p % 2 = 1) : (∏ p ∈ R, (((p : ℝ) + 1) / p)) ∈ products m := by
    classical
    induction m generalizing R with
    | zero =>
      have he : R = ∅ := Finset.card_eq_zero.mp (by omega)
      simp [he, products]
    | succ m ih =>
      by_cases he : R = ∅
      · simp [he, products_one]
      · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr he
        have hc' : (R.erase p).card ≤ m := by
          have := Finset.card_erase_of_mem hp
          omega
        have hrest := ih (R.erase p) hc' (fun q hq => ho q (Finset.mem_of_mem_erase hq))
        rw [← Finset.mul_prod_erase R _ hp]
        exact Set.mem_mul.mpr ⟨_, odd_ratio_mem (ho p hp), _, hrest, rfl⟩
  have base_oddDen {x : ℝ} (hx : x ∈ base) : oddDen x := by
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ⟨1, 1, by decide, by norm_num⟩
    · obtain ⟨n, rfl⟩ := hx
      refine ⟨2*n+2, 2*n+1, by omega, ?_⟩
      push_cast
      field_simp
      ring

  have oddDen_mul {x y : ℝ} (hx : oddDen x) (hy : oddDen y) : oddDen (x*y) := by
    obtain ⟨u,v,hv,hx⟩ := hx
    obtain ⟨s,t,ht,hy⟩ := hy
    refine ⟨u*s,v*t,by simp [Nat.mul_mod, hv, ht],?_⟩
    push_cast
    calc
      x * y * ((v : ℝ) * t) = (x * v) * (y * t) := by ring
      _ = _ := by rw [hx, hy]

  have products_oddDen (m : ℕ) {x : ℝ} (hx : x ∈ products m) : oddDen x := by
    induction m generalizing x with
    | zero =>
      have he : x = 1 := hx
      subst x
      exact ⟨1,1,by decide,by norm_num⟩
    | succ m ih =>
      obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_mul.mp hx
      exact oddDen_mul (base_oddDen ha) (ih hb)

  have target_not_mem (m : ℕ) : (187353 / 131072 : ℝ) ∉ products m := by
    intro hm
    obtain ⟨u,v,hv,he⟩ := products_oddDen m hm
    have hr : (187353 : ℝ) * v = 131072 * u := by linarith
    have hn : 187353 * v = 131072 * u := by exact_mod_cast hr
    have hmod := congrArg (fun n : ℕ => n % 2) hn
    simp [Nat.mul_mod, hv] at hmod
  have ratio_limit  : Tendsto (fun a : ℕ => (187353 / 131072 : ℝ) /
    (1 + ((2 : ℝ)^a)⁻¹)) atTop (𝓝 (187353 / 131072 : ℝ)) := by
    have hp : Tendsto (fun a : ℕ => (2 : ℝ)^a) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hi := tendsto_inv_atTop_zero.comp hp
    have hd : Tendsto (fun a : ℕ => 1 + ((2 : ℝ)^a)⁻¹) atTop (𝓝 (1 : ℝ)) := by
      simpa only [Function.comp_apply, add_zero] using tendsto_const_nhds.add hi
    have h := (tendsto_const_nhds (x := (187353 / 131072 : ℝ)) (f := (atTop : Filter ℕ))).div hd (by norm_num : (1:ℝ) ≠ 0)
    change Tendsto (fun a : ℕ => (187353 / 131072 : ℝ) / (1 + ((2 : ℝ)^a)⁻¹)) atTop (𝓝 ((187353 / 131072 : ℝ) / 1)) at h
    simpa only [div_one] using h
  have hopen := (products_compact m).isClosed.isOpen_compl
  have he := ratio_limit.eventually (hopen.mem_nhds (target_not_mem m))
  obtain ⟨A,hA⟩ := eventually_atTop.mp he
  refine ⟨A,?_⟩
  intro a R hc ho E
  by_contra hgt
  have hm := prod_mem m R hc ho
  have hr : ((2:ℝ)^a+1)*2^18*(∏ p ∈ R, ((p:ℝ)+1)) =
      (2:ℝ)^(a+1)*(3^6*257)*(∏ p ∈ R, (p:ℝ)) := by
        have h := congrArg (fun n : ℕ => (n : ℝ)) E
        push_cast at h
        norm_num at h ⊢
        exact h
  have hden : (∏ p ∈ R, (p:ℝ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have := ho p hp
    have hp0 : p ≠ 0 := by omega
    exact_mod_cast hp0
  have hpow : (2:ℝ)^a ≠ 0 := by positivity
  have hpos : 0 < (2:ℝ)^a := by positivity
  have hden2 : (1 + ((2:ℝ)^a)⁻¹) ≠ 0 := by positivity
  have heq : (∏ p ∈ R, (((p : ℝ) + 1) / p)) =
      (187353 / 131072 : ℝ) / (1 + ((2 : ℝ)^a)⁻¹) := by
    rw [Finset.prod_div_distrib]
    rw [div_eq_div_iff hden hden2]
    simp only [pow_succ (2:ℝ) a] at hr
    norm_num at hr
    field_simp [hpow]
    linear_combination hr / 2
  exact hA a (by omega) (heq ▸ hm)




theorem forest_bound (R : Finset ℕ) (B L : ℕ)
    (hodd : ∀ p ∈ R, p.Prime ∧ p % 2 = 1)
    (huniq : ∀ q ∈ R, ∀ p ∈ R, ∀ t ∈ R, q ∣ p+1 → q ∣ t+1 → p=t)
    (hB : (R.filter (fun p => ∀ q ∈ R, ¬ q ∣ p+1)).card ≤ B)
    (hL : ∀ (f : ℕ → ℕ) (k : ℕ),
      (∀ i ≤ k, f i ∈ R) →
      (∀ i < k, f i < f (i+1) ∧ f i ∣ f (i+1)+1) → k ≤ L) :
    R.card ≤ B * (L+1) := by
  classical
  let leaves := R.filter (fun p => ∀ q ∈ R, ¬ q ∣ p+1)
  let parent : ℕ → ℕ := fun q =>
    if h : ∃ p ∈ R, q ∣ p+1 then Classical.choose h else q
  have par_eq {p q : ℕ} (hq : q ∈ R) (hp : p ∈ R) (hd : q ∣ p+1) :
      parent q = p := by
    dsimp [parent]
    rw [dif_pos ⟨p,hp,hd⟩]
    exact huniq q hq _ (Classical.choose_spec (show ∃ t ∈ R, q ∣ t+1 from ⟨p,hp,hd⟩)).1
      p hp (Classical.choose_spec (show ∃ t ∈ R, q ∣ t+1 from ⟨p,hp,hd⟩)).2 hd
  have child_lt {p q : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hd : q ∣ p+1) :
      q < p := by
    have hl := Nat.le_of_dvd (by omega : 0 < p+1) hd
    have hq2 := (hodd q hq).1.two_le
    have hpodd := (hodd p hp).2
    have hqodd := (hodd q hq).2
    have hne : q ≠ p := by
      intro he
      subst q
      have h1 : p ∣ 1 := by simpa using Nat.dvd_sub hd (dvd_rfl : p ∣ p)
      exact (by omega : ¬ p ≤ 1) (Nat.le_of_dvd (by decide) h1)
    omega
  have reaches : ∀ p ∈ R, ∃ l ∈ leaves, ∃ k : ℕ,
      parent^[k] l = p ∧
      (∀ i ≤ k, parent^[i] l ∈ R) ∧
      (∀ i < k, parent^[i] l < parent^[i+1] l ∧ parent^[i] l ∣ parent^[i+1] l + 1) := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp
      by_cases hleaf : ∀ q ∈ R, ¬ q ∣ p+1
      · refine ⟨p, mem_filter.mpr ⟨hp,hleaf⟩, 0, rfl, ?_, ?_⟩
        · intro i hi
          have : i = 0 := by omega
          subst i
          exact hp
        · intro i hi
          omega
      · push Not at hleaf
        obtain ⟨q,hq,hd⟩ := hleaf
        obtain ⟨l,hl,k,hk,hm,hstep⟩ := ih q (child_lt hp hq hd) hq
        have he : parent^[k+1] l = p := by
          rw [Function.iterate_succ_apply', hk, par_eq hq hp hd]
        refine ⟨l,hl,k+1,he,?_,?_⟩
        · intro i hi
          by_cases h : i ≤ k
          · exact hm i h
          · have : i = k+1 := by omega
            rw [this,he]
            exact hp
        · intro i hi
          by_cases h : i < k
          · exact hstep i h
          · have : i = k := by omega
            rw [this,hk,he]
            exact ⟨child_lt hp hq hd,hd⟩
  let pairs := leaves ×ˢ range (L+1)
  have hsub : R ⊆ pairs.image (fun w => parent^[w.2] w.1) := by
    intro p hp
    obtain ⟨l,hl,k,hk,hm,hs⟩ := reaches p hp
    have hkl : k ≤ L := hL (fun i => parent^[i] l) k hm hs
    exact mem_image.mpr ⟨(l,k),mem_product.mpr ⟨hl,mem_range.mpr (by omega)⟩,hk⟩
  calc
    R.card ≤ (pairs.image (fun w => parent^[w.2] w.1)).card := card_le_card hsub
    _ ≤ pairs.card := card_image_le
    _ = leaves.card * (L+1) := by simp [pairs]
    _ ≤ B * (L+1) := Nat.mul_le_mul_right _ hB

theorem leaf_bound (R : Finset ℕ) (B : ℕ)
    (h3 : (∑ p ∈ R, (p+1).factorization 3) ≤ 6)
    (hB : (R.filter (fun p => ¬ 3 ∣ p+1 ∧ ∀ q ∈ R, ¬ q ∣ p+1)).card ≤ B) :
    (R.filter (fun p => ∀ q ∈ R, ¬ q ∣ p+1)).card ≤ B+6 := by
  classical
  let L := R.filter (fun p => ∀ q ∈ R, ¬ q ∣ p+1)
  let G := R.filter (fun p => ¬ 3 ∣ p+1 ∧ ∀ q ∈ R, ¬ q ∣ p+1)
  let D := R.filter (fun p => 3 ∣ p+1)
  change G.card ≤ B at hB
  have hsub : L ⊆ G ∪ D := by
    intro p hp
    obtain ⟨hr,hl⟩ := mem_filter.mp hp
    by_cases h : 3 ∣ p+1
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,h,hl⟩)
  have hD : D.card ≤ 6 := by
    calc
      D.card = ∑ p ∈ D, (1:ℕ) := by simp
      _ ≤ ∑ p ∈ D, (p+1).factorization 3 := by
        apply sum_le_sum
        intro p hp
        exact Nat.prime_three.factorization_pos_of_dvd (by omega) (mem_filter.mp hp).2
      _ ≤ ∑ p ∈ R, (p+1).factorization 3 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by simp)
      _ ≤ 6 := h3
  calc
    L.card ≤ (G ∪ D).card := card_le_card hsub
    _ ≤ G.card + D.card := card_union_le G D
    _ ≤ B+6 := by omega



/-- Terminal primes with no odd prime factor of their successor are Mersenne primes.
    Bound just the number of these terminal primes in the residual support. -/
def H1 : Prop := ∃ B : ℕ, ∀ (a : ℕ) (R : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) → a % (2*d) ≠ d) →
    (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ)) →
    (∀ p ∈ R, ¬257 ∣ p+1) →
    (2^a+1)*2^18*(∏ p ∈ R, (p+1)) = 2^(a+1)*(3^6*257)*(∏ p ∈ R, p) →
    (∑ p ∈ R, (p+1).factorization 3) ≤ 6 →
    5 ∈ R → 19 ∈ R → 31 ∈ R →
    (R.filter (fun p => (p+1).primeFactors ⊆ ({2} : Finset ℕ))).card ≤ B

/-- Bound the lengths of ascending prime chains in the residual support.
    The first member is a prime divisor of one plus the second, and so on. -/
def H2 : Prop := ∃ L : ℕ, ∀ (a : ℕ) (R : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) → a % (2*d) ≠ d) →
    (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ)) →
    (∀ p ∈ R, ¬257 ∣ p+1) →
    (2^a+1)*2^18*(∏ p ∈ R, (p+1)) = 2^(a+1)*(3^6*257)*(∏ p ∈ R, p) →
    (∑ p ∈ R, (p+1).factorization 3) ≤ 6 →
    5 ∈ R → 19 ∈ R → 31 ∈ R →
    ∀ (f : ℕ → ℕ) (k : ℕ), (∀ i ≤ k, f i ∈ R) →
      (∀ i < k, f i < f (i+1) ∧ f i ∣ f (i+1)+1) → k ≤ L

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2.H3 := by
  classical
  intro h1 h2
  obtain ⟨B,hB⟩ := h1
  obtain ⟨L,hL⟩ := h2
  obtain ⟨A,hA⟩ := bounded_support ((B+6)*(L+1))
  refine ⟨A,?_⟩
  intro a R h8 ha hd hR h257 E h3 h5 h19 h31
  have hp (p : ℕ) (hp : p ∈ R) : p.Prime ∧ p ≠ 2 := ⟨(hR p hp).1,(hR p hp).2.1⟩
  have ho (p : ℕ) (hp' : p ∈ R) : p.Prime ∧ p % 2 = 1 := by
    refine ⟨(hp p hp').1,?_⟩
    exact (Nat.Prime.eq_two_or_odd (hp p hp').1).resolve_left (hp p hp').2
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^6*257 → c ∈ ({3,257} : Finset ℕ) := by
    intro c hc h
    rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h)
      simp [he]
    · have he := (Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 257)).mp h
      simp [he]
  obtain ⟨child,_,uniq,_,_,_,_,_⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hp hK E
  have hu : ∀ q ∈ R, ∀ p ∈ R, ∀ t ∈ R, q ∣ p+1 → q ∣ t+1 → p=t := by
    intro q hq p hp' t ht hqp hqt
    apply uniq q (hp q hq).1 (hp q hq).2 _ p hp' t ht hqp hqt
    have hn := (hR q hq).2.2
    intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl <;> exact hn (by decide)
  have hb : (R.filter (fun p => ¬ 3 ∣ p+1 ∧ ∀ q ∈ R, ¬ q ∣ p+1)).card ≤ B := by
    apply (Finset.card_le_card (t := R.filter (fun p => (p+1).primeFactors ⊆ ({2} : Finset ℕ))) ?_).trans
      (hB a R h8 ha hd hR h257 E h3 h5 h19 h31)
    intro p hp'
    obtain ⟨hr,hnot3,hleaf⟩ := Finset.mem_filter.mp hp'
    apply Finset.mem_filter.mpr
    refine ⟨hr,?_⟩
    intro q hq
    obtain ⟨hqP,hqd,_⟩ := Nat.mem_primeFactors.mp hq
    apply Finset.mem_singleton.mpr
    by_contra hq2
    have hq3 : q ≠ 3 := fun e => hnot3 (e ▸ hqd)
    have hq257 : q ≠ 257 := fun e => h257 p hr (e ▸ hqd)
    have hnot : q ∉ ({3,257} : Finset ℕ) := by simp [hq3,hq257]
    exact hleaf q (child q hqP hq2 hnot p hr hqd) hqd
  have hbc := leaf_bound R B h3 hb
  have hcard := forest_bound R (B+6) L ho hu hbc (hL a R h8 ha hd hR h257 E h3 h5 h19 h31)
  exact hA a R hcard (fun p hp => (ho p hp).2) E

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2_H3_R1
