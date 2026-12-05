import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1
-- Credit: @yuka30240

/-! Choose one simple prime divisor of each successor `p+1` when possible.
Such a divisor can be used only once. Following a path from its smallest
prime, cut it whenever the quotient strictly increases. On a constant
stretch `p ↦ k*p-1`, Fermat's theorem forces a composite term by index
`p-1` from its starting prime `p`. Induction on `k` therefore bounds all
primes on a nonincreasing path with fixed starting prime and quotient.
The product over any such path is at most `(p+1)/(p-1)`.

The gap lemma and the partition argument for multiplier two originate in
@yuka30240's merged reduction of `Erdos1052.erdos_1052.R2.H1.R3.H2`.
The argument below allows arbitrary decreases of the multiplier along a path. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R3

/-- Multiplication by `k` and subtraction of one produces a strictly
increasing sequence from any starting value at least two. -/
private theorem affine_steps (k u : ℕ) (hk : 2 ≤ k) (hu : 2 ≤ u) :
    let c := fun i : ℕ => (fun x : ℕ => k*x-1)^[i] u
    StrictMono c ∧ ∀ i, c (i+1)+1 = k*c i := by
  let c := fun i : ℕ => (fun x : ℕ => k*x-1)^[i] u
  have zero : c 0 = u := rfl
  have next (i : ℕ) : c (i+1) = k*c i-1 := Function.iterate_succ_apply' _ i u
  have large (i : ℕ) : 2 ≤ c i := by
    induction i with
    | zero => exact hu
    | succ i ih => rw [next]; have := Nat.mul_le_mul hk ih; omega
  have step (i : ℕ) : c (i+1)+1 = k*c i := by
    rw [next, Nat.sub_add_cancel (by have := Nat.mul_le_mul hk (large i); omega)]
  have mono : StrictMono c := strictMono_nat_of_lt_succ (fun i => by
    have := Nat.mul_le_mul_right (c i) hk
    have := step i
    have := large i
    omega)
  exact ⟨mono,step⟩

/-- Reduction modulo the first prime forces a composite term by index `p-1`. -/
private theorem run_stop {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hkp : k < p) :
    ¬ ((fun x : ℕ => k*x-1)^[p-1] p).Prime := by
  let c := fun i : ℕ => (fun x : ℕ => k*x-1)^[i] p
  obtain ⟨mono, step⟩ := affine_steps k p hk hp.two_le
  change StrictMono c at mono
  change ∀ i, c (i+1)+1 = k*c i at step
  have start : c 0 = p := rfl
  have : Fact p.Prime := ⟨hp⟩
  have kn : (k : ZMod p) ≠ 0 := fun e =>
    (Nat.not_dvd_of_pos_of_lt (by omega) hkp) ((ZMod.natCast_eq_zero_iff _ _).mp e)
  have k1 : (k : ZMod p) - 1 ≠ 0 := by
    have hn := Nat.not_dvd_of_pos_of_lt (by omega : 0 < k-1) (by omega : k-1 < p)
    simpa only [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] using
      (fun e => hn ((ZMod.natCast_eq_zero_iff (k-1) p).mp e) : ((k-1:ℕ) : ZMod p) ≠ 0)
  have form (i : ℕ) : ((k:ZMod p)-1) * (c i : ZMod p) = 1-(k:ZMod p)^i := by
    induction i with
    | zero => simp [start]
    | succ i ih =>
      have s : (c (i+1):ZMod p) + 1 = k * c i := by
        exact_mod_cast congrArg (fun x : ℕ => (x : ZMod p)) (step i)
      rw [pow_succ]
      linear_combination ((k:ZMod p)-1)*s + (k:ZMod p)*ih
  have eqn := form (p-1)
  rw [ZMod.pow_card_sub_one_eq_one kn, sub_self] at eqn
  have div := (ZMod.natCast_eq_zero_iff (c (p-1)) p).mp ((mul_eq_zero.mp eqn).resolve_left k1)
  have gt : p < c (p-1) := by rw [← start]; exact mono (by have := hp.two_le; omega)
  intro prime
  change (c (p-1)).Prime at prime
  rcases (Nat.dvd_prime prime).mp div with h | h <;> have := hp.two_le <;> omega

/-- A constant initial quotient bounds the last prime explicitly in terms
of the first prime. -/
private theorem constant_prefix (c : ℕ → ℕ) (k j : ℕ) (pk : (c 0).Prime)
    (hk : 2 ≤ k) (small : k < c 0) (pr : ∀ i ≤ j, (c i).Prime)
    (step : ∀ i < j, c (i+1)+1 = k*c i) : c j ≤ k^(c 0)*c 0 := by
  let f := fun x : ℕ => k*x-1
  have agree (i : ℕ) (hi : i ≤ j) : c i = f^[i] (c 0) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← ih (by omega)]
      dsimp [f]
      have := step i (by omega)
      omega
  have short : j < c 0 - 1 := by
    by_contra! late
    exact run_stop pk hk small (agree _ late ▸ pr _ late)
  have size (i : ℕ) (hi : i ≤ j) : c i ≤ k^i*c 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have edge := step i (by omega)
      calc
        c (i+1) ≤ k*c i := by omega
        _ ≤ k*(k^i*c 0) := Nat.mul_le_mul_left k (ih (by omega))
        _ = k^(i+1)*c 0 := by ring
  exact (size j le_rfl).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))

/-- With bounded first prime and bounded initial quotient, a path with
nonincreasing quotients can only visit bounded primes. At the first strict
decrease, apply induction on the quotient to the remaining path. -/
private theorem descending_bound (K U : ℕ) : ∃ D : ℕ, ∀ (c b : ℕ → ℕ) (j : ℕ),
    c 0 ≤ U → b 0 ≤ K → (∀ i ≤ j, (c i).Prime ∧ 2 ≤ b i ∧ b i < c i) →
    (∀ i < j, b (i+1) ≤ b i ∧ c (i+1)+1 = b (i+1)*c i) → c j ≤ D := by
  induction K generalizing U with
  | zero =>
    refine ⟨0, ?_⟩
    intro c b j _ hu data _
    have := (data 0 (Nat.zero_le _)).2.1
    omega
  | succ K ih =>
    let V := (K+1)^U * U
    obtain ⟨D,hD⟩ := ih ((K+1)*V)
    refine ⟨max V D, ?_⟩
    intro c b j hu hb data step
    have top (i : ℕ) (hi : i ≤ j) : b i ≤ K+1 := by
      induction i with
      | zero => exact hb
      | succ i ih => exact ((step i (by omega)).1).trans (ih (by omega))
    have prefix_bound (t : ℕ) (ht : t ≤ j) (same : ∀ i ≤ t, b i = K+1) : c t ≤ V := by
      have initial := data 0 (Nat.zero_le _)
      rw [same 0 (Nat.zero_le _)] at initial
      have prefix_size := constant_prefix c (K+1) t initial.1 initial.2.1 initial.2.2
        (fun i hi => (data i (hi.trans ht)).1)
        (fun i hi => by simpa only [same (i+1) (by omega)] using (step i (by omega)).2)
      exact prefix_size.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hu) hu)
    by_cases ex : ∃ t, t ≤ j ∧ b t ≤ K
    · let t := Nat.find ex
      obtain ⟨tj,lower⟩ := Nat.find_spec ex
      change t ≤ j at tj
      change b t ≤ K at lower
      have before (i : ℕ) (hi : i < t) : b i = K+1 := by
        have h := Nat.find_min ex hi
        have hi' : i ≤ j := by omega
        have := top i hi'
        by_contra ne
        exact h ⟨hi', by omega⟩
      have at_drop : c t ≤ (K+1)*V := by
        by_cases zero : t = 0
        · have uv : U ≤ V := by
            dsimp [V]
            exact Nat.le_mul_of_pos_left _ (by positivity)
          rw [zero]
          exact (hu.trans uv).trans (Nat.le_mul_of_pos_left _ (by omega))
        · let i := t-1
          have ti : t = i+1 := by dsimp [i]; omega
          have cv := prefix_bound i (by omega) (fun s hs => before s (by omega))
          have edge := (step i (by omega)).2
          rw [← ti] at edge
          exact (show c t ≤ b t*c i by omega).trans (Nat.mul_le_mul (top t tj) cv)
      have res := hD (fun i => c (t+i)) (fun i => b (t+i)) (j-t) (by simpa using at_drop) (by simpa using lower)
        (fun i hi => data _ (by omega)) (fun i hi => by
          simpa only [Nat.add_assoc] using step (t+i) (by omega))
      exact (show c j ≤ D by simpa only [Nat.add_sub_of_le tj] using res).trans (le_max_right _ _)
    · have eqs (i : ℕ) (hi : i ≤ j) : b i = K+1 := by
        have := top i hi
        have lo : ¬ b i ≤ K := fun h => ex ⟨i,hi,h⟩
        omega
      exact (prefix_bound j le_rfl eqs).trans (le_max_left _ _)

/-- The reciprocal product above a starting prime is uniformly close to
one when the starting prime is large, even as the quotients vary. -/
private theorem path_product (c : ℕ → ℕ) (j : ℕ) (large : ∀ i ≤ j, 2 ≤ c i)
    (grow : ∀ i < j, 2*c i ≤ c (i+1)+1) :
    ∏ i ∈ Finset.range (j+1), (1+(c i:ℚ)⁻¹) ≤ ((c 0:ℚ)+1)/(c 0-1) := by
  induction j generalizing c with
  | zero =>
    simpa only [zero_add, Finset.prod_range_one, one_div] using
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_le_B (large 0 le_rfl)
  | succ j ih =>
    have tail := ih (fun i => c (i+1)) (fun i hi => large (i+1) (by omega))
      (fun i hi => grow (i+1) (by omega))
    rw [Finset.prod_range_succ']
    have nonneg : 0 ≤ 1+(c 0:ℚ)⁻¹ := by positivity
    calc
      _ ≤ (((c 1:ℚ)+1)/(c 1-1))*(1+(c 0:ℚ)⁻¹) := mul_le_mul_of_nonneg_right tail nonneg
      _ ≤ _ := by simpa only [one_div,mul_comm] using
                    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_step (large 0 (Nat.zero_le _)) (grow 0 (by omega))

/-- The edges with nonincreasing quotient partition the simple primes into
paths. Each smaller prime divides at most one successor, so the paths do
not fork when followed from their least element. -/
private theorem partition_paths (P : Finset ℕ) (b : ℕ → ℕ)
    (primes : ∀ p ∈ P, p.Prime) (labels : ∀ p ∈ P, 2 ≤ b p ∧ b p < p)
    (unique : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p+1 → r ∣ q+1 → p = q) :
    ∃ T : Multiset ℚ,
      T.card ≤ (P.filter (fun q => ¬ ∃ r ∈ P, b q ≤ b r ∧ q+1 = b q*r)).card ∧
      (∀ w ∈ T, ∃ (c d : ℕ → ℕ) (j : ℕ), StrictMono c ∧
        (∀ i ≤ j, (c i).Prime ∧ 2 ≤ d i ∧ d i < c i) ∧
        (∀ i < j, d (i+1) ≤ d i ∧ c (i+1)+1 = d (i+1)*c i) ∧
        w = ∏ i ∈ Finset.range (j+1), (1+(c i:ℚ)⁻¹)) ∧
      T.prod = ∏ q ∈ P, (1+(q:ℚ)⁻¹) := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with h | h
    · subst P
      exact ⟨0, by simp, by simp, by simp⟩
    let p := P.min' h
    have hpP := P.min'_mem h
    let hit (r : ℕ) := ∃ y ∈ P, b y ≤ b r ∧ y+1 = b y*r
    let f (r : ℕ) := if e : r ∈ P ∧ hit r then e.2.choose else r+P.max' h+1
    have chosen {r : ℕ} (e : r ∈ P ∧ hit r) : f r ∈ P ∧ b (f r) ≤ b r ∧ f r+1 = b (f r)*r := by
      simp only [f,dif_pos e]
      exact e.2.choose_spec
    have rise (r : ℕ) : r < f r := by
      by_cases e : r ∈ P ∧ hit r
      · obtain ⟨hy,_,eqn⟩ := chosen e
        have := Nat.mul_le_mul_right r (labels _ hy).1
        have := (primes _ e.1).two_le
        omega
      · simp only [f,dif_neg e]; omega
    have from_edge {r y : ℕ} (hr : r ∈ P) (hy : y ∈ P) (le : b y ≤ b r)
        (eqn : y+1 = b y*r) : y = f r := by
      obtain ⟨hf,_,ef⟩ := chosen (r := r) ⟨hr, y,hy,le,eqn⟩
      exact unique r hr y hy (f r) hf (eqn ▸ dvd_mul_left _ _) (ef ▸ dvd_mul_left _ _)
    have to_edge {r : ℕ} (hr : r ∈ P) (hf : f r ∈ P) : b (f r) ≤ b r ∧ f r+1 = b (f r)*r := by
      by_cases e : r ∈ P ∧ hit r
      · exact (chosen e).2
      · have upper := Finset.le_max' P _ hf
        simp only [f,dif_neg e] at upper
        omega
    let c := fun i : ℕ => f^[i] p
    have zero : c 0 = p := rfl
    have next (i : ℕ) : c (i+1) = f (c i) := Function.iterate_succ_apply' _ i p
    have mono : StrictMono c := strictMono_nat_of_lt_succ (fun i => (next i).symm ▸ rise (c i))
    have ex : ∃ i, c i ∉ P := by
      refine ⟨P.max' h+1, fun hm => ?_⟩
      have growing : P.max' h+1 ≤ c (P.max' h+1) := mono.id_le _
      exact Nat.not_succ_le_self _ (growing.trans (Finset.le_max' P _ hm))
    let m := Nat.find ex
    have stop : c m ∉ P := Nat.find_spec ex
    have hmpos : 0 < m := by
      by_contra! ht
      exact stop (by rw [show m = 0 by omega,zero]; exact hpP)
    let j := m-1
    have hm : m = j+1 := by dsimp [j]; omega
    have inside (i : ℕ) (hi : i < j+1) : c i ∈ P := by
      by_contra outside
      have := Nat.find_min' ex outside
      change m ≤ i at this
      omega
    let C := (Finset.range (j+1)).image c
    have hC : C ⊆ P := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact inside i (Finset.mem_range.mp hi)
    have hpc : p ∈ C := Finset.mem_image.mpr ⟨0, by simp, zero⟩
    let R := P \ C
    have hRP : R ⊂ P := Finset.ssubset_iff_of_subset (show R ⊆ P from Finset.sdiff_subset) |>.mpr
      ⟨p, hpP, fun h => (Finset.mem_sdiff.mp h).2 hpc⟩
    obtain ⟨T,ht,hvalues,hprod⟩ := ih R hRP
      (fun q hq => primes q (Finset.mem_sdiff.mp hq).1)
      (fun q hq => labels q (Finset.mem_sdiff.mp hq).1)
      (fun r hr p hp q hq => unique r (Finset.mem_sdiff.mp hr).1 p (Finset.mem_sdiff.mp hp).1 q (Finset.mem_sdiff.mp hq).1)
    let starts (S : Finset ℕ) := S.filter (fun q => ¬ ∃ r ∈ S, b q ≤ b r ∧ q+1 = b q*r)
    have fresh : p ∈ starts P := by
      refine Finset.mem_filter.mpr ⟨hpP, ?_⟩
      rintro ⟨r,hr,_,eqn⟩
      have lo : p ≤ r := Finset.min'_le P r hr
      have bound := Nat.mul_le_mul (labels p hpP).1 lo
      have := (primes p hpP).two_le
      omega
    have sub : starts R ⊆ (starts P).erase p := by
      intro q hq
      obtain ⟨hqR,hstart⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqP,hqC⟩ := Finset.mem_sdiff.mp hqR
      refine Finset.mem_erase.mpr ⟨fun eqn => hqC (eqn ▸ hpc), Finset.mem_filter.mpr ⟨hqP, ?_⟩⟩
      rintro ⟨r,hrP,hb,edge⟩
      by_cases hrC : r ∈ C
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hrC
        have hi' := Finset.mem_range.mp hi
        have eqn := (from_edge hrP hqP hb edge).trans (next i).symm
        by_cases hnext : i+1 < j+1
        · exact hqC (Finset.mem_image.mpr ⟨i+1, Finset.mem_range.mpr hnext, eqn.symm⟩)
        · exact stop (by rw [show m = i+1 by omega, ← eqn]; exact hqP)
      · exact hstart ⟨r, Finset.mem_sdiff.mpr ⟨hrP,hrC⟩,hb,edge⟩
    let w := ∏ i ∈ Finset.range (j+1), (1+(c i:ℚ)⁻¹)
    refine ⟨w ::ₘ T, ?_, ?_, ?_⟩
    · have hb := Finset.card_le_card sub
      rw [Finset.card_erase_of_mem fresh] at hb
      change T.card ≤ (starts R).card at ht
      change (w ::ₘ T).card ≤ (starts P).card
      rw [Multiset.card_cons]
      have := Finset.card_pos.mpr ⟨p,fresh⟩
      omega
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · refine ⟨c, fun i => b (c i), j,mono, ?_, ?_, rfl⟩
        · intro i hi
          have mem := inside i (by omega)
          exact ⟨primes _ mem,labels _ mem⟩
        · intro i hi
          have tail := inside (i+1) (by omega)
          change b (c (i+1)) ≤ b (c i) ∧ c (i+1)+1 = b (c (i+1))*c i
          rw [next i] at tail ⊢
          exact to_edge (inside i (by omega)) tail
      · exact hvalues x hx
    · have prodC : ∏ q ∈ C, (1+(q:ℚ)⁻¹) = w := by
        rw [Finset.prod_image (fun _ _ _ _ eqn => mono.injective eqn)]
      rw [Multiset.prod_cons,hprod,← prodC,mul_comm]
      exact Finset.prod_sdiff hC

open Filter

/-- Bounded products from a family that is finite above every threshold greater than one
have a uniform gap below any given rational value. -/
private theorem family_gap (V : ℚ → Prop)
    (finiteAbove : ∀ c : ℚ, 1 < c → ∃ W : Finset ℚ, ∀ x, V x → c ≤ x → x ∈ W)
    (k : ℕ) (r : ℚ) :
    ∃ b < r, ∀ T : Multiset ℚ, T.card ≤ k → (∀ x ∈ T, V x ∧ 1 ≤ x) →
      T.prod < r → T.prod ≤ b := by
  classical
  have prod_bounds (T : Multiset ℚ) (c : ℚ) (h : ∀ x ∈ T, 1 ≤ x ∧ x ≤ c) :
      1 ≤ T.prod ∧ T.prod ≤ c^T.card := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have ha := h a (Multiset.mem_cons_self _ _)
      obtain ⟨hl,hu⟩ := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
      rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
      exact ⟨one_le_mul_of_one_le_of_one_le ha.1 hl,
        mul_le_mul ha.2 hu (by linarith) (by linarith [ha.1,ha.2])⟩
  have prod_one (T : Multiset ℚ) (h : ∀ x ∈ T, 1 ≤ x) : 1 ≤ T.prod := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.prod_cons]
      exact one_le_mul_of_one_le_of_one_le (h a (Multiset.mem_cons_self _ _))
        (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)))
  induction k generalizing r with
  | zero =>
    refine ⟨if 1 < r then 1 else r-1, by split <;> linarith, ?_⟩
    intro T h _ hp
    have := Multiset.card_eq_zero.mp (by omega : T.card = 0)
    subst T
    simpa using (show (1:ℚ) ≤ (if 1 < r then 1 else r-1) by simp_all)
  | succ k ih =>
    by_cases hr : 1 < r
    · have hlim : Tendsto (fun m : ℕ => (1 + (m : ℚ)⁻¹)^(k+1)) atTop (nhds (1:ℚ)) := by
        simpa using ((tendsto_const_nhds (x := (1:ℚ))).add
          (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℚ))).pow (k+1)
      obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hr))
      let c := 1 + ((max N 1 : ℕ) : ℚ)⁻¹
      have hc : 1 < c := by
        have : (0:ℚ) < ((max N 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < max N 1)
        dsimp [c]; linarith [inv_pos.mpr this]
      have hcr : c^(k+1) < r := hN _ (le_max_left _ _)
      obtain ⟨W,hW⟩ := finiteAbove c hc
      choose b hb hbound using fun x : ℚ => ih (r/x)
      let bounds := insert (c^(k+1)) ((W.filter (c ≤ ·)).image (fun x => b x * x))
      have hbase : c^(k+1) ∈ bounds := Finset.mem_insert_self _ _
      have hn : bounds.Nonempty := ⟨_,hbase⟩
      refine ⟨bounds.max' hn, ?_, ?_⟩
      · rcases Finset.mem_insert.mp (bounds.max'_mem hn) with he | he
        · rwa [he]
        · obtain ⟨x,hx,he⟩ := Finset.mem_image.mp he
          have hcx := (Finset.mem_filter.mp hx).2
          rw [← he]
          exact (lt_div_iff₀ (by linarith)).mp (hb x)
      · intro T hcard hV hp
        by_cases h : ∃ x ∈ T, c ≤ x
        · obtain ⟨x,hx,hcx⟩ := h
          have hx0 : 0 < x := by linarith
          have ht := Multiset.cons_erase hx
          have he : (T.erase x).prod * x = T.prod := by
            rw [mul_comm, ← Multiset.prod_cons, ht]
          have hlo : (T.erase x).prod < r/x := (lt_div_iff₀ hx0).mpr (he ▸ hp)
          have h' := hbound x (T.erase x) (by rw [Multiset.card_erase_of_mem hx, Nat.pred_eq_sub_one]; omega)
            (fun y hy => hV y (Multiset.mem_of_mem_erase hy)) hlo
          have hmem : b x * x ∈ bounds := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨hW x (hV x hx).1 hcx,hcx⟩))
          exact he ▸ (mul_le_mul_of_nonneg_right h' hx0.le).trans (Finset.le_max' _ _ hmem)
        · have hh := (prod_bounds T c (fun x hx =>
            ⟨(hV x hx).2, le_of_not_ge (fun hcx => h ⟨x,hx,hcx⟩)⟩)).2
          exact (hh.trans (pow_le_pow_right₀ hc.le hcard)).trans (Finset.le_max' _ _ hbase)
    · refine ⟨r-1, by linarith, ?_⟩
      intro T _ hV hp
      have h1 := prod_one T (fun x hx => (hV x hx).2)
      linarith

/-- A path factor can stay above a fixed threshold only for bounded first
prime. The monotone-quotient bound then puts its entire prime set inside a
finite interval. The singleton factor also covers the repeated component. -/
private theorem path_gap (K : ℕ) : ∃ B < (2:ℚ), ∀ T : Multiset ℚ, T.card ≤ K →
    (∀ w ∈ T, (∃ u : ℕ, 2 ≤ u ∧ w = 1+(u:ℚ)⁻¹) ∨
      ∃ (c d : ℕ → ℕ) (j : ℕ), StrictMono c ∧
        (∀ i ≤ j, (c i).Prime ∧ 2 ≤ d i ∧ d i < c i) ∧
        (∀ i < j, d (i+1) ≤ d i ∧ c (i+1)+1 = d (i+1)*c i) ∧
        w = ∏ i ∈ Finset.range (j+1), (1+(c i:ℚ)⁻¹)) →
    T.prod < 2 → T.prod ≤ B := by
  classical
  let V := fun w : ℚ => (∃ u : ℕ, 2 ≤ u ∧ w = 1+(u:ℚ)⁻¹) ∨
      ∃ (c d : ℕ → ℕ) (j : ℕ), StrictMono c ∧
        (∀ i ≤ j, (c i).Prime ∧ 2 ≤ d i ∧ d i < c i) ∧
        (∀ i < j, d (i+1) ≤ d i ∧ c (i+1)+1 = d (i+1)*c i) ∧
        w = ∏ i ∈ Finset.range (j+1), (1+(c i:ℚ)⁻¹)
  have finiteAbove (t : ℚ) (ht : 1 < t) : ∃ W : Finset ℚ, ∀ w, V w → t ≤ w → w ∈ W := by
    obtain ⟨N,hN⟩ := exists_nat_gt (1+2/(t-1))
    obtain ⟨D,hD⟩ := descending_bound N N
    let I := Finset.range (max N D + 1)
    refine ⟨I.powerset.image (fun C : Finset ℕ => ∏ q ∈ C, (1+(q:ℚ)⁻¹)), ?_⟩
    have bottom {u : ℕ} (hu : 2 ≤ u) (ineq : t ≤ ((u:ℚ)+1)/(u-1)) : u < N := by
      have ur : (2:ℚ) ≤ u := by exact_mod_cast hu
      have mul := (le_div_iff₀ (show 0 < (u:ℚ)-1 by linarith)).mp ineq
      have le : (u:ℚ)-1 ≤ 2/(t-1) := (le_div_iff₀ (by linarith)).mpr (by linarith only [mul])
      exact_mod_cast (show (u:ℚ) < N by linarith)
    rintro w (⟨u,hu,rfl⟩ | ⟨c,d,j,mono,data,step,rfl⟩) hw
    · have small := bottom hu (hw.trans (by simpa only [one_div] using
          OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_le_B hu))
      refine Finset.mem_image.mpr ⟨{u}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr ?_), by simp⟩
      exact Finset.mem_range.mpr (by omega)
    · have grow (i : ℕ) (hi : i < j) : 2*c i ≤ c (i+1)+1 :=
        (step i hi).2 ▸ Nat.mul_le_mul_right _ (data (i+1) (by omega)).2.1
      have small := bottom (data 0 (Nat.zero_le _)).1.two_le
        (hw.trans (path_product c j (fun i hi => (data i hi).1.two_le) grow))
      let C := (Finset.range (j+1)).image c
      refine Finset.mem_image.mpr ⟨C, Finset.mem_powerset.mpr ?_, ?_⟩
      · intro x hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
        have ij := Finset.mem_range.mp hi
        have first := (data 0 (Nat.zero_le _)).2.2
        have le := hD c d i small.le (by omega) (fun s hs => data s (by omega))
          (fun s hs => step s (by omega))
        exact Finset.mem_range.mpr (by omega)
      · rw [Finset.prod_image (fun _ _ _ _ eqn => mono.injective eqn)]
  obtain ⟨B,hB,gap⟩ := family_gap V finiteAbove K 2
  refine ⟨B,hB, fun T ht values => gap T ht (fun w hw => ⟨values w hw, ?_⟩)⟩
  rcases values w hw with ⟨u,_,rfl⟩ | ⟨c,d,j,_,_,_,rfl⟩
  · have h : (0:ℚ) ≤ (u:ℚ)⁻¹ := by positivity
    linarith
  · apply Finset.one_le_prod
    intro i _
    have h : (0:ℚ) ≤ (c i:ℚ)⁻¹ := by positivity
    linarith

/-- At most two simple primes are outside the residue class one modulo
three. One can be 3. Two other such primes would both supply 3. -/
private theorem exceptional_primes (P : Finset ℕ) (primes : ∀ p ∈ P, p.Prime)
    (unique : ∀ p ∈ P, ∀ q ∈ P, 3 ∣ p+1 → 3 ∣ q+1 → p = q) :
    (P.filter (fun p => p%3 ≠ 1)).card ≤ 2 := by
  let F := P.filter (fun p => 3 ∣ p+1)
  have one : F.card ≤ 1 := Finset.card_le_one.mpr (by
    intro p hp q hq
    obtain ⟨hpP,dp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqP,dq⟩ := Finset.mem_filter.mp hq
    exact unique p hpP q hqP dp dq)
  have sub : P.filter (fun p => p%3 ≠ 1) ⊆ insert 3 F := by
    intro p hp
    obtain ⟨hpP,hr⟩ := Finset.mem_filter.mp hp
    by_cases hd : 3 ∣ p
    · have eqn := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (primes p hpP)).mp hd
      exact Finset.mem_insert.mpr (Or.inl eqn.symm)
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hpP, by omega⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le 3 F).trans (by omega))

/-- Between two simple primes of residue one modulo three the quotient
is two modulo six. Distinct such quotients differ by at least six. -/
private theorem quotient_mod_six {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : r.Prime)
    (hr2 : r ≠ 2) (p3 : p%3 = 1) (r3 : r%3 = 1) (divides : r ∣ p+1) : (p+1)/r % 6 = 2 := by
  have po := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have ro := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
  have r6 : r%6 = 1 := by omega
  have mul := congrArg (fun m : ℕ => m%6) (Nat.div_mul_cancel divides)
  change ((p+1)/r*r)%6 = (p+1)%6 at mul
  rw [Nat.mul_mod,r6,Nat.mul_one,Nat.mod_mod] at mul
  omega

/-- The starts of the runs are charged to smooth successors, strict increases of
quotient, or the at most two simple primes outside residue one modulo three. -/
private theorem label_count (P S : Finset ℕ) (z : ℕ) (g : ℕ → ℕ)
    (hz : z ≠ 3) (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ z)
    (hs : S = P.filter (fun p => p%3 = 1))
    (closed : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → ∀ p ∈ P, r ∣ p+1 → r ∈ P)
    (unique : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → ∀ p ∈ P, ∀ q ∈ P,
      r ∣ p+1 → r ∣ q+1 → p = q)
    (choose : ∀ p ∈ S, (g p ∈ S ∧ g p ∣ p+1) ∨ (g p = 0 ∧ ∀ r ∈ S, ¬ r ∣ p+1)) :
    ∃ b : ℕ → ℕ, (∀ p ∈ P, 2 ≤ b p ∧ b p < p) ∧
      (P.filter (fun q => ¬ ∃ r ∈ P, b q ≤ b r ∧ q+1 = b q*r)).card ≤
        2 * ((S.filter (fun p => (p+1).primeFactors ⊆ {2,z})).card + 2) +
        (S.filter (fun p => g p ∈ S ∧ g (g p) ∈ S ∧ (g p+1)/g (g p) + 6 ≤ (p+1)/g p)).card + 2 := by
  classical
  let D := P.filter (fun p => p%3 ≠ 1)
  let roots := S.filter (fun p => (p+1).primeFactors ⊆ {2,z})
  let ends := S.filter (fun p => g p ∉ S)
  let above := S.filter (fun p => g p ∈ ends)
  let changes := S.filter (fun p => g p ∈ S ∧ g (g p) ∈ S ∧ (g p+1)/g (g p) + 6 ≤ (p+1)/g p)
  have subS : S ⊆ P := hs ▸ Finset.filter_subset _ _
  have exceptional : D.card ≤ 2 := exceptional_primes P (fun p hp => (primes p hp).1)
    (unique 3 (by decide) (by decide) (Ne.symm hz))
  have outside {p : ℕ} (hp : p ∈ P) (hn : p ∉ S) : p ∈ D :=
    Finset.mem_filter.mpr ⟨hp, fun h => hn (hs ▸ Finset.mem_filter.mpr ⟨hp,h⟩)⟩
  have one_source {r : ℕ} (hr : r ∈ P) :=
    unique r (primes r hr).1 (primes r hr).2.1 (primes r hr).2.2
  have divides {p : ℕ} (hp : p ∈ S) (hgp : g p ∈ S) : g p ∣ p+1 := by
    rcases choose p hp with h | ⟨e,_⟩
    · exact h.2
    · have pr := (primes _ (subS hgp)).1
      rw [e] at pr
      exact (Nat.not_prime_zero pr).elim
  have class_one {p : ℕ} (hp : p ∈ S) : p%3 = 1 := by
    rw [hs] at hp
    exact (Finset.mem_filter.mp hp).2
  have residue {p : ℕ} (hp : p ∈ S) (hg : g p ∈ S) : (p+1)/g p % 6 = 2 :=
    quotient_mod_six (primes p (subS hp)).1 (primes p (subS hp)).2.1
      (primes _ (subS hg)).1 (primes _ (subS hg)).2.1
      (class_one hp) (class_one hg) (divides hp hg)
  let fiber (r : ℕ) := S.filter (fun p => r ∣ p+1)
  have fiber_one (r : ℕ) (hr : r ∈ D) : (fiber r).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    obtain ⟨hpS,dp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqS,dq⟩ := Finset.mem_filter.mp hq
    exact one_source (Finset.mem_filter.mp hr).1 p (subS hpS) q (subS hqS) dp dq
  have end_sub : ends ⊆ roots ∪ D.biUnion fiber := by
    intro p hp
    obtain ⟨hpS,hout⟩ := Finset.mem_filter.mp hp
    by_cases smooth : (p+1).primeFactors ⊆ {2,z}
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpS,smooth⟩)
    · obtain ⟨r, hr, hex⟩ := Finset.not_subset.mp smooth
      have pr := Nat.prime_of_mem_primeFactors hr
      have hd := Nat.dvd_of_mem_primeFactors hr
      have exclusions : r ≠ 2 ∧ r ≠ z := by simpa using hex
      have hrP := closed r pr exclusions.1 exclusions.2 p (subS hpS) hd
      have hrD : r ∈ D := outside hrP (by
        intro hrS
        rcases choose p hpS with ⟨hm,_⟩ | ⟨_,hn⟩
        · exact hout hm
        · exact hn r hrS hd)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r,hrD,Finset.mem_filter.mpr ⟨hpS,hd⟩⟩)
  have nends : ends.card ≤ roots.card + 2 := by
    have hu := Finset.card_biUnion_le_card_mul D fiber 1 fiber_one
    have := (Finset.card_le_card end_sub).trans (Finset.card_union_le _ _)
    omega
  have nabove : above.card ≤ ends.card := by
    apply Finset.card_le_card_of_injOn g (fun p hp => (Finset.mem_filter.mp hp).2)
    intro p hp q hq he
    obtain ⟨hpS,hpE⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqS,hqE⟩ := Finset.mem_filter.mp hq
    have hgp := (Finset.mem_filter.mp hpE).1
    have hgq := (Finset.mem_filter.mp hqE).1
    exact one_source (subS hgp) p (subS hpS) q (subS hqS) (divides hpS hgp) (he ▸ divides hqS hgq)
  let b := fun p => if p ∈ S ∧ g p ∈ S then (p+1)/g p else 2
  have labels (p : ℕ) (hp : p ∈ P) : 2 ≤ b p ∧ b p < p := by
    have pr := primes p hp
    have gt : 2 < p := by have := pr.1.two_le; omega
    dsimp only [b]
    split_ifs with h
    · have gr := primes _ (subS h.2)
      have ge := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le gr.1 gr.2.1 pr.1 pr.2.1
        (divides h.1 h.2)
      refine ⟨(Nat.le_div_iff_mul_le gr.1.pos).mpr ge, (Nat.div_lt_iff_lt_mul gr.1.pos).mpr ?_⟩
      have := Nat.mul_le_mul_left p gr.1.two_le
      omega
    · exact ⟨le_rfl,gt⟩
  let starts := P.filter (fun q => ¬ ∃ r ∈ P, b q ≤ b r ∧ q+1 = b q*r)
  have start_sub : starts ⊆ ((D ∪ ends) ∪ above) ∪ changes := by
    intro p hp
    obtain ⟨hpP,no⟩ := Finset.mem_filter.mp hp
    simp only [Finset.mem_union]
    by_cases hpS : p ∈ S
    · by_cases gS : g p ∈ S
      · by_cases ggS : g (g p) ∈ S
        · right
          refine Finset.mem_filter.mpr ⟨hpS,gS,ggS,?_⟩
          have near := residue hpS gS
          have far := residue gS ggS
          by_contra! small
          have le : (p+1)/g p ≤ (g p+1)/g (g p) := by omega
          refine no ⟨g p, subS gS, ?_, ?_⟩
          · simpa only [b, if_pos (And.intro hpS gS), if_pos (And.intro gS ggS)] using le
          · simpa only [b, if_pos (And.intro hpS gS)] using (Nat.div_mul_cancel (divides hpS gS)).symm
        · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hpS,Finset.mem_filter.mpr ⟨gS,ggS⟩⟩))
      · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hpS,gS⟩)))
    · exact Or.inl (Or.inl (Or.inl (outside hpP hpS)))
  refine ⟨b,labels,?_⟩
  change starts.card ≤ 2*(roots.card+2) + changes.card + 2
  have h1 := (Finset.card_le_card start_sub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le (D ∪ ends) above
  have h3 := Finset.card_union_le D ends
  omega

/-- The odd part of the abundance product is strictly below two. Once a
bounded number of paths leaves a uniform gap, the factor `1+1/2^a` gives
a uniform bound on `a`. -/
private theorem exponent_from_paths (K : ℕ) : ∃ A : ℕ, ∀ (P : Finset ℕ) (a v : ℕ) (b : ℕ → ℕ),
    2 ≤ v → (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 ≤ b p ∧ b p < p) →
    (∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p+1 → r ∣ q+1 → p = q) →
    (P.filter (fun q => ¬ ∃ r ∈ P, b q ≤ b r ∧ q+1 = b q*r)).card ≤ K →
    (2^a+1)*(1+v)*(∏ p ∈ P, (p+1)) = 2^(a+1)*v*(∏ p ∈ P, p) → a ≤ A := by
  classical
  obtain ⟨B,hB,gap⟩ := path_gap (K+1)
  obtain ⟨A,hA⟩ := exists_nat_gt (B/(2-B))
  refine ⟨A, ?_⟩
  intro P a v b hv pr labels unique count balance
  obtain ⟨T,ht,values,prod⟩ := partition_paths P b pr labels unique
  let W := (1+(v:ℚ)⁻¹) ::ₘ T
  have vr : (0:ℚ) < v := by exact_mod_cast (show 0 < v by omega)
  have all_values : ∀ w ∈ W, (∃ u : ℕ, 2 ≤ u ∧ w = 1+(u:ℚ)⁻¹) ∨
      ∃ (c d : ℕ → ℕ) (j : ℕ), StrictMono c ∧
        (∀ i ≤ j, (c i).Prime ∧ 2 ≤ d i ∧ d i < c i) ∧
        (∀ i < j, d (i+1) ≤ d i ∧ c (i+1)+1 = d (i+1)*c i) ∧
        w = ∏ i ∈ Finset.range (j+1), (1+(c i:ℚ)⁻¹) := by
    intro w hw
    rcases Multiset.mem_cons.mp hw with rfl | hw
    · exact Or.inl ⟨v,hv,rfl⟩
    · exact Or.inr (values w hw)
  have wc : W.card ≤ K+1 := by
    simpa only [W, Multiset.card_cons] using Nat.add_le_add_right (ht.trans count) 1
  let N := ∏ p ∈ P, (p:ℚ)
  have pos (p : ℕ) (hp : p ∈ P) : (0:ℚ) < p := by exact_mod_cast (pr p hp).pos
  have np : 0 < N := Finset.prod_pos pos
  have rat : (∏ p ∈ P, (1+(p:ℚ)⁻¹)) * N = ∏ p ∈ P, ((p:ℚ)+1) := by
    rw [show N = ∏ p ∈ P, (p:ℚ) from rfl, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => by field_simp [(pos p hp).ne'])
  have eqn : ((2:ℚ)^a+1)*(1+v)*(∏ p ∈ P, ((p:ℚ)+1)) = (2:ℚ)^(a+1)*v*N := by
    dsimp only [N]
    have lifted := congrArg (fun m : ℕ => (m : ℚ)) balance
    push_cast at lifted
    exact lifted
  rw [← rat,pow_succ] at eqn
  have canceled : ((2:ℚ)^a+1)*(1+v)*(∏ p ∈ P, (1+(p:ℚ)⁻¹)) = (2:ℚ)^a*2*v := by
    apply mul_right_cancel₀ np.ne'
    linear_combination eqn
  have clear_core : (1+(v:ℚ)⁻¹)*(v:ℚ) = 1+v := by
    field_simp [vr.ne']
    ring
  have weighted : W.prod * ((2:ℚ)^a+1) = 2*(2:ℚ)^a := by
    change ((1+(v:ℚ)⁻¹) ::ₘ T).prod * _ = _
    rw [Multiset.prod_cons,prod]
    apply mul_right_cancel₀ vr.ne'
    calc
      _ = ((2:ℚ)^a+1)*((1+(v:ℚ)⁻¹)*v)*(∏ p ∈ P, (1+(p:ℚ)⁻¹)) := by ring
      _ = _ := by rw [clear_core,canceled]; ring
  have denom : 0 < (2:ℚ)^a+1 := by positivity
  have ratio : W.prod = 2*(2:ℚ)^a / ((2:ℚ)^a+1) := (eq_div_iff denom.ne').mpr weighted
  have lt : W.prod < 2 := by rw [ratio, div_lt_iff₀ denom]; linarith
  have upper := gap W wc all_values lt
  rw [ratio, div_le_iff₀ denom] at upper
  have powBound : (2:ℚ)^a ≤ B/(2-B) := (le_div_iff₀ (by linarith)).mpr (by linarith only [upper])
  have small : (2:ℕ)^a < A := by exact_mod_cast powBound.trans_lt hA
  exact (Nat.lt_two_pow_self (n := a)).le.trans small.le

/-- Count the simple primes `p ≡ 1 (mod 3)` for which all prime divisors of
`p+1` are either 2 or the repeated prime `z`. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({7, 11, 17, 19, 31} : Finset ℕ),
    let a := padicValNat 2 n
    let e := n.factorization z
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z) →
    (z%3 = 2 → Odd e → e%6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2*d) ≠ d) →
    a%6 ≠ 3 → (z ≠ 11 → a%10 ≠ 5) → (z ≠ 11 → z ≠ 43 → a%14 ≠ 7) →
    (z%3 = 1 → a%6 ≠ 5) → a%20 ≠ 10 → (z ≠ 29 → a%28 ≠ 14) →
    (z ≠ 17 → a%8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → a%16 ≠ 8) →
    (z ≠ 743 → a%4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      a % 2^(r+1) ≠ 2^r) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1+z^e → q%3 = 1) → 31 < a →
    let S := ((n.primeFactors.erase 2).erase z).filter (fun p => p%3 = 1)
    (S.filter (fun p => (p+1).primeFactors ⊆ {2,z})).card ≤ L

/-- Given a bound on the smooth successors, choose a simple prime divisor
of residue one at each successor where possible. Bound the number of
successive choices for which the quotient strictly increases when read
from the smaller prime toward the larger one. Each increase is at least
six since both quotients are two modulo six. -/
def H2 : Prop :=
  ∀ L : ℕ, ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({7, 11, 17, 19, 31} : Finset ℕ),
    let a := padicValNat 2 n
    let e := n.factorization z
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z) →
    (z%3 = 2 → Odd e → e%6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2*d) ≠ d) →
    a%6 ≠ 3 → (z ≠ 11 → a%10 ≠ 5) → (z ≠ 11 → z ≠ 43 → a%14 ≠ 7) →
    (z%3 = 1 → a%6 ≠ 5) → a%20 ≠ 10 → (z ≠ 29 → a%28 ≠ 14) →
    (z ≠ 17 → a%8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → a%16 ≠ 8) →
    (z ≠ 743 → a%4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      a % 2^(r+1) ≠ 2^r) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1+z^e → q%3 = 1) → 31 < a →
    let S := ((n.primeFactors.erase 2).erase z).filter (fun p => p%3 = 1)
    (S.filter (fun p => (p+1).primeFactors ⊆ {2,z})).card ≤ L →
    ∃ g : ℕ → ℕ,
      (∀ p ∈ S, (g p ∈ S ∧ g p ∣ p+1) ∨ (g p = 0 ∧ ∀ r ∈ S, ¬ r ∣ p+1)) ∧
      (S.filter (fun p => g p ∈ S ∧ g (g p) ∈ S ∧ (g p+1)/g (g p) + 6 ≤ (p+1)/g p)).card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1.H1 := by
  classical
  rintro ⟨L,roots⟩ turns
  obtain ⟨M,choose⟩ := turns L
  obtain ⟨A,bound⟩ := exponent_from_paths (2*(L+2)+M+2)
  refine ⟨max 31 A, ?_⟩
  intro n hn z hzset repeated he h7 h6 h10 h14 h35 h20 h28 h8 h16 h4096 hhi good
  by_cases small : padicValNat 2 n ≤ 31
  · exact small.trans (le_max_left _ _)
  have large := Nat.lt_of_not_ge small
  let P := (n.primeFactors.erase 2).erase z
  let S := P.filter (fun p => p%3 = 1)
  have low := roots n hn z hzset repeated he h7 h6 h10 h14 h35 h20 h28 h8 h16 h4096 hhi good large
  obtain ⟨g,edges,switches⟩ := choose n hn z hzset repeated he h7 h6 h10 h14 h35 h20 h28 h8 h16 h4096 hhi good large low
  have hz := ((repeated z).mpr rfl).1
  have hz2 := ((repeated z).mpr rfl).2.1
  have hz3 : z ≠ 3 := by rintro rfl; norm_num at hzset
  obtain ⟨zd,simple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn.2.ne' repeated
  have zm := Nat.mem_primeFactors.mpr ⟨hz,zd,hn.2.ne'⟩
  obtain ⟨pr,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn zm hz2 simple
  simp only [Finset.mem_singleton, Finset.filter_ne', Nat.factorization_def n Nat.prime_two] at pr bal
  have primes (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 ∧ p ≠ z :=
    ⟨(pr p hp).1, (pr p hp).2, Finset.ne_of_mem_erase hp⟩
  have core := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (e := n.factorization z) hz
  obtain ⟨closed,_,unique,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts pr core bal
  obtain ⟨b,labels,count⟩ := label_count P S z g hz3 primes rfl
    (fun r hr h2 hne => closed r hr h2 (by simpa using hne))
    (fun r hr h2 hne => unique r hr h2 (by simpa using hne)) edges
  change (S.filter (fun p => (p+1).primeFactors ⊆ {2,z})).card ≤ L at low
  change (S.filter (fun p => g p ∈ S ∧ g (g p) ∈ S ∧ (g p+1)/g (g p) + 6 ≤ (p+1)/g p)).card ≤ M at switches
  have positive := hz.factorization_pos_of_dvd hn.2.ne' zd
  have power : 2 ≤ z^n.factorization z := hz.two_le.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right hz.pos (show 1 ≤ n.factorization z from positive))
  exact (bound P (padicValNat 2 n) (z^n.factorization z) b power (fun p hp => (pr p hp).1)
    labels (fun r hr => unique r (primes r hr).1 (primes r hr).2.1 (by simpa using (primes r hr).2.2))
    (by omega) bal).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R3
