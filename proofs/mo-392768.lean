import OMAStatements.S_mo_392768

namespace Proof_S_mo_392768

open Finset Filter
open scoped BigOperators Topology

noncomputable def avg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card α : ℝ)

lemma avg_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp [avg, sum_add_distrib, add_div]

lemma avg_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp [avg, sum_sub_distrib, sub_div]

lemma avg_scale {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    avg (fun x => c * f x) = c * avg f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

lemma avg_le {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

lemma avg_prod {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (f : ι → α → ℝ) :
    avg (fun x : ι → α => ∏ i, f i (x i)) = ∏ i, avg (f i) := by
  classical
  unfold avg
  rw [Fintype.card_fun, Nat.cast_pow, prod_div_distrib]
  simp only [prod_const, card_univ]
  congr 1
  simpa using (Finset.sum_prod_piFinset (univ : Finset α) f)

abbrev Mat (n : ℕ) := Fin n → Fin n → Bool

def entry (x : Bool) : ℝ := if x then 2 else 0

def tilt (t : ℝ) (x : Bool) : ℝ := if x then 1 + t else 1 - t

noncomputable def term {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Mat n) : ℝ :=
  ∏ i, entry (M i (σ i))

noncomputable def scaled (n : ℕ) (M : Mat n) : ℝ :=
  avg (fun σ : Equiv.Perm (Fin n) => term σ M)

noncomputable def proxy (n : ℕ) (M : Mat n) : ℝ :=
  ∏ i, ∏ j, tilt (1 / (n : ℝ)) (M i j)

lemma scaled_eq (n : ℕ) (M : Mat n) :
    scaled n M = (2 : ℝ)^n * (OMA.S_mo_392768.perm n M : ℝ) / n.factorial := by
  unfold scaled avg OMA.S_mo_392768.perm
  simp only [Fintype.card_perm, Fintype.card_fin, Nat.cast_sum, Nat.cast_prod, mul_sum]
  congr 1
  apply sum_congr rfl
  intro σ _
  have h : (∏ _ : Fin n, (2 : ℝ)) = 2 ^ n := by simp
  rw [term, ← h, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases M i (σ i) <;> norm_num [entry]

lemma perm_le_factorial (n : ℕ) (M : Mat n) : OMA.S_mo_392768.perm n M ≤ n.factorial := by
  unfold OMA.S_mo_392768.perm
  have h : (∑ _ : Equiv.Perm (Fin n), (1 : ℕ)) = n.factorial := by
    simp [Fintype.card_perm]
  rw [← h]
  apply sum_le_sum
  intro σ _
  simp only [Fintype.prod_boole]
  split <;> omega

lemma avg_entry_pair {n : ℕ} (u v : Fin n) :
    avg (fun r : Fin n → Bool => entry (r u) * entry (r v)) =
      if u = v then 2 else 1 := by
  classical
  let f (j : Fin n) (x : Bool) : ℝ :=
    (if j = u then entry x else 1) * (if j = v then entry x else 1)
  have hf (r : Fin n → Bool) : (∏ j, f j (r j)) = entry (r u) * entry (r v) := by
    simp only [f, prod_mul_distrib, prod_ite_eq', mem_univ, if_true]
  rw [show (fun r : Fin n → Bool => entry (r u) * entry (r v)) =
    (fun r => ∏ j, f j (r j)) from funext fun r => (hf r).symm, avg_prod f]
  by_cases h : u = v
  · subst v
    have hg (j : Fin n) : avg (f j) = if j = u then 2 else 1 := by
      by_cases hj : j = u <;> simp [avg, f, hj, entry]
    simp [hg]
  · have hg (j : Fin n) : avg (f j) = 1 := by
      by_cases h₁ : j = u <;> by_cases h₂ : j = v <;>
        simp_all [avg, f, entry]
    simp [hg, h]

lemma avg_entry_tilt {n : ℕ} (u : Fin n) (t : ℝ) :
    avg (fun r : Fin n → Bool => entry (r u) * ∏ j, tilt t (r j)) = 1 + t := by
  classical
  let f (j : Fin n) (x : Bool) : ℝ := (if j = u then entry x else 1) * tilt t x
  have hf (r : Fin n → Bool) : (∏ j, f j (r j)) = entry (r u) * ∏ j, tilt t (r j) := by
    simp only [f, prod_mul_distrib, prod_ite_eq', mem_univ, if_true]
  have hg (j : Fin n) : avg (f j) = if j = u then 1 + t else 1 := by
    by_cases hj : j = u <;> simp [avg, f, hj, entry, tilt]
  rw [show (fun r : Fin n → Bool => entry (r u) * ∏ j, tilt t (r j)) =
    (fun r => ∏ j, f j (r j)) from funext fun r => (hf r).symm, avg_prod f]
  simp_rw [hg]
  simp

lemma avg_tilt_sq (t : ℝ) : avg (fun x : Bool => tilt t x * tilt t x) = 1 + t^2 := by
  simp [avg, tilt]
  ring

/- A shared entry contributes a factor of two to the joint moment. -/
lemma avg_term_pair {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    avg (fun M => term σ M * term τ M) =
      (2 : ℝ)^((univ.filter fun i => σ i = τ i).card) := by
  classical
  simp only [term, ← prod_mul_distrib]
  rw [avg_prod (fun (i : Fin n) (r : Fin n → Bool) => entry (r (σ i)) * entry (r (τ i)))]
  simp_rw [avg_entry_pair]
  simp only [Finset.prod_ite, prod_const, one_pow, mul_one]

lemma avg_term_proxy {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    avg (fun M => term σ M * proxy n M) = (1 + 1 / (n : ℝ))^n := by
  simp only [term, proxy, ← prod_mul_distrib]
  rw [avg_prod (fun (i : Fin n) (r : Fin n → Bool) => entry (r (σ i)) * ∏ j, tilt (1 / (n : ℝ)) (r j))]
  simp [avg_entry_tilt]

lemma avg_proxy_sq (n : ℕ) :
    avg (fun M => proxy n M ^ 2) = (1 + 1 / ((n*n : ℕ) : ℝ))^(n*n) := by
  simp only [pow_two, proxy, ← prod_mul_distrib]
  let f (_j : Fin n) (x : Bool) := tilt (1 / (n : ℝ)) x * tilt (1 / (n : ℝ)) x
  change (avg fun M : Mat n => ∏ i, ∏ j, f j (M i j)) = _
  rw [avg_prod (fun (_i : Fin n) (r : Fin n → Bool) => ∏ j, f j (r j))]
  simp_rw [avg_prod f]
  simp [f, avg_tilt_sq, ← pow_mul, pow_two]

lemma card_fixing {n : ℕ} (s : Finset (Fin n)) :
    (univ.filter fun τ : Equiv.Perm (Fin n) => ∀ i ∈ s, τ i = i).card =
      (n - s.card).factorial := by
  classical
  let p (i : Fin n) := i ∉ s
  have preserve (τ : Equiv.Perm (Fin n)) (h : ∀ i ∈ s, τ i = i) :
      ∀ i, p (τ i) ↔ p i := by
    intro i
    have h' : τ i ∈ s ↔ i ∈ s := by
      constructor
      · intro hi
        have he : τ (τ i) = τ i := h _ hi
        exact τ.injective he ▸ hi
      · intro hi
        rwa [h _ hi]
    exact not_congr h'
  let e : {τ : Equiv.Perm (Fin n) // ∀ i ∈ s, τ i = i} ≃ Equiv.Perm (Subtype p) :=
    { toFun := fun τ => τ.val.subtypePerm (preserve τ.val τ.property)
      invFun := fun τ => ⟨Equiv.Perm.ofSubtype τ, fun i hi =>
        Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simpa [p] using hi)⟩
      left_inv := by
        intro τ
        apply Subtype.ext
        exact Equiv.Perm.ofSubtype_subtypePerm _ (fun i hi => fun hs => hi (τ.property i hs))
      right_inv := by
        intro τ
        apply Equiv.ext
        intro i
        apply Subtype.ext
        exact Equiv.Perm.ofSubtype_apply_of_mem τ i.property }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_perm]
  congr 1
  simp [p, Fintype.card_subtype_compl]

/- Count subsets of agreement positions by first choosing the positions to fix. -/
lemma sum_fixed (n : ℕ) :
    ∑ τ : Equiv.Perm (Fin n), (2 : ℝ)^((univ.filter fun i => τ i = i).card) =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (n-k).factorial := by
  classical
  let T (τ : Equiv.Perm (Fin n)) := univ.filter fun i => τ i = i
  have h (τ : Equiv.Perm (Fin n)) :
      (2 : ℝ)^(T τ).card = ∑ s ∈ (univ : Finset (Fin n)).powerset,
        if ∀ i ∈ s, τ i = i then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    have he : ((univ : Finset (Fin n)).powerset.filter fun s => ∀ i ∈ s, τ i = i) =
        (T τ).powerset := by
      ext s
      simp [T, Finset.subset_iff]
    rw [he, card_powerset, Nat.cast_pow]
    norm_num
  calc
    _ = ∑ τ : Equiv.Perm (Fin n), ∑ s ∈ (univ : Finset (Fin n)).powerset,
        if ∀ i ∈ s, τ i = i then (1 : ℝ) else 0 := sum_congr rfl (fun τ _ => h τ)
    _ = _ := ?_
  rw [sum_comm]
  have hs (s : Finset (Fin n)) :
      (∑ τ : Equiv.Perm (Fin n), if ∀ i ∈ s, τ i = i then (1 : ℝ) else 0) =
        (n-s.card).factorial := by
    rw [← sum_filter]
    simp [card_fixing]
  calc
    _ = ∑ s ∈ (univ : Finset (Fin n)).powerset, ((n-s.card).factorial : ℝ) :=
      sum_congr rfl (fun s _ => hs s)
    _ = _ := by
      rw [Finset.sum_powerset]
      simp only [card_univ, Fintype.card_fin]
      apply sum_congr rfl
      intro k _
      rw [Finset.sum_powersetCard k univ (fun i => ((n-i).factorial : ℝ))]
      simp [nsmul_eq_mul]

lemma sum_agreement (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ∑ τ : Equiv.Perm (Fin n), (2 : ℝ)^((univ.filter fun i => σ i = τ i).card) =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (n-k).factorial := by
  classical
  rw [← sum_fixed]
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := Equiv.mulLeft σ⁻¹
  refine Fintype.sum_equiv e _ _ (fun τ => ?_)
  congr 2
  ext i
  simp only [mem_filter, mem_univ, true_and]
  change σ i = τ i ↔ σ.symm (τ i) = i
  rw [Equiv.symm_apply_eq]
  exact eq_comm

lemma avg_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  simp only [avg, ← sum_div, div_div]
  rw [sum_comm, mul_comm]

lemma avg_scaled_sq (n : ℕ) :
    avg (fun M => scaled n M ^ 2) = ∑ k ∈ range (n + 1), (1 : ℝ) / k.factorial := by
  classical
  have hc : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = n.factorial := by
    simp [Fintype.card_perm]
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h (M : Mat n) :
      scaled n M ^ 2 = avg (fun σ => avg (fun τ => term σ M * term τ M)) := by
    simp_rw [avg_scale]
    change scaled n M ^ 2 = avg (fun σ => term σ M * scaled n M)
    simp_rw [mul_comm (term _ M) (scaled n M), avg_scale]
    rw [pow_two]
    rfl
  simp_rw [h]
  rw [avg_comm]
  have hw (σ : Equiv.Perm (Fin n)) :
      (avg fun M => avg (fun τ => term σ M * term τ M)) =
        avg (fun τ : Equiv.Perm (Fin n) => (2 : ℝ)^((univ.filter fun i => σ i = τ i).card)) := by
    rw [avg_comm]
    simp_rw [avg_term_pair]
  simp_rw [hw]
  have h' (σ : Equiv.Perm (Fin n)) :
      avg (fun τ : Equiv.Perm (Fin n) => (2 : ℝ)^((univ.filter fun i => σ i = τ i).card)) =
        ∑ k ∈ range (n + 1), (1 : ℝ) / k.factorial := by
    rw [avg, hc, sum_agreement, sum_div]
    apply sum_congr rfl
    intro k hk
    have hf : (n.choose k : ℝ) * k.factorial * (n-k).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (mem_range.mp hk))
    apply (div_eq_div_iff hn (by exact_mod_cast k.factorial_ne_zero)).2
    linarith only [show (n.choose k : ℝ) * (n-k).factorial * k.factorial = n.factorial by
      rw [mul_right_comm, hf]]
  simp_rw [h']
  simp only [avg, sum_const, card_univ, nsmul_eq_mul, hc, mul_comm (n.factorial : ℝ),
    mul_div_cancel_right₀ _ hn]

lemma avg_scaled_proxy (n : ℕ) :
    avg (fun M => scaled n M * proxy n M) = (1 + 1 / (n : ℝ))^n := by
  have hp : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    simp [Fintype.card_perm, Nat.factorial_ne_zero]
  calc
    avg (fun M => scaled n M * proxy n M) =
        avg (fun M => avg (fun σ => proxy n M * term σ M)) := by
      simp_rw [avg_scale, scaled, mul_comm]
    _ = _ := by
      rw [avg_comm]
      simp_rw [mul_comm (proxy n _), avg_term_proxy]
      simp only [avg, sum_const, card_univ, nsmul_eq_mul, mul_comm (Fintype.card _ : ℝ),
        mul_div_cancel_right₀ _ hp]

/- The three second moments converge to the same exponential series. -/
lemma error_tendsto : Tendsto (fun n => avg (fun M => (scaled n M - proxy n M)^2))
    atTop (𝓝 0) := by
  have hh := NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  rw [← Real.exp_eq_exp_ℝ] at hh
  simp only [one_pow] at hh
  have h₁ : Tendsto (fun n => ∑ k ∈ range (n+1), (1 : ℝ) / k.factorial)
      atTop (𝓝 (Real.exp 1)) :=
    hh.tendsto_sum_nat.comp (tendsto_atTop_mono (fun n : ℕ => Nat.le_succ n) tendsto_id)
  have h₂ := Real.tendsto_one_add_div_pow_exp 1
  have h₃ : Tendsto (fun n : ℕ => n*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_self n) tendsto_id
  have he (n : ℕ) : avg (fun M => (scaled n M - proxy n M)^2) =
      (∑ k ∈ range (n+1), (1 : ℝ) / k.factorial) +
        (1 + 1 / ((n*n : ℕ) : ℝ))^(n*n) - 2*(1 + 1/(n : ℝ))^n := by
    simp_rw [sub_sq, avg_add, avg_sub, mul_assoc, avg_scale, avg_scaled_sq,
      avg_proxy_sq, avg_scaled_proxy]
    ring
  simp_rw [he]
  have ht := (h₁.add (h₂.comp h₃)).sub (h₂.const_mul 2)
  rw [show Real.exp 1 + Real.exp 1 - 2 * Real.exp 1 = 0 by ring] at ht
  exact ht

def ones {n : ℕ} (M : Mat n) : Finset (Fin n × Fin n) :=
  univ.filter fun e => M e.1 e.2

def matOf {n : ℕ} (s : Finset (Fin n × Fin n)) : Mat n :=
  fun i j => decide ((i,j) ∈ s)

lemma ones_matOf {n : ℕ} (s : Finset (Fin n × Fin n)) : ones (matOf s) = s := by
  ext e
  simp [ones, matOf]

lemma matOf_ones {n : ℕ} (M : Mat n) : matOf (ones M) = M := by
  funext i j
  cases h : M i j <;> simp [matOf, ones, h]

noncomputable def indicator {α : Type*} (P : α → Prop) (x : α) : ℝ :=
  open Classical in
  if P x then 1 else 0

noncomputable def mass {α : Type*} [Fintype α] (P : α → Prop) : ℝ :=
  avg (indicator P)

open Classical in
lemma mass_eq_card {α : Type*} [Fintype α] (P : α → Prop) :
    mass P = ((univ.filter P).card : ℝ) / Fintype.card α := by
  unfold mass avg indicator
  rw [Finset.sum_boole]

lemma card_mat (n : ℕ) : Fintype.card (Mat n) = 2^(n*n) := by
  simp [← pow_mul]

noncomputable def binMass (N k : ℕ) : ℝ := (N.choose k : ℝ) / (2 : ℝ)^N

lemma mass_ones (n k : ℕ) :
    mass (fun M : Mat n => (ones M).card = k) = binMass (n*n) k := by
  classical
  rw [mass_eq_card, card_mat, Nat.cast_pow, Nat.cast_ofNat, binMass]
  congr 2
  rw [← show ((univ : Finset (Fin n × Fin n)).card) = n*n by simp, ← card_powersetCard]
  apply card_bij' (fun M _ => ones M) (fun s _ => matOf s)
  · intro M hM
    simpa using hM
  · intro s hs
    simpa [ones_matOf] using hs
  · intro M _
    exact matOf_ones M
  · intro s _
    exact ones_matOf s

noncomputable def q (n : ℕ) : ℝ := (1 + 1/(n : ℝ)) / (1 - 1/(n : ℝ))

noncomputable def center (n : ℕ) : ℝ :=
  (1 + 1/(n : ℝ))^(n*n/2) * (1 - 1/(n : ℝ))^(n*n - n*n/2)

lemma proxy_eq {n : ℕ} (M : Mat n) :
    proxy n M = (1 + 1/(n : ℝ))^(ones M).card *
      (1 - 1/(n : ℝ))^(n*n - (ones M).card) := by
  classical
  rw [proxy, ← Finset.prod_product']
  simp only [univ_product_univ, tilt, Finset.prod_ite, prod_const]
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n × Fin n)))
    (fun e => M e.1 e.2 = true)
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at h
  simp only [ones]
  rw [show (univ.filter fun e : Fin n × Fin n => ¬M e.1 e.2 = true).card =
    n*n-(ones M).card by unfold ones; omega]
  rfl

lemma proxy_center {n j : ℕ} (hn : 2 ≤ n) (hj : n*n/2+j ≤ n*n)
    (M : Mat n) (hM : (ones M).card = n*n/2+j) :
    proxy n M = center n * q n ^ j := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have h0 : (1 - 1/(n : ℝ)) ≠ 0 := by
    have : 1/(n : ℝ) < 1 := (div_lt_iff₀ (by positivity)).2 (by simpa using hn')
    linarith
  rw [proxy_eq, hM, center, q, div_pow, pow_add]
  rw [← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero j h0)).2
  let B : ℝ := 1-1/(n : ℝ)
  rw [mul_assoc (_ ^ (n*n/2) * _ ^ j), ← pow_add (a := B),
    show n*n-(n*n/2+j)+j = n*n-n*n/2 by omega]
  ring

noncomputable def centralMass (m : ℕ) : ℝ := (Nat.centralBinom m : ℝ) / (4 : ℝ)^m

lemma centralMass_sq (m : ℕ) : 1 ≤ (4 * (m : ℝ) + 1) * centralMass m ^ 2 := by
  induction m with
  | zero => norm_num [centralMass]
  | succ m ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    have he : ((m : ℝ) + 1) * Nat.centralBinom (m+1) =
        2 * (2 * (m : ℝ) + 1) * Nat.centralBinom m := by exact_mod_cast h
    have hr : centralMass (m+1) * (2*(m : ℝ)+2) =
        centralMass m * (2*(m : ℝ)+1) := by
      unfold centralMass
      rw [pow_succ]
      field_simp
      nlinarith only [he]
    have hs : centralMass (m+1)^2 * (2*(m : ℝ)+2)^2 =
        centralMass m^2 * (2*(m : ℝ)+1)^2 := by
      rw [← mul_pow, hr, mul_pow]
    have hd : 0 < (2*(m : ℝ)+2)^2 := by positivity
    apply le_of_mul_le_mul_right _ hd
    push_cast
    calc
      1 * (2*(m : ℝ)+2)^2 ≤
          ((4*(m : ℝ)+1)*centralMass m^2) * (2*(m : ℝ)+2)^2 :=
        mul_le_mul_of_nonneg_right ih hd.le
      _ ≤ (4*((m : ℝ)+1)+1) * (centralMass m^2 * (2*(m : ℝ)+1)^2) := by
        have hh : (4*(m : ℝ)+1) * (2*(m : ℝ)+2)^2 ≤
            (4*((m : ℝ)+1)+1)*(2*(m : ℝ)+1)^2 := by ring_nf; norm_num
        calc
          _ = ((4*(m : ℝ)+1)*(2*(m : ℝ)+2)^2) * centralMass m^2 := by ring
          _ ≤ ((4*((m : ℝ)+1)+1)*(2*(m : ℝ)+1)^2) * centralMass m^2 :=
            mul_le_mul_of_nonneg_right hh (sq_nonneg _)
          _ = _ := by ring
      _ = (4*((m : ℝ)+1)+1) * centralMass (m+1)^2 * (2*(m : ℝ)+2)^2 := by
        rw [← hs, mul_assoc]

lemma binMass_center (n : ℕ) :
    1 / (4*(n : ℝ)+2) ≤ binMass (n*n) (n*n/2) := by
  let m := n*n/2
  have hN : 2*m ≤ n*n := by dsimp [m]; omega
  have hN' : n*n ≤ 2*m+1 := by dsimp [m]; omega
  have hM : (4*(m : ℝ)+1) ≤ (2*(n : ℝ)+1)^2 := by
    have hh : (2 : ℝ) * (m : ℝ) ≤ (n : ℝ)*(n : ℝ) := by exact_mod_cast hN
    nlinarith
  have hp : 0 ≤ centralMass m := by unfold centralMass; positivity
  have hc := centralMass_sq m
  have hl : 1/(2*(n : ℝ)+1) ≤ centralMass m := by
    apply (div_le_iff₀ (by positivity)).2
    have h₁ : 1 ≤ (centralMass m * (2*(n : ℝ)+1))^2 := by
      rw [mul_pow, mul_comm]
      exact hc.trans (mul_le_mul_of_nonneg_right hM (sq_nonneg _))
    nlinarith only [h₁, mul_nonneg hp (show 0 ≤ 2*(n : ℝ)+1 by positivity),
      sq_nonneg (centralMass m * (2*(n : ℝ)+1) - 1)]
  change 1 / (4*(n : ℝ)+2) ≤ binMass (n*n) m
  calc
    1 / (4*(n : ℝ)+2) = (1/(2*(n : ℝ)+1))/2 := by field_simp; ring
    _ ≤ centralMass m / 2 := by gcongr
    _ = ((2*m).choose m : ℝ) / (2 : ℝ)^(2*m+1) := by
      rw [centralMass, Nat.centralBinom, pow_succ, pow_mul, div_div]
      norm_num
    _ ≤ binMass (n*n) m := by
      unfold binMass
      calc
        _ ≤ ((n*n).choose m : ℝ) / (2 : ℝ)^(2*m+1) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose m hN) (by positivity)
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by norm_num) hN')

lemma binMass_step {n d : ℕ} (hn : 32 ≤ n) (hd : d < 2*n) :
    binMass (n*n) (n*n/2+d) ≤
      (1+16/(n : ℝ)) * binMass (n*n) (n*n/2+(d+1)) := by
  let N := n*n
  let k := N/2+d
  have h8 : 8*n ≤ N := Nat.mul_le_mul_right n (by omega)
  have h1 : k+1 ≤ N-k+4*n := by dsimp [k]; omega
  have h2 : N ≤ 4*(N-k) := by dsimp [k]; omega
  have hc : (k : ℝ)+1 ≤ (1+16/(n : ℝ)) * ((N-k : ℕ) : ℝ) := by
    have h1' : (k : ℝ)+1 ≤ ((N-k : ℕ) : ℝ) + 4*(n : ℝ) := by exact_mod_cast h1
    have h2' : (n : ℝ)*(n : ℝ) ≤ 4*((N-k : ℕ) : ℝ) := by exact_mod_cast h2
    have h3 : 4*(n : ℝ) ≤ 16/(n : ℝ) * ((N-k : ℕ) : ℝ) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < n)).2
      linarith
    linarith
  have he : ((N.choose (k+1) : ℕ) : ℝ) * ((k : ℝ)+1) =
      (N.choose k : ℝ) * ((N-k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq N k
  have hpos : 0 < ((N-k : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < N-k by omega)
  change binMass N k ≤ (1+16/(n : ℝ)) * binMass N (k+1)
  unfold binMass
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = (N.choose (k+1) : ℝ) * ((k : ℝ)+1) := he.symm
    _ ≤ (N.choose (k+1) : ℝ) * ((1+16/(n : ℝ)) * ((N-k : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

/- Each layer within two matrix widths of the center has mass bounded below by a constant
   times the reciprocal of the matrix width. -/
lemma binMass_near {n d : ℕ} (hn : 32 ≤ n) (hd : d ≤ 2*n) :
    1 / (6 * (n : ℝ) * Real.exp 32) ≤ binMass (n*n) (n*n/2+d) := by
  let c := 1+16/(n : ℝ)
  have hnn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcp : 0 ≤ c := by dsimp [c]; positivity
  have hi (j : ℕ) (hj : j ≤ 2*n) :
      binMass (n*n) (n*n/2) ≤ c^j * binMass (n*n) (n*n/2+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ ≤ c^j * binMass (n*n) (n*n/2+j) := ih (by omega)
        _ ≤ c^j * (c * binMass (n*n) (n*n/2+(j+1))) :=
          mul_le_mul_of_nonneg_left (binMass_step hn (by omega)) (pow_nonneg hcp _)
        _ = _ := by rw [pow_succ, mul_assoc]
  have hc : c^d ≤ Real.exp 32 := by
    have hb : c ≤ Real.exp (16/(n : ℝ)) := by
      simpa [c, add_comm] using Real.add_one_le_exp (16/(n : ℝ))
    calc
      c^d ≤ Real.exp (16/(n : ℝ))^d := pow_le_pow_left₀ hcp hb _
      _ = Real.exp ((d : ℝ) * (16/(n : ℝ))) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp 32 := by
        apply Real.exp_le_exp.mpr
        rw [mul_comm, div_mul_eq_mul_div]
        apply (div_le_iff₀ hnn).2
        have h' : (d : ℝ) ≤ 2*(n : ℝ) := by exact_mod_cast hd
        linarith
  have hp : 0 ≤ binMass (n*n) (n*n/2+d) := by unfold binMass; positivity
  have hm := (binMass_center n).trans ((hi d hd).trans (mul_le_mul_of_nonneg_right hc hp))
  have he : 0 < Real.exp 32 := Real.exp_pos _
  apply (div_le_iff₀ (by positivity : 0 < 6*(n : ℝ)*Real.exp 32)).2
  have h₀ := (div_le_iff₀ (by positivity : 0 < 4*(n : ℝ)+2)).1 hm
  have hh : (4*(n : ℝ)+2)*Real.exp 32 ≤ 6*(n : ℝ)*Real.exp 32 := by
    apply mul_le_mul_of_nonneg_right _ he.le
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
  calc
    1 ≤ Real.exp 32 * binMass (n*n) (n*n/2+d) * (4*(n : ℝ)+2) := h₀
    _ = binMass (n*n) (n*n/2+d) * ((4*(n : ℝ)+2)*Real.exp 32) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh hp

lemma avg_finset_sum {α β : Type*} [Fintype α] (s : Finset β) (f : β → α → ℝ) :
    avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg (f i) := by
  simp only [avg, ← sum_div]
  rw [sum_comm]

lemma mass_band {n j w : ℕ} (hn : 32 ≤ n) (hw : j+w ≤ 2*n) :
    ((w : ℝ)+1) / (6*(n : ℝ)*Real.exp 32) ≤
      mass (fun M : Mat n => ∃ d ∈ Icc j (j+w), (ones M).card = n*n/2+d) := by
  classical
  let s := Icc j (j+w)
  let f (d : ℕ) := indicator (fun M : Mat n => (ones M).card = n*n/2+d)
  have hf (M : Mat n) :
      (∑ d ∈ s, f d M) ≤ indicator (fun M => ∃ d ∈ s, (ones M).card = n*n/2+d) M := by
    unfold indicator
    split_ifs with he
    · obtain ⟨d, hd, hd'⟩ := he
      rw [sum_eq_single_of_mem d hd]
      · simp [f, indicator, hd']
      · intro i _ hi
        have : (ones M).card ≠ n*n/2+i := by omega
        simp [f, indicator, this]
    · apply sum_nonpos
      intro d hd
      have : (ones M).card ≠ n*n/2+d := fun hh => he ⟨d, hd, hh⟩
      simp [f, indicator, this]
  have h := avg_le hf
  change avg (fun M => ∑ d ∈ s, f d M) ≤ _ at h
  rw [avg_finset_sum] at h
  apply le_trans _ h
  have hcard : s.card = w+1 := by simp [s, Nat.card_Icc]; omega
  have hconst : (∑ _ ∈ s, 1 / (6*(n : ℝ)*Real.exp 32)) =
      ((w : ℝ)+1) / (6*(n : ℝ)*Real.exp 32) := by
    simp only [sum_const, hcard, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  rw [← hconst]
  apply sum_le_sum
  intro d hd
  change _ ≤ mass (fun M : Mat n => (ones M).card = n*n/2+d)
  rw [mass_ones]
  exact binMass_near hn ((mem_Icc.mp hd).2.trans hw)

lemma inv_n_bounds {n : ℕ} (hn : 2 ≤ n) : 0 < 1/(n : ℝ) ∧ 1/(n : ℝ) ≤ 1/2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨by positivity, div_le_div_of_nonneg_left zero_le_one (by norm_num) hn'⟩

lemma q_bounds {n : ℕ} (hn : 2 ≤ n) :
    1+1/(n : ℝ) ≤ q n ∧ q n ≤ 1+4/(n : ℝ) := by
  obtain ⟨ht, ht'⟩ := inv_n_bounds hn
  have h₀ : 0 < 1-1/(n : ℝ) := by linarith
  constructor
  · apply (le_div_iff₀ h₀).2
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  · apply (div_le_iff₀ h₀).2
    rw [show (4 : ℝ)/(n : ℝ) = 4*(1/(n : ℝ)) by ring]
    nlinarith only [mul_nonneg ht.le (show 0 ≤ 1-2*(1/(n : ℝ)) by linarith)]

lemma q_pow_le_exp {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    q n ^ k ≤ Real.exp (4*(k : ℝ)/(n : ℝ)) := by
  have hq := q_bounds hn
  have h0 : 0 ≤ q n := le_trans (by positivity) hq.1
  calc
    q n ^ k ≤ (1+4/(n : ℝ))^k := pow_le_pow_left₀ h0 hq.2 _
    _ ≤ Real.exp (4/(n : ℝ))^k :=
      pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (4/(n : ℝ))) _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

lemma center_ge {n : ℕ} (hn : 2 ≤ n) : 1/4 ≤ center n := by
  let c := n*n/2
  let r := n*n-c-c
  let t : ℝ := 1/(n : ℝ)
  have ht : 0 < t ∧ t ≤ 1/2 := inv_n_bounds hn
  have hc : 2*c ≤ n*n := by dsimp [c]; omega
  have hr : r ≤ 1 := by dsimp [r, c]; omega
  have hc' : 2*(c : ℝ) ≤ (n : ℝ)*(n : ℝ) := by exact_mod_cast hc
  have hct : (c : ℝ)*t^2 ≤ 1/2 := by
    dsimp [t]
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)^2)).2
    nlinarith
  have hpair : 1/2 ≤ (1-t^2)^c := by
    rw [sub_eq_add_neg]
    apply le_trans _ (one_add_mul_le_pow (a := -t^2) (by nlinarith [ht.1, ht.2]) c)
    linarith
  have htail : 1/2 ≤ (1-t)^r := by
    interval_cases r <;> simp <;> linarith
  have hsplit : n*n-c = c+r := by dsimp [r]; omega
  change 1/4 ≤ (1+t)^c * (1-t)^(n*n-c)
  rw [hsplit, pow_add, ← mul_assoc, ← mul_pow, show (1+t)*(1-t) = 1-t^2 by ring]
  calc
    (1/4 : ℝ) = (1/2)*(1/2) := by norm_num
    _ ≤ _ := mul_le_mul hpair htail (by norm_num) (by linarith only [hpair])

noncomputable def scale (n : ℕ) : ℝ := (n.factorial : ℝ)/(2 : ℝ)^n

lemma scale_pos (n : ℕ) : 0 < scale n := by
  have h : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  exact div_pos h (by positivity)

lemma scale_ge {n : ℕ} (hn : 6 ≤ n) : 8 ≤ scale n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ)^(6+d))).2
  suffices h : 8 * 2^(6+d) ≤ (6+d).factorial by exact_mod_cast h
  calc
    8 * 2^(6+d) = 512 * 2^d := by rw [pow_add]; norm_num; ring
    _ ≤ (6 : ℕ).factorial * (6+1)^d := by
      apply Nat.mul_le_mul (by decide)
      exact pow_le_pow_left' (by decide) d
    _ ≤ _ := Nat.factorial_mul_pow_le_factorial

lemma exists_dyadic {u x : ℝ} (hu : 0 < u) (hx : u ≤ x) :
    ∃ m : ℕ, x ≤ u*2^m ∧ u*2^m ≤ 2*x := by
  classical
  have hex : ∃ m : ℕ, x ≤ u*2^m := by
    obtain ⟨k, hk⟩ := exists_nat_ge (x/u)
    have hs : (k : ℝ) ≤ (2 : ℝ)^k := by
      have hp := one_add_mul_le_pow (R := ℝ) (a := 1) (by norm_num) k
      norm_num at hp
      linarith
    exact ⟨k, by simpa [mul_comm] using (div_le_iff₀ hu).mp (hk.trans hs)⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  have hxp : 0 < x := hu.trans_le hx
  cases h : Nat.find hex with
  | zero => simp; linarith
  | succ k =>
    have hlt : u*(2 : ℝ)^k < x := lt_of_not_ge (Nat.find_min hex (by omega))
    rw [pow_succ]
    linarith only [hlt]

lemma scaled_exact (n : ℕ) (M : Mat n) :
    scaled n M * scale n = (OMA.S_mo_392768.perm n M : ℝ) := by
  have h : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [scaled_eq, scale]
  field_simp

/- Starting at the center, the proxy crosses an interior dyadic interval and stays
   inside it for a linear number of layers. -/
lemma interval_band {u v : ℝ} (hu : 1 < u) (huv : u < v) (hv : v < 2) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      ∃ m j w : ℕ, j+w ≤ 2*n ∧ η*(n : ℝ) ≤ (w : ℝ)+1 ∧
        1/4 ≤ u*(2 : ℝ)^m/scale n ∧
        ∀ M : Mat n, (∃ d ∈ Icc j (j+w), (ones M).card = n*n/2+d) →
          u*(2 : ℝ)^m/scale n ≤ proxy n M ∧ proxy n M ≤ v*(2 : ℝ)^m/scale n := by
  classical
  let η := (v-u)/(8*v)
  have hv₀ : 0 < v := by linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have h8 : 8*η = 1-u/v := by dsimp [η]; field_simp
  have hη' : η ≤ 1 := by
    have h : 0 < u/v := by positivity
    linarith
  refine ⟨η, hη, ?_⟩
  have hn : ∀ᶠ n : ℕ in atTop, 32 ≤ n := eventually_ge_atTop _
  obtain ⟨N, hN⟩ := exists_nat_ge (1/η)
  filter_upwards [hn, eventually_ge_atTop N] with n hn hnN
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hNn : 1 ≤ η*(n : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hη).mp (hN.trans (by exact_mod_cast hnN))
  have hc := center_ge (show 2 ≤ n by omega)
  have hs := scale_pos n
  have hscale := scale_ge (show 6 ≤ n by omega)
  have hcen : 0 < center n := by linarith
  have hx : u ≤ scale n * center n := by
    have h := mul_le_mul hscale hc (by norm_num) hs.le
    linarith
  obtain ⟨m, hm₁, hm₂⟩ := exists_dyadic (show 0 < u by linarith) hx
  let T := u*(2 : ℝ)^m/scale n
  have hT₁ : center n ≤ T := (le_div_iff₀ hs).2 (by simpa [mul_comm] using hm₁)
  have hT₂ : T ≤ 2*center n := by
    apply (div_le_iff₀ hs).2
    calc
      _ ≤ 2*(scale n*center n) := hm₂
      _ = _ := by ring
  have hq := q_bounds (show 2 ≤ n by omega)
  have htpos : 0 < 1/(n : ℝ) := by positivity
  have hq₁ : 1 ≤ q n := (le_add_of_nonneg_right htpos.le).trans hq.1
  have hq₀ : 0 ≤ q n := zero_le_one.trans hq₁
  have hqn : 2 ≤ q n^n := by
    have h := one_add_mul_le_pow (a := 1/(n : ℝ)) ((by norm_num : (-2 : ℝ) ≤ 0).trans htpos.le) n
    have ht : (n : ℝ) * (1/(n : ℝ)) = 1 := by field_simp
    rw [ht] at h
    exact (by norm_num : (2 : ℝ) ≤ 1+1).trans
      (h.trans (pow_le_pow_left₀ (by positivity) hq.1 _))
  have hex : ∃ j : ℕ, T ≤ center n*q n^j :=
    ⟨n, hT₂.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hqn hcen.le)⟩
  let j := Nat.find hex
  have hj : j ≤ n := Nat.find_min' hex (hT₂.trans (by
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hqn hcen.le))
  have hj₁ : T ≤ center n*q n^j := Nat.find_spec hex
  have hj₂ : center n*q n^j ≤ T*q n := by
    cases he : j with
    | zero =>
      simpa only [he, pow_zero, mul_one] using hT₁.trans (le_mul_of_one_le_right
        (hcen.le.trans hT₁) hq₁)
    | succ k =>
      have hlt : center n*q n^k < T := lt_of_not_ge (Nat.find_min hex (by omega))
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hlt.le hq₀
  let w := ⌊η*(n : ℝ)⌋₊
  have hw₁ : (w : ℝ) ≤ η*(n : ℝ) := Nat.floor_le (by positivity)
  have hw₂ : η*(n : ℝ) ≤ (w : ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hw₃ : w ≤ n := by
    exact_mod_cast hw₁.trans (mul_le_of_le_one_left hn₀.le hη')
  have hpow : q n^(w+1) ≤ v/u := by
    have hp : 0 < u/v := by positivity
    have hsmall : 8*η < 1 := by rw [h8]; linarith
    calc
      _ ≤ Real.exp (4*((w+1 : ℕ) : ℝ)/(n : ℝ)) :=
        q_pow_le_exp (show 2 ≤ n by omega) (w+1)
      _ ≤ Real.exp (8*η) := by
        apply Real.exp_le_exp.mpr
        apply (div_le_iff₀ hn₀).2
        push_cast
        linarith
      _ ≤ 1/(1-8*η) := Real.exp_bound_div_one_sub_of_interval (by positivity) hsmall
      _ = v/u := by
        have hu₀ : u ≠ 0 := by linarith
        rw [h8, sub_sub_cancel]
        field_simp
  refine ⟨m, j, w, by omega, hw₂, hc.trans hT₁, ?_⟩
  intro M hM
  obtain ⟨d, hd, hdM⟩ := hM
  obtain ⟨hd₁, hd₂⟩ := mem_Icc.mp hd
  have hnn : 8*n ≤ n*n := Nat.mul_le_mul_right n (by omega)
  have hdn : n*n/2+d ≤ n*n := by omega
  rw [proxy_center (show 2 ≤ n by omega) hdn M hdM]
  change T ≤ center n*q n^d ∧ center n*q n^d ≤ v*2^m/scale n
  constructor
  · exact hj₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq₁ hd₁) hcen.le)
  · calc
      _ ≤ center n*q n^(j+w) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq₁ hd₂) hcen.le
      _ = (center n*q n^j)*q n^w := by rw [pow_add, mul_assoc]
      _ ≤ (T*q n)*q n^w := mul_le_mul_of_nonneg_right hj₂ (pow_nonneg hq₀ _)
      _ = T*q n^(w+1) := by rw [pow_succ', mul_assoc]
      _ ≤ T*(v/u) := mul_le_mul_of_nonneg_left hpow (hcen.le.trans hT₁)
      _ = _ := by dsimp [T]; field_simp

lemma avg_div_const {α : Type*} [Fintype α] (f : α → ℝ) (c : ℝ) :
    avg (fun x => f x / c) = avg f / c := by
  simp only [avg, sum_div]
  exact sum_congr rfl (fun _ _ => div_right_comm _ _ _)

lemma mass_compare {α : Type*} [Fintype α] (P Q : α → Prop) (f g : α → ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x, P x → |f x - g x| ≤ ε → Q x) :
    mass P ≤ mass Q + avg (fun x => (f x-g x)^2) / ε^2 := by
  have hpt (x : α) : indicator P x ≤ indicator Q x + (f x-g x)^2/ε^2 := by
    have h0 : 0 ≤ (f x-g x)^2/ε^2 := by positivity
    by_cases hx : P x
    · by_cases hq : Q x
      · simp [indicator, hx, hq, h0]
      · have hl : ε < |f x-g x| := lt_of_not_ge fun he => hq (h x hx he)
        have hs : ε^2 ≤ (f x-g x)^2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ hε.le hl.le 2
        have h1 : 1 ≤ (f x-g x)^2/ε^2 := (le_div_iff₀ (by positivity)).2 (by simpa)
        simpa [indicator, hx, hq] using h1
    · by_cases hq : Q x <;> simp [indicator, hx, hq] <;> linarith
  unfold mass
  rw [← avg_div_const, ← avg_add]
  exact avg_le hpt

def hit (a b : ℝ) (n : ℕ) (M : Mat n) : Prop :=
  ∃ m ∈ range (Nat.log 2 n.factorial + 1),
    b * (2 : ℝ)^m ≤ (OMA.S_mo_392768.perm n M : ℝ) ∧
      (OMA.S_mo_392768.perm n M : ℝ) ≤ a * (2 : ℝ)^m

lemma frac_eq (a b : ℝ) (n : ℕ) : OMA.S_mo_392768.frac a b n = mass (hit a b n) := by
  rw [mass_eq_card, card_mat, Nat.cast_pow, Nat.cast_ofNat]
  rfl

lemma hit_of_close {a b u v : ℝ} (hb : 1 < b) (hbu : b < u) (hva : v < a)
    {n m : ℕ} {M : Mat n}
    (ht : 1/4 ≤ u*(2 : ℝ)^m/scale n)
    (h₁ : u*(2 : ℝ)^m/scale n ≤ proxy n M)
    (h₂ : proxy n M ≤ v*(2 : ℝ)^m/scale n)
    (hclose : |scaled n M-proxy n M| ≤ min (u-b) (a-v)/(4*u)) :
    hit a b n M := by
  let t := (2 : ℝ)^m/scale n
  have hs := scale_pos n
  have hu : 0 < u := by linarith
  have ht' : 1/(4*u) ≤ t := by
    apply (div_le_iff₀ (by positivity : 0 < 4*u)).2
    have hh : 1/4 ≤ u*t := by simpa [t, mul_div_assoc] using ht
    linarith only [hh, show t*(4*u) = 4*(u*t) by ring]
  have hε₁ : min (u-b) (a-v)/(4*u) ≤ (u-b)*t := by
    calc
      _ ≤ (u-b)/(4*u) := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = (u-b)*(1/(4*u)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht' (by linarith)
  have hε₂ : min (u-b) (a-v)/(4*u) ≤ (a-v)*t := by
    calc
      _ ≤ (a-v)/(4*u) := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (a-v)*(1/(4*u)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht' (by linarith)
  have h₁' : u*t ≤ proxy n M := by simpa [t, mul_div_assoc] using h₁
  have h₂' : proxy n M ≤ v*t := by simpa [t, mul_div_assoc] using h₂
  have hlo : b*t ≤ scaled n M := by
    linarith only [h₁', hε₁, (abs_le.mp hclose).1]
  have hhi : scaled n M ≤ a*t := by
    linarith only [h₂', hε₂, (abs_le.mp hclose).2]
  have ht_eq : t * scale n = (2 : ℝ)^m := div_mul_cancel₀ _ hs.ne'
  have hlo' : b * (2 : ℝ)^m ≤ (OMA.S_mo_392768.perm n M : ℝ) := by
    simpa only [mul_assoc, ht_eq, scaled_exact] using mul_le_mul_of_nonneg_right hlo hs.le
  have hhi' : (OMA.S_mo_392768.perm n M : ℝ) ≤ a * (2 : ℝ)^m := by
    simpa only [mul_assoc, ht_eq, scaled_exact] using mul_le_mul_of_nonneg_right hhi hs.le
  have hb' : (2 : ℝ)^m ≤ b * (2 : ℝ)^m := by
    simpa using mul_le_mul_of_nonneg_right hb.le (show 0 ≤ (2 : ℝ)^m by positivity)
  have hpow : 2^m ≤ OMA.S_mo_392768.perm n M := by exact_mod_cast hb'.trans hlo'
  have hm : m ≤ Nat.log 2 n.factorial :=
    Nat.le_log_of_pow_le (by decide) (hpow.trans (perm_le_factorial n M))
  exact ⟨m, mem_range.mpr (Nat.lt_succ_of_le hm), hlo', hhi'⟩

lemma frac_pos_bound (a b : ℝ) (hb : 1 < b) (hab : b < a) (ha : a < 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c/2 ≤ OMA.S_mo_392768.frac a b n := by
  let u := (2*b+a)/3
  let v := (b+2*a)/3
  have hbu : b < u := by dsimp [u]; linarith
  have huv : u < v := by dsimp [u, v]; linarith
  have hva : v < a := by dsimp [v]; linarith
  obtain ⟨η, hη, hband⟩ := interval_band (hb.trans hbu) huv (hva.trans ha)
  let c := η/(6*Real.exp 32)
  let ε := min (u-b) (a-v)/(4*u)
  have hu : 0 < u := by linarith
  have hc : 0 < c := by dsimp [c]; positivity
  have hε : 0 < ε := by
    exact div_pos (lt_min (sub_pos.mpr hbu) (sub_pos.mpr hva)) (by positivity)
  have hzero : (0 : ℝ) < c/2*ε^2 := by positivity
  have herr : ∀ᶠ n : ℕ in atTop, avg (fun M => (scaled n M-proxy n M)^2) < c/2*ε^2 :=
    error_tendsto.eventually (gt_mem_nhds hzero)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hband, herr, eventually_ge_atTop 32] with n hn herr hn32
  obtain ⟨m,j,w,hw,hw',ht,hproxy⟩ := hn
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let P (M : Mat n) := ∃ d ∈ Icc j (j+w), (ones M).card = n*n/2+d
  have hP : c ≤ mass P := by
    apply le_trans _ (mass_band hn32 hw)
    apply (le_div_iff₀ (by positivity : 0 < 6*(n : ℝ)*Real.exp 32)).2
    have he : c*(6*(n : ℝ)*Real.exp 32) = η*(n : ℝ) := by dsimp [c]; field_simp
    exact he.trans_le hw'
  have hcmp := mass_compare P (hit a b n) (scaled n) (proxy n) hε
    (fun M hM hclose =>
      hit_of_close hb hbu hva ht (hproxy M hM).1 (hproxy M hM).2 hclose)
  have herror : avg (fun M => (scaled n M-proxy n M)^2)/ε^2 < c/2 :=
    (div_lt_iff₀ (by positivity)).2 herr
  rw [frac_eq]
  linarith only [hP.trans hcmp, herror]

end Proof_S_mo_392768

theorem OMA.solution : type_of% @OMA.S_mo_392768.main := by
  intro a b hb hab hmul ha
  have ha' : a < 2 := hmul.trans ha
  obtain ⟨c, hc, h⟩ := Proof_S_mo_392768.frac_pos_bound a b hb hab ha'
  refine ⟨Polynomial.C (2/c), ?_⟩
  filter_upwards [h] with n hn
  simp only [Polynomial.eval_C]
  constructor
  · positivity
  · simpa [div_div_eq_mul_div, mul_comm] using hn
