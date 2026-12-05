import FormalConjectures.ErdosProblems.«974»

/-!
Tijdeman's classification in the two-run case, using the Vandermonde and symmetric-function
arguments of Hu, Tang, and Zhang (https://www.erdosproblems.com/forum/thread/974).
The prior formalization was adapted from https://github.com/plby/lean-proofs, including work
by Jeremy Tan Jie Rui (Parcly-Taxel). Here the reflected run gives the exponent directly, and both parities
use the same classification of two families with equal lower power sums.
-/

namespace E974

open Finset Matrix Complex Function ComplexConjugate

private lemma vandermonde_zero {ι : Type*} [Fintype ι] {z w : ι → ℂ}
    (hz : Injective z) (hw : ∀ k < Fintype.card ι, ∑ i, w i * z i ^ k = 0) (i : ι) :
    w i = 0 := by
  let e := (Fintype.equivFin ι).symm
  have h := eq_zero_of_forall_pow_sum_mul_pow_eq_zero (hz.comp e.injective)
    (v := w ∘ e) fun k =>
      (e.sum_comp (fun j => w j * z j ^ (k : ℕ))).trans (hw k k.isLt)
  simpa [e] using congr_fun h (e.symm i)

private lemma distinct_nonzero {n : ℕ} [NeZero n] {z : Fin n → ℂ} (hz : z 0 = 1)
    {a : ℕ} (ha : 0 < a) (hs : ∀ k < n - 1, ∑ i, z i ^ (a + k) = 0) :
    Injective z ∧ ∀ i, z i ≠ 0 := by
  classical
  let S := univ.image z
  let T := S.erase 0
  have hS : #S ≤ n := card_image_le.trans (by simp)
  have hErase : #T ≤ #S := card_erase_le
  have hT : #T = n := by
    have hle := hErase.trans hS
    by_contra hne
    let w (x : ℂ) : ℂ := #{i | z i = x} * x ^ a
    have moments (k) (hk : k < Fintype.card T) : ∑ x : T, w x * (x : ℂ) ^ k = 0 := by
      have hk' : k < #T := by simpa using hk
      rw [sum_coe_sort T (fun x => w x * x ^ k), ← hs k (by omega)]
      calc
        ∑ x ∈ T, w x * x ^ k = ∑ x ∈ S, w x * x ^ k := by
          refine sum_subset (erase_subset _ _) fun x hx hxt => ?_
          have : x = 0 := by simpa [T, hx] using hxt
          simp [this, w, ha.ne']
        _ = ∑ i, z i ^ (a + k) := by
          rw [← sum_fiberwise_of_maps_to' (s := univ) (t := S) (g := z)
            (by simp [S]) (fun x => x ^ (a + k))]
          simp [w, pow_add, mul_assoc, nsmul_eq_mul]
    have one_mem : (1 : ℂ) ∈ T := by
      exact mem_erase.mpr ⟨one_ne_zero, mem_image.mpr ⟨0, mem_univ _, hz⟩⟩
    have h := vandermonde_zero Subtype.val_injective moments ⟨1, one_mem⟩
    have hc : 0 < #{i | z i = (1 : ℂ)} := card_pos.mpr ⟨0, by simp [hz]⟩
    exact hc.ne' (by exact_mod_cast (show (#{i | z i = (1 : ℂ)} : ℂ) = 0 by simpa [w] using h))
  have hcard : #S = n := hS.antisymm (hT ▸ hErase)
  have hinj := (card_image_iff (s := univ) (f := z)).mp (by simpa using hcard)
  refine ⟨by simpa using hinj, ?_⟩
  intro i hi
  have hzero : 0 ∈ S := mem_image.mpr ⟨i, mem_univ _, hi⟩
  have hlt : #T < #S := card_erase_lt_of_mem hzero
  omega

-- The moment equations determine the weights once their value at index zero is fixed.
private lemma weights_eq {n : ℕ} [NeZero n] {z v w : Fin n → ℂ} (hz : Injective z)
    (hv : ∀ k < n - 1, ∑ i, v i * z i ^ k = 0)
    (hw : ∀ k < n - 1, ∑ i, w i * z i ^ k = 0) (h0 : v 0 = w 0) (i : Fin n) :
    v i = w i := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    refine Fin.cases h0 (fun j => sub_eq_zero.mp ?_) i
    have h := eq_zero_of_forall_pow_sum_mul_pow_eq_zero (hz.comp (Fin.succ_injective n))
      (v := fun j => v j.succ - w j.succ) fun k => by
        have h := (hv k k.isLt).trans (hw k k.isLt).symm
        simp only [Fin.sum_univ_succ, h0, add_right_inj] at h
        simp [sub_mul, sum_sub_distrib, h]
    exact congr_fun h j

private lemma weighted {n : ℕ} {z : Fin n → ℂ} {a : ℕ}
    (h : ∀ k < n - 1, ∑ i, z i ^ (a + k) = 0) (k) (hk : k < n - 1) :
    ∑ i, z i ^ a * z i ^ k = 0 := by simpa only [pow_add] using h k hk

private lemma centered_period {n : ℕ} [NeZero n] {z : Fin n → ℂ} {a : ℕ}
    (hz : z 0 = 1) (hi : Injective z) (hnz : ∀ i, z i ≠ 0) (hu : ∀ i, ‖z i‖ = 1)
    (hs : ∀ k < n - 1, ∑ i, z i ^ (a + k) = 0) (i : Fin n) :
    z i ^ (2 * a + (n - 2)) = 1 := by
  let e := a + (n - 2)
  have reflected (k) (hk : k < n - 1) : ∑ i, (z i)⁻¹ ^ e * z i ^ k = 0 := by
    have h := congrArg (starRingEnd ℂ) (hs (n - 2 - k) (by omega))
    simp only [map_sum, map_pow, map_zero] at h
    rw [← h]
    refine sum_congr rfl fun i _ => ?_
    rw [← inv_eq_conj (hu i), show a + (n - 2 - k) = e - k by dsimp [e]; omega,
      inv_pow_sub₀ (hnz i) (by dsimp [e]; omega), inv_pow]
  have h := weights_eq hi (weighted hs) reflected (by simp [hz]) i
  rw [show 2 * a + (n - 2) = a + e by dsimp [e]; omega, pow_add, h, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ (hnz i))]

private noncomputable def E {ι : Type*} [Fintype ι] (z : ι → ℂ) (k : ℕ) : ℂ :=
  (MvPolynomial.esymm ι ℂ k).eval z

private lemma E_top {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    E z (Fintype.card ι) = ∏ i, z i := by
  rw [E, MvPolynomial.esymm, ← card_univ, powersetCard_self, sum_singleton]
  simp

private lemma E_compl {ι : Type*} [Fintype ι] {z : ι → ℂ} (hu : ∀ i, ‖z i‖ = 1)
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    E z (Fintype.card ι - k) = E z (Fintype.card ι) * conj (E z k) := by
  classical
  rw [E_top]
  simp only [E, MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X, mul_sum]
  let e : Finset ι ≃ Finset ι := ⟨_, _, compl_compl, compl_compl⟩
  refine sum_equiv e (fun s => ?_) fun s _ => ?_
  · simp only [mem_powersetCard_univ, e, Equiv.coe_fn_mk, card_compl]
    have := s.card_le_univ
    omega
  · change ∏ i ∈ s, z i = (∏ i, z i) * ∏ i ∈ sᶜ, conj (z i)
    rw [← prod_mul_prod_compl s, mul_assoc, ← prod_mul_distrib]
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]

private lemma newton {ι : Type*} [Fintype ι] (z : ι → ℂ) (k : ℕ) :
    (k : ℂ) * E z k = (-1) ^ (k + 1) *
      ∑ a ∈ (antidiagonal k).filter (·.1 < k),
        (-1) ^ a.1 * E z a.1 * ∑ i, z i ^ a.2 := by
  simpa only [E, MvPolynomial.psum, map_mul, map_natCast, map_pow, map_neg,
    map_one, map_sum, MvPolynomial.eval_X] using
    congrArg (MvPolynomial.eval z) (MvPolynomial.mul_esymm_eq_sum ι ℂ k)

private lemma expansion {ι : Type*} [Fintype ι] (z : ι → ℂ) (x : ℂ) :
    ∏ i, (x - z i) = ∑ k ∈ range (Fintype.card ι + 1),
      (-1 : ℂ) ^ k * (E z k * x ^ (Fintype.card ι - k)) := by
  have coeff (k) : (univ.val.map z).esymm k = E z k := by
    simp [esymm_map_val, E, MvPolynomial.esymm]
  have h := congrArg (Polynomial.eval x) ((univ.val.map z).prod_X_sub_X_eq_sum_esymm)
  simpa only [prod_eq_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map,
    Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
    Polynomial.eval_one, Multiset.card_map, card_val, card_univ, coeff] using h

private lemma range_of_esymm {ι : Type*} [Fintype ι] {z : ι → ℂ} {m : ℕ}
    (hm : 0 < m) (hcard : Fintype.card ι = m) (hz : ∀ k, 0 < k → k < m → E z k = 0) :
    Set.range z = {x | x ^ m = -((-1) ^ m * E z m)} := by
  ext x
  have hprod : ∏ i, (x - z i) = x ^ m - (-((-1) ^ m * E z m)) := by
    have hsub : ({0, m} : Finset ℕ) ⊆ range (m + 1) := by simp [insert_subset_iff]
    rw [expansion, hcard, ← sum_subset hsub (fun k hk hnot => ?_)]
    · simp [sum_pair hm.ne, E]
    · simp at hk hnot
      simp [hz k (by omega) (by omega)]
  have h : (∏ i, (x - z i)) = 0 ↔ x ^ m = -((-1) ^ m * E z m) := by
    rw [hprod, sub_eq_zero]
  simp only [prod_eq_zero_iff, mem_univ, true_and, sub_eq_zero] at h
  exact (exists_congr fun i => eq_comm).trans h

-- Equal lower moments give equal lower coefficients by Newton's identities.
-- Their complementary coefficients force all the interior coefficients to vanish.
private lemma paired_roots {ι κ : Type*} [Fintype ι] [Fintype κ] {u : ι → ℂ} {v : κ → ℂ}
    {m : ℕ} (hm : 0 < m) (hU : Fintype.card ι = m) (hV : Fintype.card κ = m)
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (h1 : 1 ∈ Set.range u) (hd : 1 ∉ Set.range v)
    (hs : ∀ k < m, ∑ i, u i ^ k = ∑ i, v i ^ k) :
    Set.range u = {x | x ^ m = 1} ∧
      ∃ c : ℂ, ‖c‖ = 1 ∧ c ≠ 1 ∧ Set.range v = {x | x ^ m = c} := by
  have equal (k) (hk : k < m) : E u k = E v k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      obtain rfl | hpos := k.eq_zero_or_pos
      · simp [E]
      apply mul_left_cancel₀ (show (k : ℂ) ≠ 0 by exact_mod_cast hpos.ne')
      rw [newton, newton]
      congr 1
      refine sum_congr rfl fun a ha => ?_
      have ⟨hadd, hlt⟩ := mem_filter.mp ha
      have he := mem_antidiagonal.mp hadd
      rw [ih _ hlt (by omega), hs _ (by omega)]
  have htop : E u m ≠ E v m := by
    intro h
    have he : ∏ i, (1 - u i) = ∏ i, (1 - v i) := by
      rw [expansion, expansion, hU, hV]
      refine sum_congr rfl fun k hk => ?_
      obtain hk | rfl := lt_or_eq_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk))
      · rw [equal k hk]
      · rw [h]
    obtain ⟨i, hi⟩ := h1
    rw [prod_eq_zero (mem_univ i) (by simp [hi]), eq_comm, prod_eq_zero_iff] at he
    obtain ⟨j, _, hj⟩ := he
    exact hd ⟨j, (sub_eq_zero.mp hj).symm⟩
  have zero_coeff (k) (hk0 : 0 < k) (hk : k < m) : E u k = 0 ∧ E v k = 0 := by
    have h := E_compl hu (k := k) (by omega)
    have h' := E_compl hv (k := k) (by omega)
    simp only [hU, hV] at h h'
    rw [equal _ (by omega), equal k hk, h', ← sub_eq_zero, ← sub_mul, mul_eq_zero,
      sub_eq_zero] at h
    have hz : E v k = 0 := by simpa [htop.symm] using h
    exact ⟨(equal k hk).trans hz, hz⟩
  have hru := range_of_esymm hm hU (fun k h k' => (zero_coeff k h k').1)
  have hrv := range_of_esymm hm hV (fun k h k' => (zero_coeff k h k').2)
  rw [hru] at h1
  have hc : -((-1 : ℂ) ^ m * E u m) = 1 := by simpa using h1.symm
  refine ⟨by simpa [hc] using hru, -((-1) ^ m * E v m), ?_, ?_, hrv⟩
  · simp [← hV, E_top, norm_pow, norm_prod, hv]
  · intro h
    apply htop
    have hh := neg_injective (hc.trans h.symm)
    exact mul_left_cancel₀ (by simp) hh

private lemma odd_config {n : ℕ} [NeZero n] {z : Fin n → ℂ} {a : ℕ}
    (hz : z 0 = 1) (hinj : Injective z) (hu : ∀ i, ‖z i‖ = 1) (hn : 2 ≤ n)
    (ho : Odd n) (hs : ∀ k < n - 1, ∑ i, z i ^ (a + k) = 0)
    (hp : ∀ i, z i ^ (2 * a + (n - 2)) = 1) :
    Set.range z = {x | x ^ n = 1} := by
  classical
  obtain ⟨m, hm⟩ := ho
  let v (i : Fin n) := z i ^ (a + m)
  have vsq (i) : v i ^ 2 = z i := by
    change (z i ^ (a + m)) ^ 2 = z i
    rw [← pow_mul, show (a + m) * 2 = (2 * a + (n - 2)) + 1 by omega,
      pow_succ, hp, one_mul]
  have vu (i) : ‖v i‖ = 1 := by simp [v, norm_pow, hu]
  have v1 : 1 ∈ Set.range v := ⟨0, by simp [v, hz]⟩
  have vneg : 1 ∉ Set.range (fun i => -v i) := by
    rintro ⟨i, hi⟩
    have h : v i = -1 := by linear_combination -hi
    have hzi : z i = z 0 := by rw [← vsq i, h, hz]; norm_num
    norm_num [hinj hzi, v, hz] at hi
  have moments (k) (hk : k < n) : ∑ i, v i ^ k = ∑ i, (-v i) ^ k := by
    rcases Nat.even_or_odd k with he | ⟨l, rfl⟩
    · simp [he.neg_pow]
    have h : ∑ i, v i ^ (2 * l + 1) = 0 := by
      have hzero := congrArg (starRingEnd ℂ) (hs (m - 1 - l) (by omega))
      simp only [map_sum, map_zero] at hzero
      rw [← hzero]
      refine sum_congr rfl fun i _ => ?_
      rw [pow_succ, pow_mul, vsq]
      dsimp [v]
      have hpow : z i ^ l * z i ^ (a + m) * z i ^ (a + (m - 1 - l)) = 1 := by
        simpa only [← pow_add, show l + (a + m) + (a + (m - 1 - l)) =
          2 * a + (n - 2) by omega] using hp i
      rw [map_pow, ← inv_eq_conj (hu i), inv_pow]
      exact eq_inv_of_mul_eq_one_left hpow
    have ho : Odd (2 * l + 1) := ⟨l, rfl⟩
    simp [ho.neg_pow, sum_neg_distrib, h]
  have hr := (paired_roots (m := n) (NeZero.pos n) (by simp) (by simp)
    vu (fun i => by simp [vu]) v1 vneg moments).1
  have roots (i) : z i ^ n = 1 := by
    have hv : v i ∈ {x | x ^ n = (1 : ℂ)} := hr ▸ ⟨i, rfl⟩
    rw [← vsq, pow_right_comm, show v i ^ n = 1 from hv, one_pow]
  have ht : univ.image z = Polynomial.nthRootsFinset n 1 := by
    apply eq_of_subset_of_card_le
    · simp [subset_iff, Polynomial.mem_nthRootsFinset (NeZero.pos n), roots]
    · rw [card_image_of_injective _ hinj, card_fin, Polynomial.nthRootsFinset]
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots ..)
  ext x
  simpa [Polynomial.mem_nthRootsFinset (NeZero.pos n)] using Finset.ext_iff.mp ht x

private lemma even_config {n : ℕ} [NeZero n] {z : Fin n → ℂ} {a : ℕ}
    (hz : z 0 = 1) (hu : ∀ i, ‖z i‖ = 1) (he : Even n)
    (hs : ∀ k < n - 1, ∑ i, z i ^ (a + k) = 0)
    (hp : ∀ i, z i ^ (2 * a + (n - 2)) = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ c ≠ 1 ∧
      Set.range z = {x | x ^ (n / 2) = 1} ∪ {x | x ^ (n / 2) = c} := by
  classical
  obtain ⟨m, hm⟩ := he
  have hm0 : 0 < m := by have := NeZero.pos n; omega
  let r := a + (m - 1)
  have sign (i) : z i ^ r = 1 ∨ z i ^ r = -1 := by
    rw [← sq_eq_one_iff, ← pow_mul, show r * 2 = 2 * a + (n - 2) by dsimp [r]; omega]
    exact hp i
  let S : Finset (Fin n) := {i | z i ^ r = 1}
  let T := Sᶜ
  let u (i : S) := z i
  let v (i : T) := z i
  have mS {i} (hi : i ∈ S) : z i ^ r = 1 := by simpa [S] using hi
  have mT {i} (hi : i ∈ T) : z i ^ r = -1 :=
    (sign i).resolve_left (by simpa [T, S] using hi)
  have moments (k) (hk : k < m) : ∑ i, u i ^ k = ∑ i, v i ^ k := by
    have h := hs (m - 1 + k) (by omega)
    rw [show a + (m - 1 + k) = r + k by simp [r, add_assoc], ← sum_add_sum_compl S] at h
    have hs' : ∑ i ∈ S, z i ^ (r + k) = ∑ i ∈ S, z i ^ k :=
      sum_congr rfl fun i hi => by rw [pow_add, mS hi, one_mul]
    have ht' : ∑ i ∈ T, z i ^ (r + k) = -(∑ i ∈ T, z i ^ k) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i hi => by rw [pow_add, mT hi, neg_one_mul]
    rw [hs', ht', add_neg_eq_zero] at h
    simpa only [u, v, sum_coe_sort _ (z · ^ k)] using h
  have same : #S = #T := by simpa using moments 0 hm0
  have hcards : #S + #T = n := by simpa only [Fintype.card_fin] using S.card_add_card_compl
  have hU : Fintype.card S = m := by simp only [Fintype.card_coe]; omega
  have hV : Fintype.card T = m := by simp only [Fintype.card_coe]; omega
  have h1 : (0 : Fin n) ∈ S := by simp [S, hz]
  have hd : 1 ∉ Set.range v := by
    rintro ⟨i, hi⟩
    have h := mT i.2
    have : z i = 1 := hi
    norm_num [this] at h
  obtain ⟨hru, c, hc, hc1, hrv⟩ := paired_roots hm0 hU hV
    (fun i => hu i) (fun i => hu i) ⟨⟨0, h1⟩, hz⟩ hd moments
  refine ⟨c, hc, hc1, ?_⟩
  rw [show n / 2 = m by omega, ← hru, ← hrv]
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i ∈ S
    · exact Or.inl ⟨⟨i, hi⟩, rfl⟩
    · exact Or.inr ⟨⟨i, mem_compl.mpr hi⟩, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> exact ⟨i, rfl⟩

private lemma ordered {n : ℕ} [NeZero n] {z : Fin n → ℂ} (hz : z 0 = 1) {a b : ℕ}
    (hab : a < b) (ha : ∀ k < n - 1, ∑ i, z i ^ (a + k) = 0)
    (hb : ∀ k < n - 1, ∑ i, z i ^ (b + k) = 0) :
    Erdos974.IsTuranConfiguration z := by
  obtain rfl | hn : n = 1 ∨ 2 ≤ n := by have := NeZero.pos n; omega
  · have h : z = fun _ => 1 := funext fun i => by simpa [i.fin_one_eq_zero] using hz
    simp [Erdos974.IsTuranConfiguration, h]
  have ha0 : 0 < a := by
    by_contra! h
    have h' := ha 0 (by omega)
    simp [show a = 0 by omega] at h'
    omega
  obtain ⟨hi, hnz⟩ := distinct_nonzero hz ha0 ha
  have hu (i) : ‖z i‖ = 1 := by
    have h := weights_eq hi (weighted ha) (weighted hb) (by simp [hz]) i
    apply norm_eq_one_of_pow_eq_one (n := b - a) _ (by omega)
    rw [pow_sub₀ _ (hnz i) hab.le, ← h, mul_inv_cancel₀ (pow_ne_zero _ (hnz i))]
  have hp := centered_period hz hi hnz hu ha
  exact ⟨fun ho => odd_config hz hi hu hn ho ha hp, fun he => even_config hz hu he ha hp⟩

end E974

theorem OMA.solution : type_of% @Erdos974.erdos_974.variants.two_tuples := by
  intro n _ z hz a b hab ha hb
  obtain h | h := lt_or_gt_of_ne hab
  · exact E974.ordered hz h ha hb
  · exact E974.ordered hz h hb ha
