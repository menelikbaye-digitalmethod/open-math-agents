import FormalConjectures.ErdosProblems.«338»
import Mathlib.Algebra.BigOperators.ModEq

open Finset Filter
open scoped BigOperators ENat

namespace O338
private def cost : ℕ → ℕ → ℕ
  | 0, v => v
  | e + 1, v => v % 2 + cost e (v / 2)
end O338

open O338

theorem OMA.solution : type_of% @Erdos338.erdos_338.variants.hegyvari_hennecart_plagne := by
  have cadd (e i v : ℕ) (hi : i ≤ e) : cost e (v + 2 ^ i) ≤ cost e v + 1 := by
    induction e generalizing i v with
    | zero => simp [show i = 0 by omega, cost]
    | succ e ih =>
      cases i with
      | zero =>
        simp only [pow_zero, cost]
        by_cases hv : v % 2 = 0
        · rw [show (v + 1) / 2 = v / 2 by omega, show (v + 1) % 2 = 1 by omega, hv]; omega
        · rw [show (v + 1) / 2 = v / 2 + 2 ^ 0 by simp; omega, show (v + 1) % 2 = 0 by omega]
          have := ih 0 (v / 2) (by omega); omega
      | succ i =>
        rw [show (2 : ℕ) ^ (i + 1) = 2 * 2 ^ i by rw [pow_succ, mul_comm], cost, cost,
          show (v + 2 * 2 ^ i) / 2 = v / 2 + 2 ^ i by omega, show (v + 2 * 2 ^ i) % 2 = v % 2 by omega]
        exact Nat.add_le_add_left (ih i (v / 2) (by omega)) _
  have cones (e v u : ℕ) : cost e (v + u) ≤ cost e v + u := by
    induction u with
    | zero => simp
    | succ u ih => have := cadd e 0 (v + u) (by omega); simp only [pow_zero] at this; rw [← Nat.add_assoc]; omega
  have cfull (e q : ℕ) : cost e (q * 2 ^ e + (2 ^ e - 1)) = q + e := by
    induction e with
    | zero => simp [cost]
    | succ e ih =>
      let v := q * 2 ^ e + (2 ^ e - 1)
      have hp : 0 < (2 : ℕ) ^ e := by positivity
      have hv : q * 2 ^ (e + 1) + (2 ^ (e + 1) - 1) = 2 * v + 1 := by
        rw [show (2 : ℕ) ^ (e + 1) - 1 = 2 * (2 ^ e - 1) + 1 by rw [pow_succ]; omega, pow_succ]; dsimp only [v]; ring
      rw [hv, cost, show (2 * v + 1) % 2 = 1 by omega, show (2 * v + 1) / 2 = v by omega, show cost e v = q + e from ih]; omega
  have cbnd (e q r : ℕ) (hr : r < 2 ^ e) : cost e (q * 2 ^ e + r) ≤ q + e ∧ (r + 1 < 2 ^ e → cost e (q * 2 ^ e + r) < q + e) := by
    induction e generalizing r with
    | zero => simp [show r = 0 by simpa using hr, cost]
    | succ e ih =>
      have heq : q * 2 ^ (e + 1) + r = 2 * (q * 2 ^ e) + r := by rw [pow_succ]; ring
      rw [cost, show (q * 2 ^ (e + 1) + r) / 2 = q * 2 ^ e + r / 2 by rw [heq]; omega,
        show (q * 2 ^ (e + 1) + r) % 2 = r % 2 by rw [heq]; omega]
      obtain ⟨hw, hs⟩ := ih (r / 2) (by rw [pow_succ] at hr; omega)
      refine ⟨by omega, fun h => ?_⟩
      by_cases hv : r % 2 = 0; · omega
      · have := hs (by rw [pow_succ] at h; omega); omega
  have crep (e v : ℕ) : ∃ S : Multiset ℕ, S.sum = v ∧ S.card = cost e v ∧ ∀ x ∈ S, ∃ i ≤ e, x = 2 ^ i := by
    induction e generalizing v with
    | zero => exact ⟨Multiset.replicate v 1, by simp, by simp [cost], fun x hx => ⟨0, by omega, by simpa using (Multiset.mem_replicate.mp hx).2⟩⟩
    | succ e ih =>
      obtain ⟨S, hs, hc, hS⟩ := ih (v / 2)
      let D := S.map (2 * ·)
      have hD (x) (hx : x ∈ D) : ∃ i ≤ e + 1, x = 2 ^ i := by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx; obtain ⟨i, hi, rfl⟩ := hS a ha
        exact ⟨i + 1, by omega, by rw [pow_succ, mul_comm]⟩
      have hDs : D.sum = 2 * (v / 2) := by simpa [D, hs] using Multiset.sum_map_mul_left (s := S) (a := 2) (f := id)
      have hDc : D.card = cost e (v / 2) := by simp [D, hc]
      by_cases hv : v % 2 = 0
      · exact ⟨D, by omega, by simp [cost, hv, hDc], hD⟩
      · exact ⟨1 ::ₘ D, by simp only [Multiset.sum_cons, hDs]; omega, by simp [cost, show v % 2 = 1 by omega, hDc, add_comm],
          fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => ⟨0, by omega, by simp [h]⟩) (hD x)⟩
  have cmul (e : ℕ) (S : Multiset ℕ) (h : ∀ x ∈ S, x = 0 ∨ ∃ i ≤ e, x = 2 ^ i) : cost e S.sum ≤ S.card := by
    induction S using Multiset.induction_on with
    | empty => induction e with | zero => simp [cost] | succ e ih => simpa [cost] using ih (by simp)
    | cons a S ih =>
      have hs := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
      rcases h a (Multiset.mem_cons_self _ _) with rfl | ⟨i, hi, rfl⟩
      · simpa [Multiset.sum_cons] using hs.trans (Nat.le_succ _)
      · rw [Multiset.sum_cons, Multiset.card_cons, add_comm (2 ^ i)]
        exact (cadd e i S.sum hi).trans (Nat.add_le_add_right hs 1)
  have hbin (e r : ℕ) (hr : r < 2 ^ e) : ∃ D ⊆ range e, ∑ i ∈ D, 2 ^ i = r := by
    induction e generalizing r with
    | zero => exact ⟨∅, empty_subset _, by simp [show r = 0 by simpa using hr]⟩
    | succ e ih =>
      by_cases he : r < 2 ^ e
      · obtain ⟨S, hsub, hs⟩ := ih r he; exact ⟨S, hsub.trans (range_mono (by omega)), hs⟩
      · obtain ⟨S, hsub, hs⟩ := ih (r - 2 ^ e) (by rw [pow_succ] at hr; omega)
        have hn : e ∉ S := fun h => Nat.lt_irrefl e (mem_range.mp (hsub h))
        exact ⟨insert e S, insert_subset (mem_range.mpr (by omega)) (hsub.trans (range_mono (by omega))), by rw [sum_insert hn, hs]; omega⟩
  intro k hk
  obtain ⟨e, rfl⟩ : ∃ e, k = e + 2 := ⟨k - 2, by omega⟩
  let M := 3 * 2 ^ e - 1
  have h2M : 2 ^ e < M := by
    have : 0 < (2 : ℕ) ^ e := by positivity
    dsimp only [M]; omega
  have hMpos : 0 < M := lt_of_le_of_lt (Nat.zero_le _) h2M
  let U := (range (2 ^ e)).image fun j => 1 + M * j
  let L := (range e).image fun i => 2 ^ (i + 1)
  let C := U ∪ L
  let A : Set ℕ := {x | M ∣ x} ∪ ↑C
  have huval (j : ℕ) : (1 + M * j) % M = 1 := by
    have : 1 < M := lt_of_le_of_lt (one_le_pow₀ (by decide)) h2M; simp [Nat.mod_eq_of_lt this]
  have hlval {x : ℕ} (hx : x ∈ L) : 1 < x ∧ x ≤ 2 ^ e ∧ ∃ i ≤ e, x = 2 ^ i := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; have he : i + 1 ≤ e := Nat.succ_le_of_lt (mem_range.mp hi)
    exact ⟨Nat.one_lt_two_pow (by omega), Nat.pow_le_pow_right (by decide) he, i + 1, he, rfl⟩
  have huinj : Function.Injective fun j => 1 + M * j := fun _ _ h => Nat.eq_of_mul_eq_mul_left hMpos (by dsimp only at h; omega)
  have hlinj : Function.Injective fun i => (2 : ℕ) ^ (i + 1) :=
    ((pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).comp (strictMono_nat_of_lt_succ fun _ => by omega)).injective
  have hdisj : Disjoint U L := disjoint_left.mpr fun x hx hy => by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx; obtain ⟨h1, h2, _⟩ := hlval hy
    have hm := huval j; rw [Nat.mod_eq_of_lt (h2.trans_lt h2M)] at hm; omega
  have hCcard : C.card = 2 ^ e + e := by
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ huinj, card_image_of_injective _ hlinj, card_range, card_range]
  have hCres {x : ℕ} (hx : x ∈ C) : ∃ i ≤ e, x % M = 2 ^ i := by
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hx; exact ⟨0, Nat.zero_le _, by rw [huval, pow_zero]⟩
    · obtain ⟨_, hup, i, hi, heq⟩ := hlval hx; exact ⟨i, hi, (Nat.mod_eq_of_lt (hup.trans_lt h2M)).trans heq⟩
  have hCpos {x : ℕ} (hx : x ∈ C) : 0 < x % M := by obtain ⟨i, _, hi⟩ := hCres hx; rw [hi]; positivity
  have hpowC {i : ℕ} (hi : i ≤ e) : 2 ^ i ∈ C := by
    cases i with
    | zero => exact mem_union_left _ (mem_image.mpr ⟨0, mem_range.mpr (by positivity), by simp⟩)
    | succ i => exact mem_union_right _ (mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩)
  have hrtot : ∑ x ∈ C, x % M = M - 1 := by
    rw [sum_union hdisj, sum_image huinj.injOn, sum_image hlinj.injOn]
    simp_rw [huval]
    have ht (i) (hi : i ∈ range e) : 2 ^ (i + 1) % M = 2 ^ (i + 1) :=
      Nat.mod_eq_of_lt ((Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt (mem_range.mp hi))).trans_lt h2M)
    rw [sum_congr rfl ht]; simp only [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_id]
    have hlt (m : ℕ) : (∑ i ∈ range m, (2 : ℕ) ^ (i + 1)) + 2 = 2 * 2 ^ m := by
      induction m with | zero => simp | succ m ih => rw [sum_range_succ, pow_succ 2 m]; omega
    have := hlt e; dsimp only [M]; omega
  have hord_up : Erdos338.HasOrder A (e + 2) := Eventually.of_forall fun n => by
    let r := n % M; have hr : r < M := Nat.mod_lt _ hMpos
    obtain ⟨S, hs, hc, hm⟩ := crep e r
    have hsc : cost e r ≤ e + 1 := by
      let p := (2 : ℕ) ^ e; let q := r / p; let u := r % p
      have hpos : 0 < p := by positivity
      have hrepr : q * p + u = r := by simpa [q, u, mul_comm, add_comm] using Nat.mod_add_div r p
      have hq : q ≤ 2 := by
        by_contra! h
        have hm := Nat.mul_le_mul_right p h
        have : r < 3 * p - 1 := hr
        omega
      have hcb := cbnd e q u (Nat.mod_lt _ hpos)
      change cost e (q * p + u) ≤ q + e ∧ (u + 1 < p → cost e (q * p + u) < q + e) at hcb; rw [hrepr] at hcb
      by_cases h : q = 2
      · have hrepr' : 2 * p + u = r := h ▸ hrepr
        have : r < 3 * p - 1 := hr
        have := hcb.2 (by omega); omega
      · omega
    exact ⟨M * (n / M) ::ₘ S, fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => Or.inl (h ▸ dvd_mul_right _ _))
      (fun hx => let ⟨i, hi, h⟩ := hm x hx; Or.inr (h ▸ hpowC hi)), by simp only [Multiset.card_cons, hc]; omega,
      by rw [Multiset.sum_cons, hs, add_comm]; exact Nat.mod_add_div n M⟩
  have hres_up : Erdos338.HasRestrictedOrder A (2 ^ e + e + 1) := by
    filter_upwards [eventually_gt_atTop (∑ x ∈ C, x)] with n hn
    let r := n % M; have hr : r < M := Nat.mod_lt _ hMpos
    let p := (2 : ℕ) ^ e; let a := min (r / 2) (p - 1); let b := r - 2 * a
    have hp : 0 < p := by positivity
    have hb : b ≤ p := by dsimp only [a, b, M, p] at hr ⊢; omega
    obtain ⟨D, hsub, hsum⟩ := hbin e a (by dsimp only [a]; omega)
    let S0 := D.image fun i => 2 ^ (i + 1); let T0 := (range b).image fun j => 1 + M * j
    have hS0 : S0 ⊆ L := image_subset_image hsub; have hT0 : T0 ⊆ U := image_subset_image (range_mono hb)
    have hS0s : ∑ x ∈ S0, x % M = 2 * a :=
      (sum_congr rfl fun x hx => Nat.mod_eq_of_lt ((hlval (hS0 hx)).2.1.trans_lt h2M)).trans <| by
        rw [sum_image hlinj.injOn]; simp_rw [pow_succ, ← sum_mul, hsum, Nat.mul_comm]
    have hT0s : ∑ x ∈ T0, x % M = b := by rw [sum_image huinj.injOn]; simp_rw [huval]; simp
    let S := T0 ∪ S0
    have hSC : S ⊆ C := union_subset_union hT0 hS0
    have hSmod : ∑ x ∈ S, x % M = r := by rw [sum_union (hdisj.mono hT0 hS0), hT0s, hS0s]; dsimp only [a, b]; omega
    let t := ∑ x ∈ S, x
    have ht : t < n := lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hSC fun _ _ _ => Nat.zero_le _) hn
    have hdvd : M ∣ n - t := (Nat.modEq_iff_dvd' ht.le).mp ((hSmod ▸ Nat.ModEq.sum fun x _ => (Nat.mod_mod x M).symm).trans (Nat.mod_mod n M))
    have hnot : n - t ∉ S := fun hs => (hCpos (hSC hs)).ne' (Nat.mod_eq_zero_of_dvd hdvd)
    refine ⟨insert (n - t) S, fun x hx => (mem_insert.mp hx).elim (fun h => Or.inl (h ▸ hdvd)) (fun h => Or.inr (hSC h)),
      by have := card_le_card hSC; rw [hCcard] at this; rw [card_insert_of_notMem hnot]; omega,
      by rw [sum_insert hnot]; change n - t + t = n; omega⟩
  have hlc (r bd : ℕ) : ∃ n ≥ bd, n ≡ r [MOD M] :=
    ⟨r + M * bd, by have := Nat.mul_le_mul_right bd (show 1 ≤ M by omega); simp only [one_mul] at this; omega, by unfold Nat.ModEq; simp⟩
  let B := ∑ x ∈ C, x
  refine ⟨A, le_antisymm (iInf_le_of_le _ (iInf_le_of_le hord_up le_rfl)) (le_iInf₂ fun t ht => ?_), ?_⟩
  · norm_cast; by_contra! hlt
    obtain ⟨N, hN⟩ := eventually_atTop.mp ht
    obtain ⟨n, hn, hmod⟩ := hlc (2 * 2 ^ e - 1) (max N ((e + 1) * B + 1))
    obtain ⟨S, hS, hcard, hsum⟩ := hN n ((le_max_left _ _).trans hn)
    have hnl : (e + 1) * B < n := lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hn)
    obtain ⟨z, hz, hzmod⟩ : ∃ x ∈ S, x % M = 0 := by
      by_contra! hnone
      have hs := Multiset.sum_le_card_nsmul S B fun x hx =>
        single_le_sum (f := id) (fun _ _ => Nat.zero_le _) ((hS x hx).resolve_left fun hd => hnone x hx (Nat.mod_eq_zero_of_dvd hd))
      rw [hsum, nsmul_eq_mul] at hs; exact hnl.not_ge (hs.trans (Nat.mul_le_mul_right _ (by omega : S.card ≤ e + 1)))
    let W := (S.erase z).map (· % M)
    have hwc : W.card ≤ e := by rw [Multiset.card_map]; have := Multiset.card_erase_add_one hz; omega
    have hwm : W.sum ≡ 2 * 2 ^ e - 1 [MOD M] := by
      have ha : (S.map (· % M)).sum ≡ S.sum [MOD M] := by simpa using Nat.ModEq.multisetSum_map (s := S) (g := id) fun x _ => Nat.mod_mod x M
      have he : (S.map (· % M)).sum = W.sum := by conv_lhs => rw [← Multiset.cons_erase hz]; simp [W, hzmod]
      rw [he, hsum] at ha; exact ha.trans hmod
    have hcm := cmul e W fun a ha => by
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
      exact (hS x (Multiset.mem_of_mem_erase hx)).elim (fun hd => Or.inl (Nat.mod_eq_zero_of_dvd hd)) (fun hc => Or.inr (hCres hc))
    have hce : e < cost e W.sum := by
      let p := (2 : ℕ) ^ e; let u := W.sum / M
      have hp : 0 < p := by positivity
      have hM1 : M + 1 = 3 * p := by dsimp only [M, p]; omega
      have hsm : 2 * p - 1 < M := by omega
      have hm : W.sum % M = 2 * p - 1 := by
        change W.sum % M = (2 * p - 1) % M at hwm; simpa only [Nat.mod_eq_of_lt hsm] using hwm
      have hv : W.sum = M * u + (2 * p - 1) := by have := Nat.mod_add_div W.sum M; rw [hm] at this; dsimp only [u]; omega
      have hA : W.sum + u = (3 * u + 1) * p + (p - 1) := by
        rw [hv, show M * u + (2 * p - 1) + u = (M + 1) * u + (2 * p - 1) by ring, hM1, show 2 * p - 1 = p + (p - 1) by omega]; ring
      have hc := cones e W.sum u; rw [hA, show cost e ((3 * u + 1) * p + (p - 1)) = 3 * u + 1 + e from cfull _ _] at hc; omega
    omega
  · rw [show (2 ^ ((e + 2) - 2) + (e + 2) - 1 : ℕ) = 2 ^ e + e + 1 by rw [Nat.add_sub_cancel]; omega]
    refine le_antisymm (iInf_le_of_le _ (iInf_le_of_le hres_up le_rfl)) (le_iInf₂ fun t ht => ?_)
    norm_cast
    obtain ⟨N, hN⟩ := eventually_atTop.mp ht
    obtain ⟨n, hn, hmod⟩ := hlc (M - 1) (max N (B + 1))
    obtain ⟨S, hS, hcard, hsum⟩ := hN n ((le_max_left _ _).trans hn)
    have hnl : B < n := lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hn)
    let Q := S.filter (· ∈ C)
    have hQ : Q ⊆ C := fun _ hx => (mem_filter.mp hx).2
    have hQs : ∑ x ∈ Q, x % M = ∑ x ∈ S, x % M := by
      rw [sum_filter]; refine sum_congr rfl fun x hx => ?_
      by_cases h : x ∈ C; · simp [h]
      · simp [h, Nat.mod_eq_zero_of_dvd ((hS x hx).resolve_right h)]
    have hQm : ∑ x ∈ Q, x % M ≡ M - 1 [MOD M] :=
      hQs ▸ (hsum ▸ Nat.ModEq.sum fun x _ => Nat.mod_mod x M).trans hmod
    have hup : ∑ x ∈ Q, x % M ≤ M - 1 := (sum_le_sum_of_subset_of_nonneg hQ fun _ _ _ => Nat.zero_le _).trans_eq hrtot
    have hqe : ∑ x ∈ Q, x % M = M - 1 := by
      have hlt : M - 1 < M := by omega
      change (∑ x ∈ Q, x % M) % M = (M - 1) % M at hQm
      rwa [Nat.mod_eq_of_lt (hup.trans_lt hlt), Nat.mod_eq_of_lt hlt] at hQm
    have hfull : C ⊆ Q := by
      by_contra hbad; obtain ⟨x, hx, hxQ⟩ := not_subset.mp hbad
      have hle := sum_le_sum_of_subset_of_nonneg (f := (· % M)) (insert_subset hx hQ) fun _ _ _ => Nat.zero_le _
      rw [sum_insert hxQ, hqe, hrtot] at hle; have := hCpos hx; omega
    have hcS : C ⊆ S := hfull.trans (filter_subset _ _)
    have hne : C ≠ S := fun he => hnl.not_ge (by rw [← hsum, ← he])
    have hs := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hcS, hne⟩); rw [hCcard] at hs; exact hs.trans_le hcard
