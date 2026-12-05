import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H3_R1
import Mathlib

/-!
The exact parallel marked prime cannot be reached from a fixed start along
prime shifts whose accumulated odd multiplier stays bounded. On a path with
no additional simple child above a fixed cutoff, the odd multiplier product
divides the core times the product of the small simple primes. An arbitrarily
large parallel mark reached from a bounded root therefore requires an extra
child exceeding every fixed cutoff.
The remaining cases distinguish whether the parallel mark is reachable from
a uniformly bounded start infinitely often.

The bounded-remainder argument follows the author's earlier note #199095,
and the marked factor comes from PR #74287.
-/

open Finset Filter Topology

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H3_R1_H2_R1Aux

lemma shift_ge_two {j : ℕ} (hj : 0 < j) : 2 ≤ 2 ^ j := by
  simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j by omega)

lemma jump_unique {d r s t j k : ℕ} (hs : 0 < s) (ht : 0 < t)
    (hsd : s ≤ d) (htd : t ≤ d)
    (h1 : s + d = 2 ^ j * r) (h2 : t + d = 2 ^ k * r) : j = k := by
  have no_lt (j k s t : ℕ) (hb : 0 < s) (hc : t ≤ d)
      (h1 : s + d = 2 ^ j * r) (h2 : t + d = 2 ^ k * r) : ¬ j < k := by
    intro h
    have hpow : 2 ^ (j + 1) ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hh := Nat.mul_le_mul_right r hpow
    rw [pow_succ, mul_assoc, mul_comm 2 r, ← mul_assoc, ← h1, ← h2] at hh
    omega
  exact le_antisymm (le_of_not_gt (no_lt k j t s ht hsd h2 h1))
    (le_of_not_gt (no_lt j k s t hs htd h1 h2))

theorem no_bounded_remainders (p j r : ℕ → ℕ) (d : ℕ)
    (hprime : ∀ n, (p n).Prime) (hlarge : ∀ n, 2 < p n)
    (hj : ∀ n, 0 < j n) (hshift : ∀ n, p (n + 1) + 1 = 2 ^ j n * p n)
    (hr : ∀ n, 0 < r n ∧ r n ≤ d)
    (hrshift : ∀ n, r (n + 1) + d = 2 ^ j n * r n) : False := by
  have same_jump {u v : ℕ} (h : r u = r v) : j u = j v := by
    apply jump_unique (hr (u + 1)).1 (hr (v + 1)).1
      (hr (u + 1)).2 (hr (v + 1)).2 (hrshift u)
    simpa only [h] using hrshift v
  have same_next {u v : ℕ} (h : r u = r v) : r (u + 1) = r (v + 1) := by
    have hu := hrshift u
    rw [h, same_jump h, ← hrshift v] at hu
    omega
  obtain ⟨i, k, hik, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := r) (t := Set.Icc (1 : ℕ) d) (fun n => ⟨(hr n).1, (hr n).2⟩) (Set.finite_Icc 1 d)
  let t := k - i
  have ht : 0 < t := by dsimp [t]; omega
  have hper (a : ℕ) : r (i + a) = r (i + a + t) := by
    induction a with
    | zero =>
      simpa only [Nat.add_zero, show i + t = k by dsimp [t]; omega] using heq
    | succ a ih =>
      simpa only [Nat.add_succ, Nat.add_right_comm (i + a) t 1] using same_next ih
  have hmul (a b : ℕ) : r (i + a) = r (i + a + t * b) := by
    induction b with
    | zero => simp
    | succ b ih =>
      exact ih.trans (by simpa [Nat.mul_succ, Nat.add_assoc] using hper (a + t * b))
  let : Fact (p i).Prime := ⟨hprime i⟩
  let z (n : ℕ) : ZMod (p i) := p n
  have htwo : (2 : ZMod (p i)) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 (p i)).mp h
    exact (not_le_of_gt (hlarge i)) (Nat.le_of_dvd (by decide) hd)
  have htrans (n : ℕ) : z (n + 1) + 1 = 2 ^ j n * z n := by
    simpa only [z, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      using congrArg (fun m : ℕ => (m : ZMod (p i))) (hshift n)
  have back (a b : ℕ) (h : z (i + a) = z (i + a + t * b)) :
      z i = z (i + t * b) := by
    induction a with
    | zero => simpa using h
    | succ a ih =>
      apply ih
      have hjump := same_jump (hmul a b)
      apply mul_left_cancel₀ (pow_ne_zero (j (i + a)) htwo)
      rw [← htrans (i + a), hjump, ← htrans (i + a + t * b)]
      congr 1
      simpa only [Nat.add_succ, Nat.add_right_comm (i + a) (t * b) 1] using h
  obtain ⟨u, v, huv, hz⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => z (i + t * n)) (fun _ => Set.mem_univ _) (Set.toFinite Set.univ)
  have hpos : 0 < t * (v - u) := Nat.mul_pos ht (by omega)
  have he : z i = z (i + t * (v - u)) := by
    apply back (t * u) (v - u)
    simpa only [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le huv.le] using hz
  have hdvd : p i ∣ p (i + t * (v - u)) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [show (p (i + t * (v - u)) : ZMod (p i)) = z (i + t * (v - u)) from rfl, ← he]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
  have hstrict : StrictMono p := strictMono_nat_of_lt_succ fun n => by
    have hh := Nat.mul_le_mul_right (p n) (shift_ge_two (hj n))
    rw [← hshift n] at hh
    have := hlarge n
    omega
  have hne := (hstrict (show i < i + t * (v - u) by omega)).ne
  exact hne ((Nat.prime_dvd_prime_iff_eq (hprime i) (hprime _)).mp hdvd)

private theorem some_prefix_impossible (p₀ r₀ d : ℕ) :
    ∃ n, ¬ ∃ p j r : ℕ → ℕ, p 0 = p₀ ∧ r 0 = r₀ ∧
      (∀ i ≤ n, (p i).Prime ∧ 2 < p i ∧ 0 < r i ∧ r i ≤ d) ∧
      (∀ i < n, 0 < j i ∧ p (i+1)+1=2^(j i)*p i ∧ r (i+1)+d=2^(j i)*r i) := by
  classical
  by_contra! h
  choose p j r hp₀ hr₀ hp hs using h
  have agree (n m i : ℕ) (hin : i ≤ n) (him : i ≤ m) :
      p n i = p m i ∧ r n i = r m i := by
    induction i with
    | zero => simp [hp₀,hr₀]
    | succ i ih =>
      obtain ⟨hpi,hri⟩ := ih (by omega) (by omega)
      have hn := (hs n i (by omega)).2.2
      have hm := (hs m i (by omega)).2.2
      have hni := (hp n (i+1) hin).2.2
      have hmi := (hp m (i+1) him).2.2
      have hji := jump_unique hni.1 hmi.1 hni.2 hmi.2 hn (by simpa [hri] using hm)
      have hpn := (hs n i (by omega)).2.1
      rw [hpi,hji,← (hs m i (by omega)).2.1] at hpn
      rw [hri,hji,← hm] at hn
      exact ⟨by omega,by omega⟩
  let P (i : ℕ) := p i i
  let J (i : ℕ) := j (i+1) i
  let R (i : ℕ) := r i i
  refine no_bounded_remainders P J R d (fun i => (hp i i le_rfl).1)
    (fun i => (hp i i le_rfl).2.1) (fun i => (hs _ _ (Nat.lt_succ_self i)).1)
    ?_ (fun i => (hp i i le_rfl).2.2) ?_
  · intro i
    have he := (agree i (i+1) i le_rfl (Nat.le_succ _)).1
    simpa only [P,J,he] using (hs (i+1) i (Nat.lt_succ_self _)).2.1
  · intro i
    have he := (agree i (i+1) i le_rfl (Nat.le_succ _)).2
    simpa only [R,J,he] using (hs (i+1) i (Nat.lt_succ_self _)).2.2

theorem bounded_total_jump (p₀ r₀ d B : ℕ) :
    ∃ K, ∀ (p j r : ℕ → ℕ) (L : ℕ), p 0 = p₀ → r 0 = r₀ →
      (∀ i ≤ L, (p i).Prime ∧ 2 < p i ∧ 0 < r i) →
      (∀ i < L, 0 < j i ∧ p (i + 1) + 1 = 2 ^ j i * p i ∧
        r (i + 1) + d = 2 ^ j i * r i) →
      r L ≤ B → (∑ k ∈ range L, j k) ≤ K := by
  obtain ⟨n, hn⟩ := some_prefix_impossible p₀ r₀ d
  refine ⟨(n + B) * (max d B + d), ?_⟩
  intro p j r L hp₀ hr₀ hp hj hB
  have grow (i k : ℕ) (hik : i + k ≤ L) (hi : d < r i) : r i + k ≤ r (i + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hi' := ih (by omega)
      obtain ⟨hjump, _, hs⟩ := hj (i + k) (by omega)
      have h₂ := Nat.mul_le_mul_right (r (i + k)) (shift_ge_two hjump)
      rw [← hs] at h₂
      simpa only [Nat.add_succ] using
        (show r i + (k + 1) ≤ r (i + k + 1) by omega)
  have hL : L < n + B := by
    by_contra! hL
    have hr_le (i : ℕ) (hi : i ≤ n) : r i ≤ d := by
      by_contra! hh
      have hg := grow i (L - i) (by omega) hh
      rw [Nat.add_sub_of_le (by omega : i ≤ L)] at hg
      omega
    apply hn
    exact ⟨p,j,r,hp₀,hr₀,fun i hi => ⟨(hp i (by omega)).1,(hp i (by omega)).2.1,
      (hp i (by omega)).2.2,hr_le i hi⟩,fun i hi => hj i (by omega)⟩

  have hr_le (i : ℕ) (hi : i ≤ L) : r i ≤ max d B := by
    by_cases h : d < r i
    · have hg := grow i (L - i) (by omega) h
      rw [Nat.add_sub_of_le hi] at hg
      exact (show r i ≤ B by omega).trans (le_max_right ..)
    · exact (le_of_not_gt h).trans (le_max_left ..)
  have hsum : (∑ k ∈ range L, j k) ≤ L * (max d B + d) := by
    calc
      _ ≤ ∑ _ ∈ Finset.range L, (max d B + d) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hs := (hj i hi').2.2
        have hri := (hp i hi'.le).2.2
        have h := Nat.mul_le_mul_left (2 ^ j i) hri
        change 2 ^ j i * 1 ≤ _ at h
        rw [mul_one, ← hs] at h
        exact Nat.lt_two_pow_self.le.trans (h.trans (Nat.add_le_add_right (hr_le _ (by omega)) d))
      _ = _ := by simp
  exact hsum.trans (Nat.mul_le_mul_right _ hL.le)

lemma chain_size (p j : ℕ → ℕ) (L : ℕ) (hstart : 2 ≤ p 0)
    (hj : ∀ n < L, 0 < j n)
    (hp : ∀ n < L, p (n + 1) + 1 = 2 ^ j n * p n) :
    2 ^ (∑ k ∈ range L, j k) + 1 ≤ p L ∧ p L ≤ p 0 * 2 ^ (∑ k ∈ range L, j k) := by
  induction L with
  | zero => simpa using hstart
  | succ L ih =>
    have he := hp L (Nat.lt_succ_self _)
    obtain ⟨hlo, hhi⟩ := ih
      (fun n hn => hj n (Nat.lt_trans hn (Nat.lt_succ_self _)))
      (fun n hn => hp n (Nat.lt_trans hn (Nat.lt_succ_self _)))
    have hpow := shift_ge_two (hj L (Nat.lt_succ_self _))
    have hl : 2 ^ (∑ k ∈ range L, j k) * 2 ^ j L + 2 ≤ p (L + 1) + 1 := by
      calc
        _ ≤ 2 ^ (∑ k ∈ range L, j k) * 2 ^ j L + 2 ^ j L := Nat.add_le_add_left hpow _
        _ = 2 ^ j L * (2 ^ (∑ k ∈ range L, j k) + 1) := by ring
        _ ≤ 2 ^ j L * p L := Nat.mul_le_mul_left _ hlo
        _ = _ := he.symm
    have hu : p (L + 1) + 1 ≤ p 0 * (2 ^ (∑ k ∈ range L, j k) * 2 ^ j L) := by
      calc
        _ = 2 ^ j L * p L := he
        _ ≤ 2 ^ j L * (p 0 * 2 ^ (∑ k ∈ range L, j k)) := Nat.mul_le_mul_left _ hhi
        _ = _ := by ring
    rw [show (∑ i ∈ range (L+1), j i) = (∑ k ∈ range L, j k) + j L from Finset.sum_range_succ _ _, pow_add]
    exact ⟨by omega, by omega⟩


lemma odd_finset_prod {ι : Type*} {I : Finset ι} {p : ι → ℕ}
    (hp : ∀ i ∈ I, Odd (p i)) : Odd (∏ i ∈ I, p i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [prod_insert hi]
    exact (hp i (mem_insert_self i I)).mul (ih fun j hj => hp j (mem_insert_of_mem hj))

private theorem bounded_weighted_remainders (d C : ℕ) :
    ∀ (W P : ℕ), ∃ K, ∀ (p j w r : ℕ → ℕ) (L : ℕ), p 0 ≤ P →
      (∀ i ≤ L, (p i).Prime ∧ 2 < p i ∧ 0 < r i ∧ r i ≤ C) →
      (∀ i < L, 0 < j i ∧ 0 < w i ∧
        p (i+1)+1 = 2^(j i)*w i*p i ∧ r (i+1)+d = 2^(j i)*w i*r i) →
      (∏ i ∈ range L, w i) ≤ W → (∑ k ∈ range L, j k) ≤ K := by
  classical
  intro W
  induction W using Nat.strong_induction_on with
  | h W ih =>
    intro P
    let U := (range (P+1)).product (range (C+1))
    let f (z : ℕ × ℕ) := Classical.choose (bounded_total_jump z.1 z.2 d C)
    let K₀ := U.sup f
    let P' := (C+d)*P*2^K₀
    have hb : ∀ h < W, ∃ K, ∀ (p j w r : ℕ → ℕ) (L : ℕ), p 0 ≤ P' →
        (∀ i ≤ L, (p i).Prime ∧ 2 < p i ∧ 0 < r i ∧ r i ≤ C) →
        (∀ i < L, 0 < j i ∧ 0 < w i ∧
          p (i+1)+1 = 2^(j i)*w i*p i ∧ r (i+1)+d = 2^(j i)*w i*r i) →
        (∏ i ∈ range L, w i) ≤ h → (∑ k ∈ range L, j k) ≤ K := fun h hh => ih h hh P'
    let g (h : ℕ) := if hh : h < W then Classical.choose (hb h hh) else 0
    refine ⟨K₀ + (C+d) + (range W).sup g, ?_⟩
    intro p j w r L hp₀ hp hstep hw
    have hprefix (i : ℕ) (hi : i ≤ L) (hpure : ∀ k < i, w k = 1) :
        (∑ k ∈ range i, j k) ≤ K₀ := by
      have hle : (∑ k ∈ range i, j k) ≤ f (p 0,r 0) := Classical.choose_spec
        (bounded_total_jump (p 0) (r 0) d C) p j r i rfl rfl
        (fun k hk => ⟨(hp k (hk.trans hi)).1,(hp k (hk.trans hi)).2.1,(hp k (hk.trans hi)).2.2.1⟩)
        (fun k hk => by
          obtain ⟨hjk,_,hx,hy⟩ := hstep k (hk.trans_le hi)
          rw [hpure k hk, mul_one] at hx hy
          exact ⟨hjk,hx,hy⟩) (hp i hi).2.2.2
      have hmem : (p 0,r 0) ∈ U := Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp₀),
          Finset.mem_range.mpr (Nat.lt_succ_of_le ((hp 0 (Nat.zero_le _)).2.2.2))⟩
      exact hle.trans (Finset.le_sup (f := f) hmem)
    by_cases hex : ∃ i < L, 1 < w i
    · let k := Nat.find hex
      have hk : k < L ∧ 1 < w k := Nat.find_spec hex
      have hbefore (i : ℕ) (hi : i < k) : w i = 1 := by
        have hpos := (hstep i (hi.trans hk.1)).2.1
        have hh := Nat.find_min hex hi
        exact (show w i = 1 by
          by_contra! hne
          exact hh ⟨hi.trans hk.1, by omega⟩)
      have hK := hprefix k hk.1.le hbefore
      have hsize := (chain_size p j k (hp 0 (Nat.zero_le _)).2.1.le
        (fun n hn => (hstep n (hn.trans hk.1)).1)
        (fun n hn => by simpa [hbefore n hn] using (hstep n (hn.trans hk.1)).2.2.1)).2
      have hpk : p k ≤ P*2^K₀ := (hsize.trans (Nat.mul_le_mul_right _ hp₀)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hK))
      obtain ⟨hkJ,hkw,hpkNext,hrkNext⟩ := hstep k hk.1
      have hmult : 2^(j k)*w k ≤ C+d := by
        have hrpos := (hp k hk.1.le).2.2.1
        calc
          _ ≤ (2^(j k)*w k)*r k := by simpa using Nat.mul_le_mul_left (2^(j k)*w k) hrpos
          _ = r (k+1)+d := hrkNext.symm
          _ ≤ C+d := Nat.add_le_add_right (hp _ (Nat.succ_le_of_lt hk.1)).2.2.2 d
      have hJk : j k ≤ C+d := (Nat.lt_two_pow_self (n := j k)).le.trans (by
        have h := Nat.mul_le_mul_left (2^(j k)) hkw
        simpa using h.trans hmult)
      have hP' : p (k+1) ≤ P' := calc
        _ ≤ p (k+1)+1 := Nat.le_succ _
        _ = 2^(j k)*w k*p k := hpkNext
        _ ≤ (C+d)*(P*2^K₀) := Nat.mul_le_mul hmult hpk
        _ = P' := by simp [P',mul_assoc]
      let M := L-(k+1)
      have hLM : k+1+M=L := Nat.add_sub_of_le (Nat.succ_le_of_lt hk.1)
      let w' (i : ℕ) := w (k+1+i)
      let W' := ∏ i ∈ range M, w' i
      have hW'pos : 0 < W' := Finset.prod_pos (fun i hi =>
        (hstep _ (by have := Finset.mem_range.mp hi; omega)).2.1)
      have hprefixProd : (∏ i ∈ range (k+1), w i) = w k := by
        rw [Finset.prod_range_succ, Finset.prod_eq_one (fun i hi => hbefore _ (Finset.mem_range.mp hi)),one_mul]
      have hW' : W' < W := by
        rw [← hLM,Finset.prod_range_add,hprefixProd] at hw
        change w k * W' ≤ W at hw
        have h := Nat.mul_le_mul_right W' (show 2 ≤ w k from hk.2)
        exact (by omega : W' < 2*W').trans_le (h.trans hw)
      have hsuf : (∑ i ∈ range M, j (k+1+i)) ≤ g W' := by
        simp only [g,dif_pos hW']
        exact Classical.choose_spec (hb W' hW') (fun i => p (k+1+i))
          (fun i => j (k+1+i)) w' (fun i => r (k+1+i)) M (by simpa using hP')
          (fun i hi => hp _ (by omega))
          (fun i hi => by simpa [w',Nat.add_assoc] using hstep (k+1+i) (by omega))
          le_rfl
      have hgs : g W' ≤ (range W).sup g := Finset.le_sup (f := g) (Finset.mem_range.mpr hW')
      have hsum : (∑ k ∈ range L, j k) = (∑ k ∈ range k, j k) + j k +
          (∑ i ∈ range M, j (k+1+i)) := by
        rw [← hLM]
        simp only [Finset.sum_range_add j (k+1) M,Finset.sum_range_succ j k]
      omega
    · have h := hprefix L le_rfl (fun i hi => by
        have hpw := (hstep i hi).2.1
        by_contra! hn
        exact hex ⟨i,hi,by omega⟩)
      omega




private lemma weighted_chain_size (p j w : ℕ → ℕ) (L : ℕ) (hp : 2 ≤ p 0)
    (hstep : ∀ i < L, 0 < j i ∧ 0 < w i ∧ p (i+1)+1 = 2^(j i)*w i*p i) :
    2^((∑ k ∈ range L, j k))+1 ≤ p L ∧
      p L ≤ p 0 * 2^((∑ k ∈ range L, j k)) * ∏ i ∈ range L, w i := by
  induction L with
  | zero => simpa using hp
  | succ L ih =>
    obtain ⟨hlo,hhi⟩ := ih (fun i hi => hstep i (hi.trans (Nat.lt_succ_self _)))
    obtain ⟨hj,hw,he⟩ := hstep L (Nat.lt_succ_self _)
    let Q := 2^((∑ k ∈ range L, j k))
    let q := 2^(j L)
    let W := ∏ i ∈ range L, w i
    change Q+1 ≤ p L at hlo
    change p L ≤ p 0*Q*W at hhi
    have hq : 2 ≤ q := by
      simpa [q] using Nat.pow_le_pow_right (by decide : 0 < 2) hj
    have hlow : Q*q+2 ≤ p (L+1)+1 := calc
      _ ≤ q*(Q+1) := by rw [mul_add,mul_one,mul_comm q Q]; omega
      _ ≤ (q*w L)*(Q+1) := Nat.mul_le_mul_right _ (by
        simpa using Nat.mul_le_mul_left q hw)
      _ ≤ (q*w L)*p L := Nat.mul_le_mul_left _ hlo
      _ = _ := he.symm
    have hhigh : p (L+1)+1 ≤ p 0*(Q*q)*(W*w L) := calc
      _ = (q*w L)*p L := he
      _ ≤ (q*w L)*(p 0*Q*W) := Nat.mul_le_mul_left _ hhi
      _ = _ := by ring
    rw [show (∑ i ∈ range (L+1), j i) = (∑ k ∈ range L, j k) + j L from sum_range_succ _ _,
      pow_add,prod_range_succ]
    exact ⟨show Q*q+1 ≤ p (L+1) by omega,show p (L+1) ≤ p 0*(Q*q)*(W*w L) by omega⟩

/-- The affine dyadic endpoint obstruction survives a bounded product of odd
multipliers anywhere on the path. The binary jumps are independent. -/
theorem bounded_odd_weight_affine_endpoint (p₀ d B W : ℕ) (hd : 0 < d) (hB : 0 < B) :
    ∃ K, ∀ (p j w : ℕ → ℕ) (L a : ℕ), p 0 ≤ p₀ →
      (∀ i ≤ L, (p i).Prime ∧ 2 < p i) →
      (∀ i < L, 0 < j i ∧ 0 < w i ∧ p (i+1)+1 = 2^(j i)*w i*p i) →
      (∏ i ∈ range L, w i) ≤ W →
      d*p L = 2^a+B → a ≤ K := by
  classical
  let D := 2^B*d
  let C := 2^B * max d B * W
  let f (u : ℕ) := Classical.choose (bounded_weighted_remainders (D*u) C W p₀)
  refine ⟨D*p₀*W + (range (W+1)).sup f, ?_⟩
  intro p j w L a hp₀ hp hs hw hEq
  let J := (∑ k ∈ range L, j k)
  let U (i : ℕ) := ∏ k ∈ range i, w k
  let u := U L
  have hu : u ≤ W := hw
  have hup : 0 < u := Finset.prod_pos (fun i hi => (hs i (mem_range.mp hi)).2.1)
  obtain ⟨hlo,hhi⟩ := weighted_chain_size p j w L (hp 0 (Nat.zero_le L)).2.le hs
  change 2^J+1 ≤ p L at hlo
  change p L ≤ p 0 * 2^J * u at hhi
  have hdp : p L ≤ d*p L := by simpa using Nat.mul_le_mul_right (p L) hd
  have hpow : (2 : ℕ)^a+B ≤ 2^(a+B) := by
    have haux : B ≤ 2^B-1 := by have := Nat.lt_two_pow_self (n := B); omega
    rw [pow_add]
    have h : 2^a + (2^B-1) ≤ 2^a * 2^B := by
      have hp : 1 ≤ (2 : ℕ)^a := Nat.two_pow_pos a
      have hb : (2 : ℕ)^B = 1 + (2^B-1) := by have := Nat.two_pow_pos B; omega
      conv_rhs => rw [hb, mul_add, mul_one]
      simpa using Nat.mul_le_mul_right (2^B-1) hp
    exact (Nat.add_le_add_left haux _).trans h
  have hJ : J ≤ a+B := by
    by_contra! h
    have hgt := Nat.pow_lt_pow_right (by decide : 1 < 2) h
    omega
  let E := a+B-J
  have hE : E+J = a+B := Nat.sub_add_cancel hJ
  have hEq' : D*p L = 2^E*2^J + 2^B*B := by
    dsimp only [D]
    rw [mul_assoc,hEq,mul_add,← pow_add (2 : ℕ) B a,← pow_add (2 : ℕ) E J,
      hE,Nat.add_comm a B]
  have hpowBound : 2^E ≤ D*p₀*W := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos J)
    have hh : p L ≤ p₀ * 2^J * W :=
      hhi.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ hp₀) hu)
    have h := Nat.mul_le_mul_left D hh
    rw [hEq'] at h
    have hr : D * (p₀ * 2^J * W) = D*p₀*W*2^J := by ring
    rw [hr] at h
    omega
  have heBound := Nat.lt_two_pow_self.le.trans hpowBound
  let R (i : ℕ) : ℤ := (D*u : ℕ) * (p i : ℤ) - (2 : ℤ)^E * 2^((∑ k ∈ range i, j k)) * (U i : ℤ)
  have hRend : R L = (2^B*B*u : ℕ) := by
    have heq : (D : ℤ)*p L = (2 : ℤ)^E * 2^J + 2^B*B := by exact_mod_cast hEq'
    simp only [R,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    change (D : ℤ) * u * p L - (2 : ℤ)^E*2^J*u = (2 : ℤ)^B*B*u
    linear_combination (u : ℤ) * heq
  have hRstep (i : ℕ) (hi : i < L) :
      R (i+1)+(D*u : ℕ) = (2 : ℤ)^(j i)*w i*R i := by
    have heq : (p (i+1) : ℤ)+1 = (2 : ℤ)^(j i)*w i*p i := by
      exact_mod_cast (hs i hi).2.2
    have hprod : U (i+1) = U i * w i := prod_range_succ _ _
    simp only [R,hprod,show (∑ k ∈ range (i+1), j k)=(∑ k ∈ range i, j k)+j i from sum_range_succ _ _,
      pow_add,Nat.cast_mul]
    linear_combination ((D : ℤ)*u) * heq
  have hdC : D*u ≤ C := calc
    _ ≤ 2^B * max d B * u := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (le_max_left ..))
    _ ≤ _ := Nat.mul_le_mul_left _ hu
  have hBC : 2^B*B*u ≤ C := calc
    _ ≤ 2^B * max d B * u := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (le_max_right ..))
    _ ≤ _ := Nat.mul_le_mul_left _ hu
  have hRcontrol (i : ℕ) (hi : i ≤ L) : 0 < R i ∧ R i ≤ C := by
    induction hi using Nat.decreasingInduction with
    | self =>
      rw [hRend]
      exact ⟨by exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos B) hB) hup, by exact_mod_cast hBC⟩
    | of_succ i hi ih =>
      have hiL : i < L := by omega
      have heq := hRstep i hiL
      have hmul : (2 : ℤ) ≤ (2 : ℤ)^(j i)*w i := by
        have hj := (hs i hiL).1
        have hw := (hs i hiL).2.1
        have h1 : 2 ≤ (2 : ℕ)^(j i) := by
          simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hj
        exact_mod_cast h1.trans (show (2 : ℕ)^(j i) ≤ (2 : ℕ)^(j i)*w i by
          simpa using Nat.mul_le_mul_left ((2 : ℕ)^(j i)) hw)
      have hdC' : ((D*u : ℕ) : ℤ) ≤ C := by exact_mod_cast hdC
      constructor
      · by_contra! ho
        have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (2 : ℤ)^(j i)*w i by omega) ho
        omega
      · by_contra! ho
        have hh := mul_le_mul_of_nonneg_right hmul (show 0 ≤ R i by omega)
        omega
  let r (i : ℕ) := (R i).toNat
  have hr (i : ℕ) (hi : i ≤ L) : (r i : ℤ) = R i := Int.toNat_of_nonneg (hRcontrol i hi).1.le
  have hK : J ≤ f u := Classical.choose_spec (bounded_weighted_remainders (D*u) C W p₀)
    p j w r L hp₀ (fun i hi => by
      have hh := hRcontrol i hi
      rw [← hr i hi] at hh
      exact ⟨(hp i hi).1,(hp i hi).2,by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩)
    (fun i hi => by
      obtain ⟨hj,hw,hp⟩ := hs i hi
      have hh := hRstep i hi
      rw [← hr i hi.le, ← hr (i+1) (Nat.succ_le_of_lt hi)] at hh
      exact ⟨hj,hw,hp,by exact_mod_cast hh⟩) hw
  have hFu : f u ≤ (range (W+1)).sup f :=
    Finset.le_sup (f := f) (mem_range.mpr (Nat.lt_succ_of_le hu))
  omega





private lemma simple_square_not_dvd_balance {S : Finset ℕ} {c n K e : ℕ}
    (_hc : 0 < c) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : K * (∏ p ∈ S, (1+p)) = 2^e*c*(∏ p ∈ S, p))
    (hn : n ∈ S) (q : ℕ) (hq : q ∈ S) :
    ¬ q^2 ∣ 1+n := by
  intro hh
  obtain ⟨hqp,hq2,hqc⟩ := hS q hq
  have hright : q^2 ∣ (2^e*c)*(∏ p ∈ S, p) := by
    rw [← hbal]
    exact (hh.trans (Finset.dvd_prod_of_mem (fun p => 1+p) hn)).mul_left K
  have hcop2 : q.Coprime (2^e) := (hqp.coprime_iff_not_dvd.mpr (fun h =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h))).pow_right _
  have hcopc : q.Coprime c := hqp.coprime_iff_not_dvd.mpr hqc
  have hprod : q^2 ∣ (∏ p ∈ S, p) :=
    ((hcop2.mul_right hcopc).pow_left _).dvd_of_dvd_mul_left hright
  change q^2 ∣ ∏ p ∈ S, id p at hprod
  rw [← Finset.mul_prod_erase S id hq, pow_two] at hprod
  have hqprod : q ∣ ∏ p ∈ S.erase q, p := Nat.dvd_of_mul_dvd_mul_left hqp.pos hprod
  obtain ⟨r,hr,hrd⟩ := (hqp.prime.dvd_finsetProd_iff id).mp hqprod
  exact (Finset.mem_erase.mp hr).1
    ((Nat.prime_dvd_prime_iff_eq hqp (hS _ (Finset.mem_of_mem_erase hr)).1).mp hrd).symm

private lemma cut_path_weight_dvd_core {S : Finset ℕ} {c K e M : ℕ}
    (hc : 0 < c) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : K * (∏ p ∈ S, (1+p)) = 2^e*c*(∏ p ∈ S, p))
    (p j w : ℕ → ℕ) (L : ℕ)
    (hp : ∀ i ≤ L, p i ∈ S)
    (hstep : ∀ i < L, 0 < j i ∧ Odd (w i) ∧ p (i+1)+1 = 2^(j i)*w i*p i)
    (hsole : ∀ i < L, ∀ q ∈ S, M < q → q ∣ p (i+1)+1 → p i = q) :
    (∏ i ∈ range L, w i) ∣ c * (∏ q ∈ S.filter (fun q => q ≤ M), q) := by
  let U := ∏ i ∈ range L, w i
  have hstrict (i : ℕ) (hi : i < L) : p i < p (i+1) := by
    obtain ⟨hj,hw,he⟩ := hstep i hi
    have hp2 := (hS _ (hp i hi.le)).1.two_le
    have ht : 2 ≤ 2^(j i)*w i := calc
      _ ≤ (2 : ℕ)^(j i) := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hj
      _ ≤ _ := by simpa using Nat.mul_le_mul_left ((2 : ℕ)^(j i)) hw.pos
    have h := Nat.mul_le_mul_right (p i) ht
    omega
  have hinj : Set.InjOn (fun i : ℕ => p (i+1)) (range L : Set ℕ) := by
    intro i hi l hl he
    have hil : i < L := Finset.mem_range.mp hi
    have hll : l < L := Finset.mem_range.mp hl
    have mono (a b : ℕ) (ha : a ≤ b) (hb : b ≤ L) : p a ≤ p b := by
      induction ha with
      | refl => rfl
      | step h ih => exact (ih (by omega)).trans ((hstrict _ (by omega)).le)
    change p (i+1) = p (l+1) at he
    by_contra! h
    rcases lt_or_gt_of_ne h with h | h
    · have hh := mono (i+2) (l+1) (by omega) (by omega)
      rw [← he] at hh
      exact (hstrict (i+1) (by omega)).not_ge hh
    · have hh := mono (l+2) (i+1) (by omega) (by omega)
      rw [he] at hh
      exact (hstrict (l+1) (by omega)).not_ge hh
  have hUD : U ∣ ∏ q ∈ S, (1+q) := by
    calc
      U ∣ ∏ i ∈ range L, (1+p (i+1)) := Finset.prod_dvd_prod_of_dvd w (fun i => 1+p (i+1)) (by
        intro i hi
        rw [Nat.add_comm 1, (hstep i (mem_range.mp hi)).2.2]
        exact (dvd_mul_left (w i) (2^j i)).mul_right (p i))
      _ = ∏ q ∈ (range L).image (fun i => p (i+1)), (1+q) :=
        (Finset.prod_image (fun _ hi _ hl h => hinj hi hl h)).symm
      _ ∣ ∏ q ∈ S, (1+q) := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1+q) (by
        intro q hq
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
        exact hp _ (Nat.succ_le_of_lt (mem_range.mp hi)))
  have hodd : Odd U := odd_finset_prod (fun i hi => (hstep i (mem_range.mp hi)).2.1)
  have htwo : U.Coprime (2^e) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat).symm).pow_right _
  let A := S.filter (fun q => q ≤ M)
  let T := S.filter (fun q => ¬q ≤ M)
  have hcop : U.Coprime (∏ q ∈ T, q) := by
    apply Nat.coprime_of_dvd
    intro q hq hu hprod
    obtain ⟨k,hk,hqd⟩ := (hq.prime.dvd_finsetProd_iff id).mp hprod
    obtain ⟨hkS,hkM⟩ := mem_filter.mp hk
    have heq := (Nat.prime_dvd_prime_iff_eq hq (hS k hkS).1).mp hqd
    subst k
    obtain ⟨i,hi,hqw⟩ := (hq.prime.dvd_finsetProd_iff w).mp hu
    have hli := mem_range.mp hi
    have hs := (hstep i hli).2.2
    have hdvd : q ∣ p (i+1)+1 := by
      rw [hs,mul_assoc]
      exact (dvd_mul_of_dvd_left hqw _).mul_left _
    have he := hsole i hli q hkS (lt_of_not_ge hkM) hdvd
    have hsq : q^2 ∣ 1+p (i+1) := by
      rw [Nat.add_comm,hs,he,mul_assoc,pow_two]
      exact (mul_dvd_mul hqw (dvd_refl q)).mul_left _
    exact simple_square_not_dvd_balance hc hS hbal (hp _ (Nat.succ_le_of_lt hli)) q hkS hsq
  have hR : U ∣ (2^e*c)*(∏ q ∈ S, q) := by rw [← hbal]; exact hUD.mul_left _
  apply htwo.dvd_of_dvd_mul_left
  apply hcop.dvd_of_dvd_mul_right
  rw [mul_assoc (2^e)]
  change U ∣ 2^e*((c*(∏ q ∈ A,q))*(∏ q ∈ T,q))
  rw [mul_assoc c, ← mul_assoc (2^e)]
  dsimp only [A,T]
  rw [Finset.prod_filter_mul_prod_filter_not]
  exact hR

/-- Fixed small extra children can be absorbed into the odd weight.
A path to a sufficiently large parallel mark must have an extra simple
child exceeding any prescribed cutoff. -/
theorem parallel_mark_forces_large_extra_child (B M d : ℕ) (hd : 0 < d) (c : ℕ) (hc : 0 < c) :
    ∃ A, ∀ (S : Finset ℕ) (K e : ℕ),
      (∀ p ∈ S, p.Prime ∧ 2 < p ∧ ¬ p ∣ c) →
      K * (∏ p ∈ S, (1+p)) = 2^e*c*(∏ p ∈ S, p) →
      ∀ (p j w : ℕ → ℕ) (L a : ℕ), p 0 ≤ B → A < a →
      (∀ i ≤ L, p i ∈ S) →
      (∀ i < L, 0 < j i ∧ Odd (w i) ∧ p (i+1)+1 = 2^(j i)*w i*p i) →
      d * p L = 2^a+1 →
      ∃ i < L, ∃ q ∈ S, M < q ∧ q ≠ p i ∧ q ∣ p (i+1)+1 := by
  classical
  let V := (M+1)^(M+1)
  obtain ⟨A,hA⟩ := bounded_odd_weight_affine_endpoint B d 1 (c*V) hd (by decide)
  refine ⟨A, ?_⟩
  intro S K e hS hbal p j w L a hM ha hp hstep hEq
  by_contra! h
  have hdvd := cut_path_weight_dvd_core (M := M) hc
    (fun p hp => ⟨(hS p hp).1,ne_of_gt (hS p hp).2.1,(hS p hp).2.2⟩)
    hbal p j w L hp hstep (fun i hi q hq hMq hdiv => by
      by_contra! hn
      exact h i hi q hq hMq (Ne.symm hn) hdiv)
  let T := S.filter (fun q => q ≤ M)
  have hprod : (∏ q ∈ T, q) ≤ V := calc
    _ ≤ ∏ _ ∈ T, (M+1) := by
      apply Finset.prod_le_prod
      · intro q hq
        exact Nat.zero_le _
      · intro q hq
        exact Nat.le_succ_of_le (mem_filter.mp hq).2
    _ = (M+1)^T.card := by simp
    _ ≤ V := Nat.pow_le_pow_right (Nat.zero_lt_succ _) (by
      have hsub : T ⊆ range (M+1) := fun q hq =>
        mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hq).2)
      simpa using Finset.card_le_card hsub)
  have htpos : 0 < ∏ q ∈ T, q := Finset.prod_pos (fun q hq => (hS q (mem_filter.mp hq).1).1.pos)
  exact ha.not_ge (hA p j w L a hM (fun i hi => ⟨(hS _ (hp i hi)).1,(hS _ (hp i hi)).2.1⟩)
    (fun i hi => ⟨(hstep i hi).1,(hstep i hi).2.1.pos,(hstep i hi).2.2⟩)
    ((Nat.le_of_dvd (Nat.mul_pos hc htpos) hdvd).trans (Nat.mul_le_mul_left c hprod)) hEq)



end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H3_R1_H2_R1Aux

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H3_R1_H2_R1

open Classical in
def H1 : Prop :=
  let F (T : Finset ℕ) (v B : ℕ) (k : Option ℕ) :=
    ∃ (P J W : ℕ → ℕ) (N : ℕ), P 0 ≤ B ∧ P N = v ∧ (∀ i ≤ N, P i ∈ T) ∧
      (∀ i < N, 0 < J i ∧ Odd (W i) ∧ P (i+1)+1 = 2^(J i)*W i*P i) ∧
      ∀ M ∈ k, ∃ i < N, ∃ z ∈ T, M < z ∧ z ≠ P i ∧ z ∣ P (i+1)+1
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  ∀ (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (p r : ℕ → ℕ) (L : Set ℕ),
    Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    (∀ n, let b := 2^(a n)*c
      let u := σ b
      5 ≤ a n ∧ 4 ≤ (S n).card ∧ S n ⊆ Finset.Icc 3 u ∧
      (∀ q ∈ S n, q.Prime ∧ ¬q ∣ b) ∧ u*(∏ q ∈ S n, (1+q)) = (2*b)*(∏ q ∈ S n, q) ∧
      p n ∈ S n ∧ r n ∈ S n ∧ p n ≠ r n ∧ p n*r n ∣ 2^(a n)+1 ∧ 3 < p n ∧ 3 < r n ∧
      1 < ordCompl[2] (1+p n) ∧ 1 < ordCompl[2] (1+r n) ∧
      (¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c)) →
    (∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L) →
    Tendsto (fun K : ℕ => ∏ q ∈ (Finset.range (2^K)).filter (· ∈ L), ((q:ℝ)+1)/q)
        atTop (𝓝 (2*(c:ℝ)/(σ c:ℝ))) →
    (∃ t ∈ c.primeFactors, ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L →
        (σ c*(∏ q ∈ D, (1+q))).factorization t < c.factorization t) →
    (∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
        L = (D : Set ℕ) ∪ {q | ∃ i ∈ I, q ∈ Set.range (Q i)} ∧
        (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
        (∀ i ∈ I, ∀ n : ℕ, 0 < e i n ∧ Q i (n+1)+1 = 2^(e i n)*Q i n)) →

  (∃u q b:ℕ,q.Prime∧Odd q∧u≠1∧b=2^u*q∧
  (∀n,2^(a n)+1=p n*r n*(2^b+1)∧∃l:ℕ,l.Prime∧Odd l∧2^b+1<l∧a n=b*l)∧
  (∀ᶠ n in atTop,∃l:ℕ,l.Prime∧Odd l∧2^b+1<l∧a n=b*l∧
  (2^(2^u*l)+1=(2^(2^u)+1)*p n∨2^(2^u*l)+1=(2^(2^u)+1)*r n))∧
  (∃B,∀M,∃ᶠ n in atTop,∃l v:ℕ,a n=b*l∧(v=p n∨v=r n)∧(2^(2^u)+1)*v=2^(2^u*l)+1∧F (S n) v B (some M)))→¬Tendsto (fun n=>min (p n) (r n)) atTop atTop

open Classical in
def H2 : Prop :=
  let F (T : Finset ℕ) (v B : ℕ) (k : Option ℕ) :=
    ∃ (P J W : ℕ → ℕ) (N : ℕ), P 0 ≤ B ∧ P N = v ∧ (∀ i ≤ N, P i ∈ T) ∧
      (∀ i < N, 0 < J i ∧ Odd (W i) ∧ P (i+1)+1 = 2^(J i)*W i*P i) ∧
      ∀ M ∈ k, ∃ i < N, ∃ z ∈ T, M < z ∧ z ≠ P i ∧ z ∣ P (i+1)+1
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  ∀ (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (p r : ℕ → ℕ) (L : Set ℕ),
    Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    (∀ n, let b := 2^(a n)*c
      let u := σ b
      5 ≤ a n ∧ 4 ≤ (S n).card ∧ S n ⊆ Finset.Icc 3 u ∧
      (∀ q ∈ S n, q.Prime ∧ ¬q ∣ b) ∧ u*(∏ q ∈ S n, (1+q)) = (2*b)*(∏ q ∈ S n, q) ∧
      p n ∈ S n ∧ r n ∈ S n ∧ p n ≠ r n ∧ p n*r n ∣ 2^(a n)+1 ∧ 3 < p n ∧ 3 < r n ∧
      1 < ordCompl[2] (1+p n) ∧ 1 < ordCompl[2] (1+r n) ∧
      (¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c)) →
    (∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L) →
    Tendsto (fun K : ℕ => ∏ q ∈ (Finset.range (2^K)).filter (· ∈ L), ((q:ℝ)+1)/q)
        atTop (𝓝 (2*(c:ℝ)/(σ c:ℝ))) →
    (∃ t ∈ c.primeFactors, ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L →
        (σ c*(∏ q ∈ D, (1+q))).factorization t < c.factorization t) →
    (∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
        L = (D : Set ℕ) ∪ {q | ∃ i ∈ I, q ∈ Set.range (Q i)} ∧
        (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
        (∀ i ∈ I, ∀ n : ℕ, 0 < e i n ∧ Q i (n+1)+1 = 2^(e i n)*Q i n)) →

  (∃u q b:ℕ,q.Prime∧Odd q∧u≠1∧b=2^u*q∧
  (∀n,2^(a n)+1=p n*r n*(2^b+1)∧∃l:ℕ,l.Prime∧Odd l∧2^b+1<l∧a n=b*l)∧
  (∀ᶠ n in atTop,∃l:ℕ,l.Prime∧Odd l∧2^b+1<l∧a n=b*l∧
  (2^(2^u*l)+1=(2^(2^u)+1)*p n∨2^(2^u*l)+1=(2^(2^u)+1)*r n))∧
  (∀B,∀ᶠ n in atTop,¬(∃l v:ℕ,a n=b*l∧(v=p n∨v=r n)∧(2^(2^u)+1)*v=2^(2^u*l)+1∧F (S n) v B none)))→¬Tendsto (fun n=>min (p n) (r n)) atTop atTop

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H3_R1.H2 := by
  intro hpos hneg c a S p r L hc hpow hGood hStable hLim hDebt hChains
    ⟨u,q,b,hq,ho,hu,hb,hSeed,hParallel⟩ hGrow
  let F (T : Finset ℕ) (v B : ℕ) (k : Option ℕ) := ∃ (P J W : ℕ → ℕ) (N : ℕ),
    P 0 ≤ B ∧ P N = v ∧ (∀ i ≤ N, P i ∈ T) ∧
    (∀ i < N, 0 < J i ∧ Odd (W i) ∧ P (i+1)+1 = 2^(J i)*W i*P i) ∧
    ∀ M ∈ k, ∃ i < N, ∃ z ∈ T, M < z ∧ z ≠ P i ∧ z ∣ P (i+1)+1
  let H (B n : ℕ) := ∃ l v : ℕ, a n = b*l ∧ (v=p n∨v=r n) ∧
    (2^(2^u)+1)*v=2^(2^u*l)+1 ∧ F (S n) v B none
  by_cases he : ∃ B, ∃ᶠ n in atTop, H B n
  · obtain ⟨B,hB⟩ := he
    apply hpos c a S p r L hc hpow hGood hStable hLim hDebt hChains ?_ hGrow
    refine ⟨u,q,b,hq,ho,hu,hb,hSeed,hParallel,B,?_⟩
    intro M
    let D := (2 : ℕ)^(2^u)+1
    have hD : 0 < D := by dsimp [D]; positivity
    obtain ⟨A,hA⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H3_R1_H2_R1Aux.parallel_mark_forces_large_extra_child B M D hD c hc.pos
    refine (hB.and_eventually (hGrow.eventually_ge_atTop (2^A+2))).mono ?_
    intro n hn
    obtain ⟨⟨l,v,hla,hv,hvEq,P,J,W,N,hP0,hPN,hPS,hPJ,_⟩,hlarge⟩ := hn
    have hvlarge : 2^A+2 ≤ v := by
      rcases hv with eq|eq
      · rw [eq]
        exact (le_min_iff.mp hlarge).1
      · rw [eq]
        exact (le_min_iff.mp hlarge).2
    have hExpo : A < 2^u*l := by
      by_contra! hh
      have hmul : v ≤ D*v := by simpa using Nat.mul_le_mul_right v hD
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hh
      change D*v = 2^(2^u*l)+1 at hvEq
      omega
    obtain ⟨_,_,hS,hSprime,hBalance,_,_,_⟩ := hGood n
    have hS' : ∀ v ∈ S n, v.Prime ∧ 2 < v ∧ ¬v∣c := by
      intro v hv
      have hmem := Finset.mem_Icc.mp (hS hv)
      exact ⟨(hSprime v hv).1,by omega,fun h => (hSprime v hv).2 (dvd_mul_of_dvd_right h _)⟩
    have hBalance' : (∏ z ∈ (2^(a n)*c).primeFactors,(1+z^(2^(a n)*c).factorization z)) *
        (∏ z ∈ S n,(1+z)) = 2^(a n+1)*c*(∏ z ∈ S n,z) := by
      convert hBalance using 1; rw [pow_succ]; ring
    obtain ⟨i,hi,z,hzS,hMz,hzne,hzd⟩ := hA (S n) _ (a n+1) hS' hBalance'
      P J W N (2^u*l) hP0 hExpo hPS hPJ (hPN ▸ hvEq)
    refine ⟨l,v,hla,hv,hvEq,P,J,W,N,hP0,hPN,hPS,hPJ,?_⟩
    intro k hk
    have hMk : k = M := by simpa [eq_comm] using hk
    subst k
    exact ⟨i,hi,z,hzS,hMz,hzne,hzd⟩
  · apply hneg c a S p r L hc hpow hGood hStable hLim hDebt hChains ?_ hGrow
    refine ⟨u,q,b,hq,ho,hu,hb,hSeed,hParallel,?_⟩
    intro B
    exact Filter.not_frequently.mp (fun hh => he ⟨B,hh⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H3_R1_H2_R1
