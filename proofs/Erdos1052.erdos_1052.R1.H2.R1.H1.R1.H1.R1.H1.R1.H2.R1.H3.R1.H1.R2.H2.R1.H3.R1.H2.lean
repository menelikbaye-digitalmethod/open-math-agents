import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H3_R1

/-!
Finite prefix-tree certificate for the cutoff support problem `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R2.H2.R1.H3.R1.H2`.
-/

namespace OMA.PrefixCert_H2

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H3_R1

abbrev ratio (S : Finset ℕ) : ℚ := ∏ r ∈ S, (r : ℚ) / ((r : ℚ) + 1)

def ratioList : List ℕ → ℚ
  | [] => 1
  | p :: ps => ((p : ℚ) / ((p : ℚ) + 1)) * ratioList ps

lemma ratio_nonneg (S : Finset ℕ) : 0 ≤ ratio S :=
  Finset.prod_nonneg fun _ _ => by positivity

lemma ratio_le_one (S : Finset ℕ) : ratio S ≤ 1 :=
  Finset.prod_le_one (fun _ _ => by positivity) fun _ _ =>
    (div_le_one (by positivity)).mpr (by linarith)

lemma ratio_anti {S W : Finset ℕ} (hsub : S ⊆ W) : ratio W ≤ ratio S := by
  unfold ratio
  rw [← Finset.prod_sdiff hsub]
  change ratio (W \ S) * ratio S ≤ ratio S
  calc
    ratio (W \ S) * ratio S ≤ 1 * ratio S :=
      mul_le_mul_of_nonneg_right (ratio_le_one _) (ratio_nonneg _)
    _ = ratio S := one_mul _

lemma ratioList_eq {S : List ℕ} (hnd : S.Nodup) : ratioList S = ratio S.toFinset := by
  induction S with
  | nil => simp [ratioList, ratio]
  | cons p ps ih =>
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hnot' : p ∉ ps.toFinset := by simpa using hnot
    rw [ratioList, ih hnd', List.toFinset_cons]
    unfold ratio
    rw [Finset.prod_insert hnot']

def c3 (p : ℕ) : ℕ :=
  if 9 ∣ p + 1 then 2 else if 3 ∣ p + 1 then 1 else 0

lemma c3_le_fac (p : ℕ) : c3 p ≤ (p + 1).factorization 3 := by
  unfold c3
  split_ifs with h9 h3
  · exact (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : p + 1 ≠ 0)).mp (by simpa using h9)
  · exact Nat.prime_three.factorization_pos_of_dvd (by omega : p + 1 ≠ 0) h3
  · exact Nat.zero_le _

def mcount (H : ℕ) : ℕ :=
  (if H ≤ 31 then 1 else 0) + (if H ≤ 127 then 1 else 0) + (if H ≤ 8191 then 1 else 0)

lemma mcount_ge_filter (H : ℕ) :
    ((({31, 127, 8191} : Finset ℕ).filter (fun m => H ≤ m)).card) ≤ mcount H := by
  unfold mcount
  by_cases h31 : H ≤ 31
  · have h127 : H ≤ 127 := by omega
    have h8191 : H ≤ 8191 := by omega
    have hsub : (({31, 127, 8191} : Finset ℕ).filter (fun m => H ≤ m)) ⊆ {31, 127, 8191} :=
      Finset.filter_subset _ _
    have hc : (({31, 127, 8191} : Finset ℕ).filter (fun m => H ≤ m)).card ≤ 3 :=
      (Finset.card_le_card hsub).trans (by decide)
    simp [h31, h127, h8191]; omega
  · by_cases h127 : H ≤ 127
    · have h8191 : H ≤ 8191 := by omega
      have hsub : (({31, 127, 8191} : Finset ℕ).filter (fun m => H ≤ m)) ⊆ {127, 8191} := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 ⊢
        rcases hx1 with rfl | rfl | rfl <;> omega
      have hc : (({31, 127, 8191} : Finset ℕ).filter (fun m => H ≤ m)).card ≤ 2 :=
        (Finset.card_le_card hsub).trans (by decide)
      simp [h31, h127, h8191]; omega
    · by_cases h8191 : H ≤ 8191
      · have hsub : (({31, 127, 8191} : Finset ℕ).filter (fun m => H ≤ m)) ⊆ {8191} := by
          intro x hx
          obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 ⊢
          rcases hx1 with rfl | rfl | rfl <;> omega
        have hc : (({31, 127, 8191} : Finset ℕ).filter (fun m => H ≤ m)).card ≤ 1 :=
          (Finset.card_le_card hsub).trans (by decide)
        simp [h31, h127, h8191]; omega
      · have hemp : (({31, 127, 8191} : Finset ℕ).filter (fun m => H ≤ m)) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
          rcases hx1 with rfl | rfl | rfl <;> omega
        simp [hemp, h31, h127, h8191]

structure Good (W : Finset ℕ) : Prop where
  hW : ∀ r ∈ W, r.Prime ∧ 7 < r ∧ r ≤ 100000 ∧ r ∉ ({547, 137, 23} : Finset ℕ)
  hLedger : ∀ p : ℕ, p.Prime → 3 < p → (∑ r ∈ W, (r + 1).factorization p) ≤ if p ∈ W then 1 else 0
  hLo : (1000000 : ℚ) / 1125001 ≤ ratio W

lemma closed {W : Finset ℕ} (g : Good W) {r p : ℕ} (hr : r ∈ W) (hp : p.Prime) (hp3 : 3 < p)
    (hdvd : p ∣ r + 1) : p ∈ W := by
  by_contra hnot
  have hL := g.hLedger p hp hp3
  rw [if_neg hnot] at hL
  have hpos := hp.factorization_pos_of_dvd (by omega : r + 1 ≠ 0) hdvd
  have hle := Finset.single_le_sum (f := fun x : ℕ => (x + 1).factorization p) (fun _ _ => Nat.zero_le _) hr
  omega

lemma no_sq {W : Finset ℕ} (g : Good W) {r p : ℕ} (hr : r ∈ W) (hp : p.Prime) (hp3 : 3 < p) :
    ¬ p ^ 2 ∣ r + 1 := by
  intro hdvd
  have h2 := (hp.pow_dvd_iff_le_factorization (by omega : r + 1 ≠ 0)).mp hdvd
  have hle := Finset.single_le_sum (f := fun x : ℕ => (x + 1).factorization p) (fun _ _ => Nat.zero_le _) hr
  have hL := g.hLedger p hp hp3
  split_ifs at hL <;> omega

lemma parent_unique {W : Finset ℕ} (g : Good W) {c r₁ r₂ : ℕ} (hc : c.Prime) (hc3 : 3 < c)
    (hr₁ : r₁ ∈ W) (hr₂ : r₂ ∈ W) (hd₁ : c ∣ r₁ + 1) (hd₂ : c ∣ r₂ + 1) : r₁ = r₂ := by
  by_contra hne
  have hsub : ({r₁, r₂} : Finset ℕ) ⊆ W :=
    Finset.insert_subset_iff.mpr ⟨hr₁, Finset.singleton_subset_iff.mpr hr₂⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => (x + 1).factorization c)
    hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hne] at hsum
  have hp₁ := hc.factorization_pos_of_dvd (by omega : r₁ + 1 ≠ 0) hd₁
  have hp₂ := hc.factorization_pos_of_dvd (by omega : r₂ + 1 ≠ 0) hd₂
  have hL := g.hLedger c hc hc3
  split_ifs at hL <;> omega

private lemma notPrimeOfDivisor {n d : ℕ} (hd : d ∣ n) (h1 : d ≠ 1) (hn : d ≠ n) : ¬ n.Prime := by
  intro hp
  exact ((Nat.dvd_prime hp).mp hd).elim h1 hn

private lemma smallMersenne {r u : ℕ} (hrp : r.Prime) (hr7 : 7 < r) (hr10 : r ≤ 100000)
    (hu : r + 1 = 2 ^ u) : r ∈ ({31, 127, 8191} : Finset ℕ) := by
  have hu17 : u < 17 := by
    by_contra h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 17 ≤ u by omega)
    norm_num at hpow; omega
  have hr_eq : r = 2 ^ u - 1 := by omega
  rw [hr_eq] at hrp hr7 ⊢
  interval_cases u
  · norm_num at hr7
  · norm_num at hr7
  · norm_num at hr7
  · norm_num at hr7
  · exact (notPrimeOfDivisor (n := 15) (d := 3) (by decide) (by decide) (by decide) hrp).elim
  · decide
  · exact (notPrimeOfDivisor (n := 63) (d := 3) (by decide) (by decide) (by decide) hrp).elim
  · decide
  · exact (notPrimeOfDivisor (n := 255) (d := 3) (by decide) (by decide) (by decide) hrp).elim
  · exact (notPrimeOfDivisor (n := 511) (d := 7) (by decide) (by decide) (by decide) hrp).elim
  · exact (notPrimeOfDivisor (n := 1023) (d := 3) (by decide) (by decide) (by decide) hrp).elim
  · exact (notPrimeOfDivisor (n := 2047) (d := 23) (by decide) (by decide) (by decide) hrp).elim
  · exact (notPrimeOfDivisor (n := 4095) (d := 3) (by decide) (by decide) (by decide) hrp).elim
  · decide
  · exact (notPrimeOfDivisor (n := 16383) (d := 3) (by decide) (by decide) (by decide) hrp).elim
  · exact (notPrimeOfDivisor (n := 32767) (d := 7) (by decide) (by decide) (by decide) hrp).elim
  · exact (notPrimeOfDivisor (n := 65535) (d := 3) (by decide) (by decide) (by decide) hrp).elim

structure State (W : Finset ℕ) (rem3 : ℕ) (S O : List ℕ) (f : ℕ) : Prop where
  ndS : S.Nodup
  ndO : O.Nodup
  sub : S.toFinset ⊆ W
  subO : O.toFinset ⊆ S.toFinset
  before : ∀ s ∈ S, s < f
  after : ∀ r ∈ W \ S.toFinset, f ≤ r
  remBound : ∑ r ∈ W \ S.toFinset, (r + 1).factorization 3 ≤ rem3
  openParent : ∀ r ∈ W \ S.toFinset, ∀ c ∈ S.toFinset, c ∣ r + 1 → c ∈ O.toFinset

def Closes (rem3 : ℕ) (S O : List ℕ) (f H : ℕ) : Prop :=
  f ≤ H ∧ 8 ≤ H ∧
    if 100000 < H then (625 : ℚ) / 703 ≤ ratioList S
    else (625 : ℚ) / 703 ≤ ratioList S * (1 - ((rem3 + O.length + mcount H : ℕ) : ℚ) * (2 / ((H : ℚ) - 1)))

instance (rem3 S O f H) : Decidable (Closes rem3 S O f H) := by unfold Closes; infer_instance

lemma closes_sound {W : Finset ℕ} (g : Good W) {rem3 : ℕ} {S O : List ℕ} {f H : ℕ}
    (st : State W rem3 S O f) (hc : Closes rem3 S O f H)
    (hbig : ∀ r ∈ W \ S.toFinset, H ≤ r) : (625 : ℚ) / 703 ≤ ratio W := by
  obtain ⟨_, hH8, hif⟩ := hc
  rw [ratioList_eq st.ndS] at hif
  by_cases h10 : 100000 < H
  · rw [if_pos h10] at hif
    have heq : S.toFinset = W := by
      apply Finset.Subset.antisymm st.sub
      intro r hr
      by_contra hns
      have h1 := hbig r (Finset.mem_sdiff.mpr ⟨hr, hns⟩)
      have h2 := (g.hW r hr).2.2.1
      omega
    simpa [heq] using hif
  · rw [if_neg h10] at hif
    let R := W \ S.toFinset
    let E := R.filter (fun i => ∀ r ∈ R, ¬ r ∣ i + 1)
    have hER : E ⊆ R := Finset.filter_subset _ _
    have hRW : R ⊆ W := Finset.sdiff_subset
    let cost (r : ℕ) : ℚ := 1 / ((r : ℚ) + 1)
    let pot (r : ℕ) : ℚ := 2 / ((r : ℚ) - 1)
    have hcharge : ∑ r ∈ R, cost r ≤ ∑ i ∈ E, pot i := by
      apply FermatTail.chargeToLeaves hER cost pot
      · intro r hr
        have hr7 : (7 : ℚ) < (r : ℚ) := by exact_mod_cast (g.hW r (hRW hr)).2.1
        have hp : (0 : ℚ) < (r : ℚ) - 1 := by linarith
        have hdiv : (1 : ℚ) / ((r : ℚ) + 1) ≤ 1 / ((r : ℚ) - 1) :=
          div_le_div_of_nonneg_left (by norm_num) hp (by linarith)
        have hpos : (0 : ℚ) ≤ 1 / ((r : ℚ) - 1) := by positivity
        have htwo : (2 : ℚ) / ((r : ℚ) - 1) = 2 * (1 / ((r : ℚ) - 1)) := by ring
        dsimp [cost, pot]; linarith [hdiv, hpos, htwo]
      · intro i hi
        obtain ⟨hiR, hnotE⟩ := Finset.mem_sdiff.mp hi
        exact Classical.byContradiction fun hno =>
          hnotE (Finset.mem_filter.mpr ⟨hiR, fun r hr hd => hno ⟨r, hr, hd⟩⟩)
      · intro r hr i hi j hj hri hrj
        have hrW := g.hW r (hRW hr)
        exact parent_unique g hrW.1 (by omega) (hRW hi) (hRW hj) hri hrj
      · intro r hr i hi hri
        have hrW := g.hW r (hRW hr)
        have hiW := g.hW i (hRW hi)
        have hgr := FermatLeaf.edgeGrowth hrW.1 hiW.1 (by omega) (by omega) hri
        have hr7 : (7 : ℚ) < (r : ℚ) := by exact_mod_cast hrW.2.1
        have hp : (0 : ℚ) < (r : ℚ) - 1 := by linarith
        have hi_le : (2 : ℚ) / ((i : ℚ) - 1) ≤ 2 / (2 * ((r : ℚ) - 1)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hgr
        have heq : (2 : ℚ) / (2 * ((r : ℚ) - 1)) = 1 / ((r : ℚ) - 1) := by field_simp
        rw [heq] at hi_le
        have hc_le : (1 : ℚ) / ((r : ℚ) + 1) ≤ 1 / ((r : ℚ) - 1) :=
          div_le_div_of_nonneg_left (by norm_num) hp (by linarith)
        have htwo : (2 : ℚ) / ((r : ℚ) - 1) = 2 * (1 / ((r : ℚ) - 1)) := by ring
        dsimp [cost, pot]; linarith [hi_le, hc_le, htwo]
    have hpot_cap : ∑ i ∈ E, pot i ≤ (E.card : ℚ) * (2 / ((H : ℚ) - 1)) := by
      calc
        ∑ i ∈ E, pot i ≤ ∑ _i ∈ E, (2 : ℚ) / ((H : ℚ) - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          have hiH : (H : ℚ) ≤ (i : ℚ) := by exact_mod_cast hbig i (hER hi)
          have hHpos : (0 : ℚ) < (H : ℚ) - 1 := by
            have : (8 : ℚ) ≤ (H : ℚ) := by exact_mod_cast hH8
            linarith
          exact div_le_div_of_nonneg_left (by norm_num) hHpos (by linarith)
        _ = (E.card : ℚ) * (2 / ((H : ℚ) - 1)) := by simp
    let E3 := E.filter (fun i => 3 ∣ i + 1)
    let EO := E.filter (fun i => ∃ c ∈ O.toFinset, c ∣ i + 1)
    let EM := ({31, 127, 8191} : Finset ℕ).filter (fun m => H ≤ m)
    have hsubE : E ⊆ (E3 ∪ EO) ∪ EM := by
      intro i hi
      by_cases h3 : 3 ∣ i + 1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h3⟩))
      · by_cases hO : ∃ c ∈ O.toFinset, c ∣ i + 1
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hO⟩))
        · apply Finset.mem_union_right
          have hiR := hER hi
          have hiW := g.hW i (hRW hiR)
          have hpure : ∃ u : ℕ, i + 1 = 2 ^ u := by
            refine ⟨(i + 1).primeFactorsList.length,
              Nat.eq_prime_pow_of_unique_prime_dvd (by omega : i + 1 ≠ 0) ?_⟩
            intro q hq hdiv
            by_contra hne2
            have hq2 := hq.two_le
            have hq3 : 3 < q := by
              have : q ≠ 3 := fun e => h3 (e ▸ hdiv)
              omega
            have hqW := closed g (hRW hiR) hq hq3 hdiv
            by_cases hqS : q ∈ S.toFinset
            · exact hO ⟨q, st.openParent i hiR q hqS hdiv, hdiv⟩
            · exact (Finset.mem_filter.mp hi).2 q (Finset.mem_sdiff.mpr ⟨hqW, hqS⟩) hdiv
          obtain ⟨u, hu⟩ := hpure
          exact Finset.mem_filter.mpr ⟨smallMersenne hiW.1 hiW.2.1 hiW.2.2.1 hu, hbig i hiR⟩
    have hc3_card : E3.card ≤ rem3 := by
      calc
        E3.card = ∑ _i ∈ E3, 1 := by simp
        _ ≤ ∑ i ∈ E3, (i + 1).factorization 3 := by
          apply Finset.sum_le_sum
          intro i hi
          exact Nat.prime_three.factorization_pos_of_dvd (by omega : i + 1 ≠ 0) (Finset.mem_filter.mp hi).2
        _ ≤ ∑ r ∈ R, (r + 1).factorization 3 :=
          Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ E).trans hER) (fun _ _ _ => Nat.zero_le _)
        _ ≤ rem3 := st.remBound
    have hcO_card : EO.card ≤ O.length := by
      have hex : ∀ i ∈ EO, ∃ c ∈ O.toFinset, c ∣ i + 1 := fun i hi => (Finset.mem_filter.mp hi).2
      choose! φ hφ using hex
      have hinj : Set.InjOn φ (EO : Set ℕ) := by
        intro i hi j hj heq
        have hiE := (Finset.mem_filter.mp hi).1
        have hjE := (Finset.mem_filter.mp hj).1
        have hcO := (hφ i hi).1
        have hcW := g.hW (φ i) (st.sub (st.subO hcO))
        exact parent_unique g hcW.1 (by omega) (hRW (hER hiE)) (hRW (hER hjE))
          (hφ i hi).2 (heq ▸ (hφ j hj).2)
      have himg : EO.image φ ⊆ O.toFinset := by
        intro c hc
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
        exact (hφ i hi).1
      calc
        EO.card = (EO.image φ).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ O.toFinset.card := Finset.card_le_card himg
        _ = O.length := List.toFinset_card_of_nodup st.ndO
    have hcM_card : EM.card ≤ mcount H := mcount_ge_filter H
    have hE_card : E.card ≤ rem3 + O.length + mcount H := by
      have h1 := Finset.card_le_card hsubE
      have h2 := Finset.card_union_le (E3 ∪ EO) EM
      have h3 := Finset.card_union_le E3 EO
      omega
    have hE_q : (E.card : ℚ) ≤ ((rem3 + O.length + mcount H : ℕ) : ℚ) := by exact_mod_cast hE_card
    have hHpos : (0 : ℚ) ≤ 2 / ((H : ℚ) - 1) := by
      have : (8 : ℚ) ≤ (H : ℚ) := by exact_mod_cast hH8
      exact div_nonneg (by norm_num) (by linarith)
    have hsum_bound : ∑ r ∈ R, cost r ≤ ((rem3 + O.length + mcount H : ℕ) : ℚ) * (2 / ((H : ℚ) - 1)) :=
      (hcharge.trans hpot_cap).trans (mul_le_mul_of_nonneg_right hE_q hHpos)
    have hloss := FermatBalance.lossSum R
    change 1 - ratio R ≤ ∑ r ∈ R, cost r at hloss
    have hR_lb : 1 - ((rem3 + O.length + mcount H : ℕ) : ℚ) * (2 / ((H : ℚ) - 1)) ≤ ratio R := by
      linarith
    have hsplit : ratio R * ratio S.toFinset = ratio W := Finset.prod_sdiff st.sub
    have hmul := mul_le_mul_of_nonneg_left hR_lb (ratio_nonneg S.toFinset)
    nlinarith [hif, hsplit, hmul]

def products : List ℕ → ℕ → List ℕ
  | [], _ => [1]
  | c :: cs, B =>
    let ps := products cs B
    ps ++ (ps.map (c * ·)).filter (· ≤ B)

lemma products_cover (O : List ℕ) (T : Finset ℕ) (B : ℕ)
    (hsub : T ⊆ O.toFinset) (hpos : ∀ c ∈ T, 0 < c) (hle : (∏ c ∈ T, c) ≤ B) :
    (∏ c ∈ T, c) ∈ products O B := by
  induction O generalizing T with
  | nil =>
    have hT : T = ∅ := Finset.subset_empty.mp (by simpa using hsub)
    simp [hT, products]
  | cons c cs ih =>
    by_cases hc : c ∈ T
    · let T' := T.erase c
      have hsub' : T' ⊆ cs.toFinset := by
        intro x hx
        obtain ⟨hne, hxT⟩ := Finset.mem_erase.mp hx
        have hxO := hsub hxT
        simp only [List.toFinset_cons, Finset.mem_insert] at hxO
        exact hxO.resolve_left hne
      have hmul : c * (∏ x ∈ T', x) = ∏ x ∈ T, x := Finset.mul_prod_erase T id hc
      have hle' : (∏ x ∈ T', x) ≤ B :=
        (Nat.le_mul_of_pos_left _ (hpos c hc)).trans (hmul.trans_le hle)
      have hmem := ih T' hsub' (fun x hx => hpos x (Finset.mem_of_mem_erase hx)) hle'
      simp only [products]
      apply List.mem_append_right
      rw [List.mem_filter]
      refine ⟨List.mem_map.mpr ⟨∏ x ∈ T', x, hmem, hmul⟩, decide_eq_true hle⟩
    · have hsub' : T ⊆ cs.toFinset := by
        intro x hx
        have hxO := hsub hx
        simp only [List.toFinset_cons, Finset.mem_insert] at hxO
        exact hxO.resolve_left (fun e => hc (e ▸ hx))
      simp only [products]
      exact List.mem_append_left _ (ih T hsub' hpos hle)

def doubles (H : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => if n ≤ H then n :: doubles H k (2 * n) else []

lemma doubles_cover {H b k n : ℕ} (hb : b < k) (hle : n * 2 ^ b ≤ H) :
    n * 2 ^ b ∈ doubles H k n := by
  induction k generalizing b n with
  | zero => omega
  | succ k ih =>
    cases b with
    | zero =>
      simp only [pow_zero, mul_one] at hle ⊢
      rw [doubles, if_pos hle]
      exact List.mem_cons_self
    | succ b =>
      have hn : n ≤ H :=
        (Nat.le_mul_of_pos_right n (by positivity : 0 < 2 ^ (b + 1))).trans hle
      rw [doubles, if_pos hn]
      apply List.mem_cons_of_mem
      have heq : (2 * n) * 2 ^ b = n * 2 ^ (b + 1) := by rw [pow_succ]; ring
      exact heq ▸ ih (by omega) (heq.trans_le hle)

def smooth (H kfuel : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | z + 1, n => if 2 * n ≤ H then doubles H kfuel (2 * n) ++ smooth H kfuel z (3 * n) else []

lemma smooth_cover {H kfuel zfuel l b n : ℕ} (hl : l < zfuel) (hb : b < kfuel)
    (hle : n * 3 ^ l * 2 ^ (b + 1) ≤ H) :
    n * 3 ^ l * 2 ^ (b + 1) ∈ smooth H kfuel zfuel n := by
  induction zfuel generalizing l n with
  | zero => omega
  | succ z ih =>
    have h2n : 2 * n ≤ H := by
      calc
        2 * n ≤ (2 * n) * (3 ^ l * 2 ^ b) :=
          Nat.le_mul_of_pos_right _ (by positivity : 0 < 3 ^ l * 2 ^ b)
        _ = n * 3 ^ l * 2 ^ (b + 1) := by rw [pow_succ]; ring
        _ ≤ H := hle
    rw [smooth, if_pos h2n]
    cases l with
    | zero =>
      apply List.mem_append_left
      have heq : (2 * n) * 2 ^ b = n * 3 ^ 0 * 2 ^ (b + 1) := by rw [pow_zero, pow_succ]; ring
      exact heq ▸ doubles_cover hb (heq.trans_le hle)
    | succ l =>
      apply List.mem_append_right
      have heq : (3 * n) * 3 ^ l * 2 ^ (b + 1) = n * 3 ^ (l + 1) * 2 ^ (b + 1) := by
        rw [pow_succ 3]; ring
      exact heq ▸ ih (by omega) (heq.trans_le hle)

def catalog (O : List ℕ) (rem3 f H : ℕ) : List ℕ :=
  (products O (H / 2)).flatMap fun d =>
    ((smooth H 17 (rem3 + 1) d).filter (fun x => decide (f < x ∧ x ≤ 100001))).map (· - 1)

lemma min_in_catalog {W : Finset ℕ} (g : Good W) {rem3 : ℕ} {S O : List ℕ} {f H p : ℕ}
    (st : State W rem3 S O f) (hp : p ∈ W \ S.toFinset)
    (hmin : ∀ r ∈ W \ S.toFinset, p ≤ r) (hpH : p < H) (hHmax : H ≤ 100001) :
    p ∈ catalog O rem3 f H := by
  have hpW := (Finset.mem_sdiff.mp hp).1
  obtain ⟨hpp, hp7, hp10, _⟩ := g.hW p hpW
  let T := O.toFinset.filter (fun c => c ∣ p + 1)
  let k := (p + 1).factorization 2
  let l := (p + 1).factorization 3
  have hk1 : 1 ≤ k := by
    apply Nat.prime_two.factorization_pos_of_dvd (by omega : p + 1 ≠ 0)
    obtain ⟨m, hm⟩ := hpp.odd_of_ne_two (by omega)
    omega
  have hl_le : l ≤ rem3 :=
    (Finset.single_le_sum (f := fun r : ℕ => (r + 1).factorization 3) (fun _ _ => Nat.zero_le _) hp).trans
      st.remBound
  have hT_prime : ∀ c ∈ T, c.Prime ∧ 7 < c := by
    intro c hc
    have hcW := st.sub (st.subO (Finset.mem_filter.mp hc).1)
    exact ⟨(g.hW c hcW).1, (g.hW c hcW).2.1⟩
  have hprod_pos : 0 < ∏ c ∈ T, c := Finset.prod_pos fun c hc => (hT_prime c hc).1.pos
  have hshape : (∏ c ∈ T, c) * 3 ^ l * 2 ^ k = p + 1 := by
    apply Nat.eq_of_factorization_eq (by positivity) (by omega : p + 1 ≠ 0)
    intro q
    by_cases hqp : q.Prime
    · rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul hprod_pos.ne' (by positivity)]
      simp only [Finsupp.add_apply]
      rw [Nat.factorization_prod_apply (fun c hc => (hT_prime c hc).1.ne_zero),
        Nat.prime_three.factorization_pow, Nat.prime_two.factorization_pow]
      simp only [Finsupp.single_apply]
      by_cases hq2 : q = 2
      · subst hq2
        have hsum0 : ∑ c ∈ T, c.factorization 2 = 0 := by
          apply Finset.sum_eq_zero; intro c hc
          rw [(hT_prime c hc).1.factorization, Finsupp.single_apply]
          have := (hT_prime c hc).2; simp [show c ≠ 2 by omega]
        simp [hsum0, k]
      · by_cases hq3 : q = 3
        · subst hq3
          have hsum0 : ∑ c ∈ T, c.factorization 3 = 0 := by
            apply Finset.sum_eq_zero; intro c hc
            rw [(hT_prime c hc).1.factorization, Finsupp.single_apply]
            have := (hT_prime c hc).2; simp [show c ≠ 3 by omega]
          simp [hsum0, l]
        · have hq_gt3 : 3 < q := by have := hqp.two_le; omega
          have hsumT : (∑ c ∈ T, c.factorization q) = if q ∈ T then 1 else 0 := by
            calc
              _ = ∑ c ∈ T, if c = q then 1 else 0 := by
                apply Finset.sum_congr rfl; intro c hc
                rw [(hT_prime c hc).1.factorization, Finsupp.single_apply]
              _ = _ := by simp
          rw [hsumT]
          simp only [show 3 ≠ q by omega, show 2 ≠ q by omega, if_false, add_zero]
          by_cases hdvd : q ∣ p + 1
          · have hqW := closed g hpW hqp hq_gt3 hdvd
            have hqp_lt : q < p := by
              obtain ⟨m, hm⟩ := hdvd
              have hm2 : 2 ≤ m := by
                by_contra hm1
                rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
                · simp at hm
                · obtain ⟨u1, hu1⟩ := hpp.odd_of_ne_two (by omega)
                  obtain ⟨u2, hu2⟩ := hqp.odd_of_ne_two (by omega)
                  omega
              have h2q : 2 * q ≤ p + 1 := by rw [hm, mul_comm]; exact Nat.mul_le_mul_left q hm2
              omega
            have hqS : q ∈ S.toFinset := by
              by_contra hns
              exact (Nat.not_le_of_lt hqp_lt) (hmin q (Finset.mem_sdiff.mpr ⟨hqW, hns⟩))
            have hqT : q ∈ T := Finset.mem_filter.mpr ⟨st.openParent p hp q hqS hdvd, hdvd⟩
            have hge1 := hqp.factorization_pos_of_dvd (by omega : p + 1 ≠ 0) hdvd
            have hlt2 : ¬ 2 ≤ (p + 1).factorization q := fun h2 =>
              no_sq g hpW hqp hq_gt3 ((hqp.pow_dvd_iff_le_factorization (by omega : p + 1 ≠ 0)).mpr h2)
            rw [if_pos hqT]; omega
          · have hqT : q ∉ T := fun h => hdvd (Finset.mem_filter.mp h).2
            rw [if_neg hqT, Nat.factorization_eq_zero_of_not_dvd hdvd]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hqp]
  obtain ⟨b, hk⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
  rw [hk] at hshape
  let d := ∏ c ∈ T, c
  have hbound : d * 3 ^ l * 2 ^ (b + 1) ≤ H := by
    change (∏ c ∈ T, c) * 3 ^ l * 2 ^ (b + 1) ≤ H
    rw [hshape]; omega
  have hd_le : d ≤ H / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    calc
      d * 2 ≤ (d * 2) * (3 ^ l * 2 ^ b) :=
        Nat.le_mul_of_pos_right _ (by positivity : 0 < 3 ^ l * 2 ^ b)
      _ = d * 3 ^ l * 2 ^ (b + 1) := by rw [pow_succ]; ring
      _ ≤ H := hbound
  have hb17 : b < 17 := by
    by_contra hge
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show 18 ≤ b + 1 by omega)
    have h1 : 2 ^ (b + 1) ≤ d * 3 ^ l * 2 ^ (b + 1) :=
      Nat.le_mul_of_pos_left _ (by positivity : 0 < d * 3 ^ l)
    norm_num at hpow; omega
  have hf_le : f ≤ p := st.after p hp
  unfold catalog
  apply List.mem_flatMap.mpr
  refine ⟨d, products_cover O T (H / 2) (Finset.filter_subset _ _)
    (fun c hc => (hT_prime c hc).1.pos) hd_le, ?_⟩
  apply List.mem_map.mpr
  refine ⟨p + 1, List.mem_filter.mpr ⟨?_, decide_eq_true ⟨by omega, by omega⟩⟩, by omega⟩
  change (∏ c ∈ T, c) * 3 ^ l * 2 ^ (b + 1) = p + 1 at hshape
  exact hshape ▸ smooth_cover (by omega) hb17 hbound

def Valid (opts S : List ℕ) (q w : ℕ) : Prop :=
  q ∈ opts ∨ q ≤ 7 ∨ q = 23 ∨ q = 137 ∨ q = 547 ∨
    (1 < w ∧ w < q ∧ q % w = 0) ∨
    (w = 1 ∧ ratioList (q :: S) < (1000000 : ℚ) / 1125001)

instance (opts S q w) : Decidable (Valid opts S q w) := by unfold Valid; infer_instance

def checkRows (opts S : List ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | q :: qs, w :: ws => decide (Valid opts S q w) && checkRows opts S qs ws

lemma rows_sound {W : Finset ℕ} (g : Good W) {rem3 : ℕ} {S O : List ℕ} {f p : ℕ}
    (st : State W rem3 S O f) (hp : p ∈ W \ S.toFinset)
    {opts qs ws : List ℕ} (hmem : p ∈ qs) (hrows : checkRows opts S qs ws = true) :
    p ∈ opts := by
  have hpW := (Finset.mem_sdiff.mp hp).1
  obtain ⟨hpp, hp7, _, hnotban⟩ := g.hW p hpW
  induction qs generalizing ws with
  | nil => simp at hmem
  | cons q qs ih =>
    cases ws with
    | nil => simp [checkRows] at hrows
    | cons w ws =>
      simp only [checkRows, Bool.and_eq_true, decide_eq_true_eq] at hrows
      rcases List.mem_cons.mp hmem with rfl | hrest
      · rcases hrows.1 with hin | hle7 | rfl | rfl | rfl | ⟨hw1, hwq, hmod⟩ | ⟨_, hlow⟩
        · exact hin
        · omega
        · exact (hnotban (by decide)).elim
        · exact (hnotban (by decide)).elim
        · exact (hnotban (by decide)).elim
        · rcases (Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega
        · exfalso
          have hnotS : p ∉ S := fun hs =>
            (Nat.not_lt_of_ge (st.after p hp)) (st.before p hs)
          have hnd' : (p :: S).Nodup := List.nodup_cons.mpr ⟨hnotS, st.ndS⟩
          rw [ratioList_eq hnd', List.toFinset_cons] at hlow
          have hsub' : insert p S.toFinset ⊆ W :=
            Finset.insert_subset_iff.mpr ⟨hpW, st.sub⟩
          have hle := ratio_anti hsub'
          linarith [g.hLo]
      · exact ih hrest hrows.2

inductive Tree where
  | step (H : ℕ) (ws : List ℕ) (kids : List (ℕ × Tree))

def validate : ℕ → ℕ → List ℕ → List ℕ → ℕ → Tree → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, rem3, S, O, f, Tree.step H ws kids =>
    decide (Closes rem3 S O f H ∧ H ≤ 100001) &&
      (decide (H ≤ f) || checkRows (kids.map Prod.fst) S (catalog O rem3 f H) ws) &&
      kids.all (fun z =>
        decide (c3 z.1 ≤ rem3) &&
          validate fuel (rem3 - c3 z.1) (z.1 :: S)
            (z.1 :: O.filter (fun c => decide (¬ c ∣ z.1 + 1))) (z.1 + 1) z.2)

lemma step_state {W : Finset ℕ} (g : Good W) {rem3 : ℕ} {S O : List ℕ} {f p : ℕ}
    (st : State W rem3 S O f) (hp : p ∈ W \ S.toFinset)
    (hmin : ∀ r ∈ W \ S.toFinset, p ≤ r) :
    State W (rem3 - c3 p) (p :: S) (p :: O.filter (fun c => decide (¬ c ∣ p + 1))) (p + 1) := by
  have hpW := (Finset.mem_sdiff.mp hp).1
  have hfp : f ≤ p := st.after p hp
  have hnotS : p ∉ S := fun hs => (Nat.not_lt_of_ge hfp) (st.before p hs)
  have hnotO : p ∉ O.filter (fun c => decide (¬ c ∣ p + 1)) := fun ho =>
    hnotS (by
      have hm := (List.mem_filter.mp ho).1
      exact List.mem_toFinset.mp (st.subO (List.mem_toFinset.mpr hm)))
  have hsdiff_eq : W \ (p :: S).toFinset = (W \ S.toFinset).erase p := by
    ext x
    simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
    tauto
  refine
    { ndS := List.nodup_cons.mpr ⟨hnotS, st.ndS⟩
      ndO := List.nodup_cons.mpr ⟨hnotO, st.ndO.filter _⟩
      sub := by
        rw [List.toFinset_cons]
        exact Finset.insert_subset_iff.mpr ⟨hpW, st.sub⟩
      subO := by
        intro x hx
        simp only [List.toFinset_cons, List.toFinset_filter, Finset.mem_insert,
          Finset.mem_filter, decide_eq_true_eq] at hx ⊢
        rcases hx with rfl | ⟨hxO, _⟩
        · exact Or.inl rfl
        · exact Or.inr (st.subO hxO)
      before := by
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · omega
        · have := st.before s hs'; omega
      after := by
        intro r hr
        rw [hsdiff_eq] at hr
        obtain ⟨hne, hr'⟩ := Finset.mem_erase.mp hr
        have := hmin r hr'
        omega
      remBound := by
        rw [hsdiff_eq]
        have hadd := Finset.add_sum_erase (W \ S.toFinset) (fun r : ℕ => (r + 1).factorization 3) hp
        have hc3 := c3_le_fac p
        have hrb := st.remBound
        omega
      openParent := ?_ }
  intro r hr c hc hdvd
  rw [hsdiff_eq] at hr
  obtain ⟨hrp, hrR⟩ := Finset.mem_erase.mp hr
  simp only [List.toFinset_cons, List.toFinset_filter, Finset.mem_insert,
    Finset.mem_filter, decide_eq_true_eq] at hc ⊢
  rcases hc with rfl | hcS
  · exact Or.inl rfl
  · refine Or.inr ⟨st.openParent r hrR c hcS hdvd, ?_⟩
    intro hcp
    have hcW := g.hW c (st.sub hcS)
    exact hrp (parent_unique g hcW.1 (by omega) (Finset.mem_sdiff.mp hrR).1 hpW hdvd hcp)

theorem tree_sound {W : Finset ℕ} (g : Good W) :
    ∀ (fuel rem3 : ℕ) (S O : List ℕ) (f : ℕ) (t : Tree),
      State W rem3 S O f → validate fuel rem3 S O f t = true →
      (625 : ℚ) / 703 ≤ ratio W
  | 0, _, _, _, _, _, _, hv => by simp [validate] at hv
  | fuel + 1, rem3, S, O, f, Tree.step H ws kids, st, hv => by
    simp only [validate, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨hcl, hHmax⟩, hcen⟩, hkids⟩ := hv
    by_cases hbig : ∀ r ∈ W \ S.toFinset, H ≤ r
    · exact closes_sound g st hcl hbig
    · have hex : ∃ q ∈ W \ S.toFinset, q < H := by
        by_contra hno
        exact hbig fun r hr => Nat.le_of_not_lt fun hlt => hno ⟨r, hr, hlt⟩
      obtain ⟨q, hq, hqH⟩ := hex
      let p := (W \ S.toFinset).min' ⟨q, hq⟩
      have hp : p ∈ W \ S.toFinset := Finset.min'_mem _ _
      have hmin : ∀ r ∈ W \ S.toFinset, p ≤ r := fun r hr => Finset.min'_le _ r hr
      have hpH : p < H := (hmin q hq).trans_lt hqH
      have hfp : f ≤ p := st.after p hp
      have hrows : checkRows (kids.map Prod.fst) S (catalog O rem3 f H) ws = true :=
        hcen.resolve_left (by omega)
      have hcat := min_in_catalog g st hp hmin hpH hHmax
      have hmem := rows_sound g st hp hcat hrows
      obtain ⟨⟨v, child⟩, hvk, hv_eq⟩ := List.mem_map.mp hmem
      dsimp only at hv_eq
      subst v
      have hk := List.all_eq_true.mp hkids (p, child) hvk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      exact tree_sound g fuel (rem3 - c3 p) (p :: S)
        (p :: O.filter (fun c => decide (¬ c ∣ p + 1))) (p + 1) child
        (step_state g st hp hmin) hk.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def certTree : Tree := Tree.step 128 [3,0,3,0,0,0,0,5,0,5,0] [(11,Tree.step 256 [3,1,3,0,3,0,0,5,0,3,0,3,5,5,0] [(43,Tree.step 1024 [3,1,3,7,3,1,5,0,0,13,5,3,7,3,0,5] [(191,Tree.step 4096 [3,7,3,23,3,7,3,5,3,3,7,3,5] []),(257,Tree.step 2048 [7,3,23,3,13] []),(383,Tree.step 2048 [7,3,23,3,5,3,0] [(1531,Tree.step 1532 [] [])])]),(47,Tree.step 1024 [3,0,3,7,3,3,5,3,19,3,11,3,0] [(127,Tree.step 8192 [3,7,3,23,3,0,5,3,19,3,5,3,11,3,0,3,31,3,0,3,5,11,3,5,3,17,3,3,37] [(751,Tree.step 16384 [3,23,3,0,3,3,5,3,7,5,3,17,3,5,3,37,3,19,3,0,3] [(6007,Tree.step 32768 [0,3,7,7,3,3,5,3,3,7,41,3] [(8191,Tree.step 100001 [3,7,3,7,3,5,3,5,3,7,3,7,3,29,41,3,5,3,0,3,7] [(16381,Tree.step 100001 [3,7,3,3,5,3,3,7,7,3,29,3,5,3,181,3] [])])]),(8191,Tree.step 32768 [3,7,7,3,5,3,3,7,3,7,3,0,3] [(16381,Tree.step 65536 [3,7,3,3,5,3,7,7,3,7,3,3,173,181,3] [])])]),(1033,Tree.step 8192 [23,3,0,3,17,3,5,3] [(8191,Tree.step 16384 [3,5,0,0] [(8263,Tree.step 16384 [3,5,0] [(16381,Tree.step 16382 [] [])]),(16381,Tree.step 16382 [] [])])]),(8191,Tree.step 8192 [] [])]),(751,Tree.step 752 [] [])]),(127,Tree.step 512 [3,7,0,0,5,3,0,0,11,3] [(131,Tree.step 512 [3,7,11,3,3] []),(191,Tree.step 512 [3,7,3,11,3,3] []),(263,Tree.step 512 [7,3] []),(383,Tree.step 512 [7,3] [])]),(131,Tree.step 256 [3] []),(191,Tree.step 256 [3] [])]),(17,Tree.step 128 [0,3,0,3,0] [(31,Tree.step 256 [3,0,3,3,0,3,0,3,13] [(61,Tree.step 512 [3,0,3,7,1,3,0,11,3,0] [(127,Tree.step 2048 [3,7,3,23,3,0,3,0,3,0,3,0,11,3,5,3] [(271,Tree.step 8192 [7,3,23,3,0,1,3,0,3,37,3,5,3,17,3,1,3,11,3] [(1951,Tree.step 16384 [23,3,0,3,3,17,3,5,11,3,13,47,3,0] [(8191,Tree.step 32768 [3,7,5,3,13,3,0,3,0,3] [(15607,Tree.step 65536 [3,7,3,5,3,7,3,0,0,3,7,7,3] [(16381,Tree.step 65536 [3,7,3,3,7,3,0,7,3,181,3] [(34687,Tree.step 65536 [3,7,3,3] [])]),(34687,Tree.step 65536 [3,7,7,3] [])]),(16381,Tree.step 65536 [3,7,3,3,7,3,0,3,149,181,3] [(34687,Tree.step 65536 [3,7,149,3] [])])]),(15607,Tree.step 32768 [3,7,5,3,3,7] [])]),(8191,Tree.step 16384 [3,3,5,0,13,0] [(15493,Tree.step 15494 [] []),(16381,Tree.step 16382 [] [])])]),(487,Tree.step 4096 [7,3,23,3,3,0,3,3,5,3,17,7,3,5] [(1087,Tree.step 8192 [23,3,0,3,17,3,3,5,3,41,3] [(8191,Tree.step 8192 [] [])])]),(1087,Tree.step 4096 [23,3,0,3,3,17,41] [(1951,Tree.step 4096 [23,3,3,17,41,47] [])]),(1951,Tree.step 2048 [23,3] [])]),(271,Tree.step 1024 [7,3,0,3,0] [(487,Tree.step 1024 [7,3,0,7] [(541,Tree.step 2048 [3,23,7,3,23] [])]),(541,Tree.step 1024 [3,3] [])]),(487,Tree.step 1024 [7,3,3,7] [])]),(67,Tree.step 512 [0,3,7,3,13,3,7,3] [(127,Tree.step 2048 [3,7,3,23,13,3,0,3,7,3,5,3,11,3,5,3] [(991,Tree.step 2048 [3,23,3,5,3,7] [])])]),(127,Tree.step 512 [3,7,3,0,13,3,11,3] [(271,Tree.step 512 [7,3,3] [])])]),(67,Tree.step 128 [0] [(127,Tree.step 256 [3,7,11] [])]),(127,Tree.step 128 [] [])]),(31,Tree.step 128 [3,0,0,5,5,0,0,3] [(47,Tree.step 256 [3,0,3,5,0,0,3,13,5,3,11] [(61,Tree.step 256 [3,0,3,5,0,3,11,11,3] [(127,Tree.step 256 [3,0,11,3,11] [(191,Tree.step 512 [3,7,3,3,0,11,3,3] [(487,Tree.step 488 [] [])])]),(191,Tree.step 192 [] [])]),(127,Tree.step 256 [3,0,13,5,11,11] [(191,Tree.step 256 [3,13,11] [])]),(191,Tree.step 192 [] [])]),(61,Tree.step 128 [3,0,5,0,11] [(71,Tree.step 128 [0,11] [(127,Tree.step 256 [3,3,3,11] [])]),(127,Tree.step 256 [3,0,11,3,11] [(191,Tree.step 192 [] [])])]),(71,Tree.step 128 [0,3] [(127,Tree.step 256 [3,13,3,11] [])]),(127,Tree.step 256 [3,0,11,13,5,11] [(191,Tree.step 192 [] [])])]),(47,Tree.step 128 [3,0,5,3] [(127,Tree.step 128 [] [])]),(71,Tree.step 72 [] []),(127,Tree.step 128 [] [])]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem cert_ok : validate 12 2 [] [] 8 certTree = true := by decide +kernel

theorem main_bound (W : Finset ℕ)
    (hW : ∀ r ∈ W, r.Prime ∧ 7 < r ∧ r ≤ 100000 ∧ r ∉ ({547, 137, 23} : Finset ℕ))
    (hLedger : ∀ p : ℕ, p.Prime → 3 < p → (∑ r ∈ W, (r + 1).factorization p) ≤ if p ∈ W then 1 else 0)
    (h3 : (∑ r ∈ W, (r + 1).factorization 3) ≤ 2)
    (hLo : (1000000 : ℚ) / 1125001 ≤ ratio W) :
    (625 : ℚ) / 703 ≤ ratio W := by
  have g : Good W := ⟨hW, hLedger, hLo⟩
  have st0 : State W 2 [] [] 8 :=
    { ndS := List.nodup_nil
      ndO := List.nodup_nil
      sub := by simp
      subO := by simp
      before := by simp
      after := by
        intro r hr
        have hrW := (Finset.mem_sdiff.mp hr).1
        have := (hW r hrW).2.1
        omega
      remBound := by simpa using h3
      openParent := by simp }
  exact tree_sound g 12 2 [] [] 8 certTree st0 cert_ok

end OMA.PrefixCert_H2

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H3_R1.H2 := by
  intro W hW hLedger h3 hLo
  exact OMA.PrefixCert_H2.main_bound W hW hLedger (h3.le) hLo
