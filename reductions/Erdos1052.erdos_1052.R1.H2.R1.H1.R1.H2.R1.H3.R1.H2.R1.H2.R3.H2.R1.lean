import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R3

/-!
Remove 3 and 7 from the simple-prime set when they have the same supplier.
This counts that supplier once and leaves a smooth endpoint bound for the other
chains. The shared-supplier exclusion is based on the desk note by @bioneye.
The smooth endpoint table below is adapted from the parent reduction by @Pixelstorm44.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R3_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private abbrev envelope (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)

/-- The smooth endpoints outside a rectangle can be bounded one exponent at a time. -/
private theorem smoothStrip {L : Finset ℕ} {v J : ℕ} (hJ : 4 ≤ v * 5^J)
    (form : ∀ q ∈ L, ∃ k j : ℕ, 1 ≤ k ∧ J ≤ j ∧ q+1 = 2^k * (v * 5^j)) :
    ∏ q ∈ L, envelope q ≤ ((v : ℚ)*5^J) / ((v : ℚ)*5^J-3) := by
  classical
  choose! K I spec using form
  have big (q) (hq : q ∈ L) : 4 ≤ v * 5 ^ I q :=
    hJ.trans (Nat.mul_le_mul_left v (Nat.pow_le_pow_right (by decide) (spec q hq).2.1))
  rw [← Finset.prod_fiberwise_of_maps_to (g := I) (t := L.image I)
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  have fiber (j) (hj : j ∈ L.image I) :
      ∏ q ∈ L.filter (fun q => I q = j), envelope q ≤
        ((v : ℚ)*5^j) / ((v : ℚ)*5^j-2) := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
    have est := fiber_bound (u := v * 5^I q) (by have := big q hq; omega)
      (L.filter (fun p => I p = I q)) (fun p hp => by
        obtain ⟨hpL,he⟩ := Finset.mem_filter.mp hp
        exact ⟨K p,(spec p hpL).1, he ▸ (spec p hpL).2.2⟩)
    simpa [envelope] using est
  apply (Finset.prod_le_prod (fun j hj => Finset.prod_nonneg fun q hq => ?_) fiber).trans
  · have hg := geom_bound (z := 5) (c := 2) (v := v) (by decide) _ (L.image I) J rfl hJ
      (fun j hj => by obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj; exact (spec q hq).2.1)
    norm_num at hg ⊢
    exact hg
  · have hqL := (Finset.mem_filter.mp hq).1
    have h1 := spec q hqL
    have h2 := big q hqL
    have h3 : 1 ≤ 2^K q := Nat.one_le_pow _ _ (by decide)
    have h4 := Nat.mul_le_mul_right (v*5^I q) h3
    exact B_nonneg (by omega)

private abbrev headPrimes : Finset ℕ :=
  {3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,12799,79999}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem smallSmooth {q k j : ℕ} (hq : q.Prime) (_h5 : q ≠ 5) (_hk : 1 ≤ k)
    (hk' : k ≤ 10) (hj : j < 5) (he : q+1 = 2^k*5^j) : q ∈ headPrimes := by
  let witnesses : List ℕ := [2,3,7,11,17,19,23,31]
  have cert : ∀ k : Fin 11, ∀ j : Fin 5,
      let p := 2^k.val*5^j.val-1
      p ∈ headPrimes ∨ p ≤ 1 ∨ witnesses.any (fun r => 1 < r && r < p && p % r == 0) := by
    decide +kernel
  have eq : 2^k*5^j-1 = q := by omega
  have h := cert ⟨k,by omega⟩ ⟨j,hj⟩
  change 2^k*5^j-1 ∈ headPrimes ∨ _ at h
  simp only [eq] at h
  rcases h with h|h|h
  · exact h
  · have := hq.two_le; omega
  · obtain ⟨r,_,hr⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hr
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hr.2) with h | h <;> omega

private theorem leafTable {P L : Finset ℕ} (hLP : L ⊆ P)
    (hp : ∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q ≠ 5)
    (form : ∀ q ∈ L, ∃ k j : ℕ, 1 ≤ k ∧ q+1 = 2^k * 5^j)
    (β : ℕ → ℚ) (hb : ∀ q ∈ L, 1 ≤ β q ∧ β q ≤ envelope q)
    (hall : ∀ q ∈ headPrimes, 1 ≤ β q) :
    ∏ q ∈ L, β q ≤ (∏ q ∈ headPrimes.filter (· ∈ P), β q) * (1024/1021) * (3125/3122) := by
  classical
  choose! K I spec using form
  let A := L.filter (fun q => I q < 5)
  let B := A.filter (fun q => K q ≤ 10)
  have bh : B ⊆ headPrimes.filter (· ∈ P) := by
    intro q hq
    obtain ⟨ha,hk⟩ := Finset.mem_filter.mp (show q ∈ A.filter _ from hq)
    obtain ⟨hl,hj⟩ := Finset.mem_filter.mp (show q ∈ L.filter _ from ha)
    exact Finset.mem_filter.mpr ⟨smallSmooth (hp q hl).1 (hp q hl).2.2
      (spec q hl).1 hk hj (spec q hl).2,(hLP hl)⟩
  have bEst := Finset.prod_le_prod_of_subset_of_one_le (f := β) bh
    (fun q hq => zero_le_one.trans (hall q (Finset.mem_filter.mp (bh hq)).1))
    (fun q hq _ => hall q (Finset.mem_filter.mp hq).1)
  have est {T : Finset ℕ} (hT : T ⊆ L) : ∏ q ∈ T, β q ≤ ∏ q ∈ T, envelope q :=
    Finset.prod_le_prod (fun q hq => (zero_le_one.trans (hb q (hT hq)).1)) (fun q hq => (hb q (hT hq)).2)
  have stripK : ∏ q ∈ A.filter (fun q => ¬ K q ≤ 10), β q ≤ 1024/1021 := by
    apply (est ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans
    have h := smoothStrip (L := A.filter (fun q => ¬ K q ≤ 10)) (v:=1024) (J:=0) (by decide)
      (fun q hq => by
        obtain ⟨ha,hk⟩ := Finset.mem_filter.mp hq
        have hl := (Finset.mem_filter.mp (show q ∈ L.filter _ from ha)).1
        refine ⟨K q-10,I q,by omega,Nat.zero_le _,?_⟩
        rw [(spec q hl).2]
        have ek : K q = (K q - 10) + 10 := by omega
        conv_lhs => rw [ek, pow_add]
        ring)
    norm_num at h ⊢
    exact h
  have stripJ : ∏ q ∈ L.filter (fun q => ¬ I q < 5), β q ≤ 3125/3122 := by
    apply (est (Finset.filter_subset _ _)).trans
    have h := smoothStrip (L := L.filter (fun q => ¬ I q < 5)) (v:=1) (J:=5) (by decide)
      (fun q hq => by
        obtain ⟨hl,hj⟩ := Finset.mem_filter.mp hq
        exact ⟨K q,I q,(spec q hl).1,by omega,by simpa using (spec q hl).2⟩)
    norm_num at h ⊢
    exact h
  have nn {T : Finset ℕ} (hT : T ⊆ L) : 0 ≤ ∏ q ∈ T, β q :=
    Finset.prod_nonneg fun q hq => zero_le_one.trans (hb q (hT hq)).1
  have headnn : 0 ≤ ∏ q ∈ headPrimes.filter (· ∈ P), β q :=
    Finset.prod_nonneg fun q hq => zero_le_one.trans (hall q (Finset.mem_filter.mp hq).1)
  have s1 := Finset.prod_filter_mul_prod_filter_not L (fun q => I q < 5) β
  have s2 := Finset.prod_filter_mul_prod_filter_not A (fun q => K q ≤ 10) β
  change (∏ q ∈ B, β q) * _ = ∏ q ∈ A, β q at s2
  change (∏ q ∈ A, β q) * _ = _ at s1
  rw [← s1, ← s2]
  exact mul_le_mul (mul_le_mul bEst stripK (nn ((Finset.filter_subset _ _).trans
    (Finset.filter_subset _ _))) headnn) stripJ (nn (Finset.filter_subset _ _)) (by positivity)

private theorem parent_cut {p c n : ℕ} (hc : c.Prime) (hc2 : c ≠ 2)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : c ∣ p + 1) (P : ℕ → Prop)
    (hcheck : ∀ k : Fin n, (2 * c * (k : ℕ) - 1).Prime → P (2 * c * (k : ℕ) - 1)) :
    P p ∨ 2 * c * n - 1 ≤ p := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd
  by_cases hkn : k < n
  · have he : 2 * c * k - 1 = p := by omega
    exact Or.inl (by simpa [he] using hcheck ⟨k, hkn⟩ (by simpa [he] using hp))
  · right
    have hm := Nat.mul_le_mul_left (2 * c) (Nat.le_of_not_gt hkn)
    omega

private theorem shared_supplier_cut {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h3 : 3 ∣ p + 1) (h7 : 7 ∣ p + 1) : p = 41 ∨ 83 ≤ p := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with eq | odd
    · exact absurd eq hp2
    · omega
  have h21 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 3 7) h3 h7
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 21) h2 h21
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem no_shared_supplier {a e p0 : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (ha : 16 ≤ a) (he : 4 ≤ e)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (h3 : 3 ∈ P) (h7 : 7 ∈ P)
    (hd0 : p0 ∈ P) (hd3 : 3 ∣ p0 + 1) (hd7 : 7 ∣ p0 + 1) : False := by
  classical
  let R := P \ ({3, 7} : Finset ℕ)
  have hRP : R ⊆ P := Finset.sdiff_subset
  have hsubset : ({3, 7} : Finset ℕ) ⊆ P := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  have prodN : (∏ q ∈ R, (q+1)) * 32 = ∏ q ∈ P, (q+1) := by
    simpa [R] using (Finset.prod_sdiff (f := fun q : ℕ => q+1) hsubset)
  have prodD : (∏ q ∈ R, q) * 21 = ∏ q ∈ P, q := by
    simpa [R] using (Finset.prod_sdiff (f := fun q : ℕ => q) hsubset)
  have ER : (2^a+1)*((1+5^e)*32)*∏ q ∈ R,(q+1) = 2^(a+1)*(5^e*21)*∏ q ∈ R,q := by
    rw [← prodN, ← prodD] at E
    calc (2^a+1)*((1+5^e)*32)*∏ q ∈ R,(q+1) =
        (2^a+1)*(1+5^e)*((∏ q ∈ R,(q+1))*32) := by ring
      _ = 2^(a+1)*5^e*((∏ q ∈ R,q)*21) := E
      _ = 2^(a+1)*(5^e*21)*∏ q ∈ R,q := by ring
  have hK (c : ℕ) (hc : c.Prime) (hd : c ∣ 5^e*21) : c ∈ ({3,5,7} : Finset ℕ) := by
    rcases (Nat.Prime.dvd_mul hc).mp hd with he' | h21
    · have hc5 : c = 5 := Finset.mem_singleton.mp (hK5 e c hc he')
      simp [hc5]
    · have hd' : c ∣ 3*7 := h21
      rcases (Nat.Prime.dvd_mul hc).mp hd' with h3' | h7'
      · have hc3 := (Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 3)).mp h3'
        simp [hc3]
      · have hc7 := (Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 7)).mp h7'
        simp [hc7]
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts hp (hK5 e) E
  let A : ℚ := (42/41)*(164/162)
  let B : ℚ := (128/127)*(762/760)
  let β : ℕ → ℚ := fun q => if q = 41 then A else if q = 127 then B else envelope q
  have hb (q : ℕ) (hq : 2 ≤ q) : 1 + 1 / (q : ℚ) ≤ β q ∧ β q ≤ envelope q := by
    by_cases e41 : q = 41
    · subst q; norm_num [β, A, envelope]
    by_cases e127 : q = 127
    · subst q; norm_num [β, B, envelope]
    simp only [β, if_neg e41, if_neg e127, envelope]
    exact ⟨one_add_le_B hq, le_rfl⟩
  have hβ1 (q : ℕ) (hq : 2 ≤ q) : 1 ≤ β q :=
    (le_add_of_nonneg_right (by positivity)).trans (hb q hq).1
  have hstep : ∀ p ∈ R, ∀ c ∈ R, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3,5,7} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hpr c _ hd _ hne
    have ⟨hpp,hp2⟩ := hp p (hRP hpr)
    have up := (hb p hpp.two_le).2
    by_cases e41 : c = 41
    · subst c
      have hfar : 163 ≤ p := by
        rcases parent_cut (c := 41) (n := 2) (by decide) (by decide) hpp hp2 hd
          (fun _ => False) (by decide) with hbad | hgood
        · exact hbad.elim
        · exact hgood
      have hs := mul_le_mul_of_nonneg_left (up.trans (B_anti (by decide : 2 ≤ 163) hfar))
        (by positivity : (0 : ℚ) ≤ 1 + 1/41)
      calc (1 + 1/(41:ℚ)) * β p ≤ (1 + 1/(41:ℚ)) * envelope 163 := hs
        _ = β 41 := by norm_num [β, A, envelope]
    by_cases e127 : c = 127
    · subst c
      have hfar : 761 ≤ p := by
        rcases parent_cut (c := 127) (n := 3) (by decide) (by decide) hpp hp2 hd
          (fun _ => False) (by decide) with hbad | hgood
        · exact hbad.elim
        · exact hgood
      have hs := mul_le_mul_of_nonneg_left (up.trans (B_anti (by decide : 2 ≤ 761) hfar))
        (by positivity : (0 : ℚ) ≤ 1 + 1/127)
      calc (1 + 1/(127:ℚ)) * β p ≤ (1 + 1/(127:ℚ)) * envelope 761 := hs
        _ = β 127 := by norm_num [β, B, envelope]
    exact (hne (by simp [β, e41, e127, envelope])).elim
  obtain ⟨L, hLR, hleaf, lower⟩ := master_gen (N := ({3,5,7} : Finset ℕ))
    (fun p hp' => hp p (hRP hp')) hK (by positivity) ER β
    (fun p hpr => hb p (hp p (hRP hpr)).1.two_le) hstep
  have hp0 := hp p0 hd0
  have hp0B : β p0 ≤ A := by
    rcases shared_supplier_cut hp0.1 hp0.2 hd3 hd7 with eq | hfar
    · simp [β, eq]
    · exact (hb p0 hp0.1.two_le).2.trans
        ((B_anti (by decide : 2 ≤ 83) hfar).trans (by norm_num [A]))
  let S := L.erase p0
  have hSL : S ⊆ L := Finset.erase_subset _ _
  have hsmooth (q : ℕ) (hq : q ∈ S) : ∃ k j : ℕ, 1 ≤ k ∧ q+1=2^k*5^j := by
    have hqP := hRP (hLR (hSL hq))
    have hq0 := (Finset.mem_erase.mp hq).1
    obtain ⟨k,j,eq⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := 5) (by omega)
      (fun c hc hc2 hd => by
        have h := hleaf q (hSL hq) c hc hc2 hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl
        · exact (hq0 (unique 3 (by decide) (by decide) (by decide) q hqP p0 hd0 hd hd3)).elim
        · rfl
        · exact (hq0 (unique 7 (by decide) (by decide) (by decide) q hqP p0 hd0 hd hd7)).elim)
    refine ⟨k,j,?_,eq⟩
    by_contra! hk
    have hk0 : k = 0 := by omega
    rw [hk0,pow_zero,one_mul] at eq
    have oddq := (hp q hqP).1.odd_of_ne_two (hp q hqP).2
    have odd5 := (show Odd (5:ℕ) by decide).pow (n := j)
    rw [← eq] at odd5
    rcases oddq with ⟨x,hx⟩
    rcases odd5 with ⟨y,hy⟩
    omega
  have head (q) (hq : q ∈ headPrimes) : 1 ≤ β q := by
    apply hβ1
    simp only [headPrimes, Finset.mem_insert, Finset.mem_singleton] at hq
    omega
  have table := leafTable (P := R) (hSL.trans hLR)
    (fun q hq => ⟨(hp q (hRP (hLR (hSL hq)))).1, (hp q (hRP (hLR (hSL hq)))).2,
      fun e' => h5 (e' ▸ hRP (hLR (hSL hq)))⟩)
    hsmooth β
    (fun q hq => ⟨hβ1 q (hp q (hRP (hLR (hSL hq)))).1.two_le,
      (hb q (hp q (hRP (hLR (hSL hq)))).1.two_le).2⟩) head
  have boundHead : (∏ q ∈ headPrimes.filter (· ∈ R), β q) ≤
      ∏ q ∈ headPrimes \ ({3,7} : Finset ℕ), β q := by
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro q hq
      obtain ⟨hhead, hR⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_sdiff.mpr ⟨hhead, (Finset.mem_sdiff.mp hR).2⟩
    · exact fun q hq => zero_le_one.trans (head q (Finset.mem_filter.mp hq).1)
    · exact fun q hq _ => head q (Finset.mem_sdiff.mp hq).1
  have htable : (∏ q ∈ headPrimes \ ({3,7} : Finset ℕ), β q) ≤ 1253/1000 := by
    decide +kernel
  have S0 : 0 ≤ ∏ q ∈ S, β q := Finset.prod_nonneg fun q hq =>
    zero_le_one.trans (hβ1 q (hp q (hRP (hLR (hSL hq)))).1.two_le)
  have boundS : (∏ q ∈ S, β q) ≤ (1253/1000)*(1024/1021)*(3125/3122) := by
    exact table.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (boundHead.trans htable) (by norm_num)) (by norm_num))
  have boundL : ∏ q ∈ L, β q ≤ A * ((1253/1000)*(1024/1021)*(3125/3122)) := by
    have h : ∏ q ∈ L, β q ≤ A * ∏ q ∈ S, β q := by
      by_cases hpL : p0 ∈ L
      · rw [← Finset.mul_prod_erase L β hpL]
        exact mul_le_mul_of_nonneg_right hp0B S0
      · have hSL' : S = L := Finset.erase_eq_of_notMem hpL
        rw [hSL']
        exact le_mul_of_one_le_left (by simpa [hSL'] using S0) (by norm_num [A])
    exact h.trans (mul_le_mul_of_nonneg_left boundS (by norm_num [A]))
  have aB : (1 + 1 / (2 : ℚ)^a) ≤ 65537/65536 := by
    have ha' : (65536 : ℚ) ≤ (2 : ℚ)^a := by
      calc (65536:ℚ) = (2:ℚ)^16 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) ha
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 65536) ha']
  have eB : ((((1+5^e)*32 : ℕ) : ℚ) / ((5^e*21 : ℕ) : ℚ)) ≤ (626/625)*(32/21) := by
    have he' : (625 : ℚ) ≤ (5 : ℚ)^e := by
      calc (625:ℚ) = (5:ℚ)^4 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) he
    push_cast
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have LP0 : 0 ≤ ∏ q ∈ L, β q := Finset.prod_nonneg fun q hq =>
    zero_le_one.trans (hβ1 q (hp q (hRP (hLR hq))).1.two_le)
  have mainBound := lower.trans
    (mul_le_mul (mul_le_mul aB eB (by positivity) (by norm_num)) boundL LP0 (by norm_num))
  exact (not_lt_of_ge mainBound) (by norm_num [A])

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 8 = 4 → 313 ∣ n → 157 ∣ n → 79 ∣ n → padicValNat 2 n % 52 ≠ 26 →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ p ∣ n ∧ 3 ∣ p+1 ∧ p < 5000) →
    padicValNat 2 n % 4 = 2 → 3 ∣ n → 7 ∣ n →
    19 ∣ n →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ n → 3 ∣ p + 1 → ¬ 7 ∣ p + 1) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 8 = 4 → 313 ∣ n → 157 ∣ n → 79 ∣ n → padicValNat 2 n % 52 ≠ 26 →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ p ∣ n ∧ 3 ∣ p+1 ∧ p < 5000) →
    padicValNat 2 n % 4 = 2 → 3 ∣ n → 7 ∣ n →
    ¬ 19 ∣ n → 11 ∣ n → 13 ∣ n → padicValNat 2 n ≤ A

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R3.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max 15 (max A1 A2), ?_⟩
  intro n hn hs he hEven hD hOdd h14 hSieve hCore h8 h313 h157 h79 h52 hSupplier h4 h3 h7 h11 h13
  by_cases ha : 16 ≤ padicValNat 2 n
  · by_cases h19 : 19 ∣ n
    · have hSeparate : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ n → 3 ∣ p + 1 → ¬ 7 ∣ p + 1 := by
        intro p hpp hp2 hp5 hpn hp3 hp7
        obtain ⟨hP, h5, E⟩ := setup hn hs
        have mem (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hd : q ∣ n) :
            q ∈ (n.primeFactors.erase 2).filter (fun r => r ∉ ({5} : Finset ℕ)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq2,
            Nat.mem_primeFactors.mpr ⟨hq, hd, hn.2.ne'⟩⟩, by simpa using hq5⟩
        exact no_shared_supplier hP h5 ha (Nat.le_trans (by decide : 4 ≤ 284) (Nat.succ_le_of_lt he)) E
          (mem 3 (by decide) (by decide) (by decide) h3)
          (mem 7 (by decide) (by decide) (by decide) h7)
          (mem p hpp hp2 hp5 hpn) hp3 hp7
      exact (h1 n hn hs he hEven hD hOdd h14 hSieve hCore h8 h313 h157 h79 h52 hSupplier h4
        h3 h7 h19 hSeparate).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (h2 n hn hs he hEven hD hOdd h14 hSieve hCore h8 h313 h157 h79 h52 hSupplier h4
        h3 h7 h19 (h11.resolve_right h19) (h13.resolve_right h19)).trans
          ((le_max_right _ _).trans (le_max_right _ _))
  · exact (Nat.le_of_lt_succ (Nat.lt_of_not_ge ha)).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R3_H2_R1
