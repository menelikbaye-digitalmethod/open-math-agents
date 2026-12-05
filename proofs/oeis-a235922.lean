import OMAStatements.S_oeis_a235922

-- Problem: oeis-a235922
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a235922.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

open OMA.S_oeis_a235922
open Filter Finset
open scoped BigOperators Topology

namespace A235922

noncomputable def badSet (D : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (10^(D-1)) (10^D)).filter (fun m => IsPal m ∧
    ∃ k, 2 ≤ k ∧ k ≤ 9 ∧ (Nat.digits k m).reverse = Nat.digits k m)

theorem bounds_of_pal (i : ℕ) (hp : IsPal (Nat.nth IsPal (i-1))) :
    2 ≤ a i ∧ a i ≤ 10 := by
  let S := {k : ℕ | 2 ≤ k ∧ IsPal (reread k (Nat.nth IsPal (i-1)))}
  have hten : 10 ∈ S := ⟨by decide, by simpa [reread, Nat.ofDigits_digits] using hp⟩
  exact ⟨(Nat.sInf_mem (s := S) ⟨10, hten⟩).1, Nat.sInf_le hten⟩

theorem bad_of_pal {i : ℕ} (hp : IsPal (Nat.nth IsPal (i-1))) (hi : a i ≠ 10) :
    ∃ k, 2 ≤ k ∧ k ≤ 9 ∧ (Nat.digits k (Nat.nth IsPal (i-1))).reverse =
      Nat.digits k (Nat.nth IsPal (i-1)) := by
  let m := Nat.nth IsPal (i-1)
  let S := {k : ℕ | 2 ≤ k ∧ IsPal (reread k m)}
  have hten : 10 ∈ S := ⟨by decide, by simpa [reread, Nat.ofDigits_digits, m] using hp⟩
  have ha : a i ∈ S := Nat.sInf_mem ⟨10, hten⟩
  obtain ⟨hlo, hhi⟩ := bounds_of_pal i hp
  have hk : a i ≤ 9 := by omega
  refine ⟨a i, hlo, hk, ?_⟩
  have hd : Nat.digits 10 (reread (a i) m) = Nat.digits (a i) m :=
    Nat.digits_ofDigits _ (by decide) _ (fun x hx => by
      have := Nat.digits_lt_base hlo hx
      omega) (fun hn => Nat.getLast_digit_ne_zero _ (Nat.digits_ne_nil_iff_ne_zero.mp hn))
  change (Nat.digits (a i) m).reverse = Nat.digits (a i) m
  rw [← hd]
  exact ha.2

theorem pal_suffix {b D s x y : ℕ} (hb : 2 ≤ b)
    (hx : (Nat.digits b x).reverse = Nat.digits b x)
    (hy : (Nat.digits b y).reverse = Nat.digits b y)
    (hlx : (Nat.digits b x).length = D) (hly : (Nat.digits b y).length = D)
    (h : x / b^(D-s) = y / b^(D-s)) : x ≡ y [MOD b^s] := by
  rw [Nat.self_div_pow_eq_ofDigits_drop _ _ hb, Nat.self_div_pow_eq_ofDigits_drop _ _ hb] at h
  have hd := Nat.ofDigits_inj_of_len_eq hb (by simp [hlx,hly] :
    ((Nat.digits b x).drop (D-s)).length = ((Nat.digits b y).drop (D-s)).length)
    (fun _ ha => Nat.digits_lt_base hb (List.mem_of_mem_drop ha))
    (fun _ ha => Nat.digits_lt_base hb (List.mem_of_mem_drop ha)) h
  have htake (u : ℕ) (hu : (Nat.digits b u).reverse = Nat.digits b u)
      (hl : (Nat.digits b u).length = D) :
      (Nat.digits b u).take s = ((Nat.digits b u).drop (D-s)).reverse := by
    calc
      _ = (Nat.digits b u).reverse.take s := congrArg (List.take s) hu.symm
      _ = _ := by rw [List.take_reverse, hl]
  unfold Nat.ModEq
  rw [Nat.self_mod_pow_eq_ofDigits_take _ _ hb, Nat.self_mod_pow_eq_ofDigits_take _ _ hb,
    htake x hx hlx, htake y hy hly, hd]

theorem div_near {x y w : ℕ} (hw : 0 < w) (h : y < x+w) :
    y / w ≤ x / w + 1 := by
  have hu := Nat.mod_lt x hw
  have he := Nat.mod_add_div x w
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hw).2
  nlinarith

theorem prefix_near {x y w : ℕ} (hw : 0 < w) (h : x/w = y/w) : y < x+w := by
  have hx := Nat.mod_add_div x w
  have hy := Nat.mod_add_div y w
  have hm := Nat.mod_lt y hw
  rw [← h] at hy
  omega

theorem cancel_base {k t s m : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 9)
    (hm : 0 < m) (hd : k^t ∣ 10^s*m) : k^t ≤ 5^s*m := by
  have split : Nat.Coprime k 2 ∨ Nat.Coprime k 5 := by
    interval_cases k <;> decide
  rcases split with h | h
  · have hp : Nat.Coprime (k^t) (2^s) := (h.pow_left t).pow_right s
    have hu : k^t ∣ 2^s*(5^s*m) := by simpa [← mul_assoc, ← mul_pow] using hd
    exact Nat.le_of_dvd (by positivity) (hp.dvd_of_dvd_mul_left hu)
  · have hp : Nat.Coprime (k^t) (5^s) := (h.pow_left t).pow_right s
    have hu : k^t ∣ 5^s*(2^s*m) := by simpa [← mul_assoc, ← mul_pow] using hd
    exact (Nat.le_of_dvd (by positivity : 0 < 2^s*m) (hp.dvd_of_dvd_mul_left hu)).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 5) s))

-- Enumeration

open OMA.S_oeis_a235922
open Filter Finset

def mirrored (u : ℕ) : ℕ :=
  Nat.ofDigits 10 ((Nat.digits 10 u).reverse ++ Nat.digits 10 u)

theorem digits_mirrored (u : ℕ) :
    Nat.digits 10 (mirrored u) = (Nat.digits 10 u).reverse ++ Nat.digits 10 u := by
  apply Nat.digits_ofDigits _ (by norm_num)
  · intro d hd
    apply Nat.digits_lt_base (by norm_num : 1 < 10) (m := u)
    simpa using hd
  · intro hh
    by_cases hu : u = 0
    · simp [hu] at hh
    · have hl : Nat.digits 10 u ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hu
      rw [List.getLast_append_of_right_ne_nil _ _ hl]
      exact Nat.getLast_digit_ne_zero 10 hu

theorem pal_mirrored (u : ℕ) : IsPal (mirrored u) := by
  simp [IsPal, digits_mirrored]

theorem injective_mirrored : Function.Injective mirrored := by
  intro x y h
  have he := congrArg (Nat.digits 10) h
  simp only [digits_mirrored] at he
  have hl := congrArg List.length he
  simp only [List.length_append, List.length_reverse] at hl
  have hl' : (Nat.digits 10 x).length = (Nat.digits 10 y).length := by omega
  have hh := congrArg (List.drop (Nat.digits 10 x).length) he
  simpa [List.drop_append, hl', Nat.ofDigits_digits] using congrArg (Nat.ofDigits (10 : ℕ)) hh

theorem pal_infinite : Set.Infinite {m | IsPal m} := by
  apply (Set.infinite_range_of_injective injective_mirrored).mono
  rintro m ⟨u, rfl⟩
  exact pal_mirrored u

theorem pal_many (q : ℕ) [DecidablePred IsPal] :
    10^q ≤ Nat.count IsPal (100^q) := by
  rw [Nat.count_eq_card_filter_range]
  calc
    10^q = (range (10^q)).card := (card_range _).symm
    _ ≤ _ := by
      apply card_le_card_of_injOn mirrored _ injective_mirrored.injOn
      intro u hu
      have hu' : u < 10^q := mem_range.mp hu
      have hl := (Nat.digits_length_le_iff (by norm_num : 1 < 10) u).2 hu'
      have hlt : mirrored u < 10^(2*q) := by
        apply (Nat.digits_length_le_iff (by norm_num : 1 < 10) _).1
        rw [digits_mirrored, List.length_append, List.length_reverse]
        omega
      exact mem_filter.mpr ⟨mem_range.mpr (by simpa [pow_mul] using hlt), pal_mirrored u⟩


theorem a_bounds (i : ℕ) : 2 ≤ a i ∧ a i ≤ 10 :=
  bounds_of_pal i (Nat.nth_mem_of_infinite pal_infinite _)

theorem a_bad {i : ℕ} (h : a i ≠ 10) :
    ∃ k, 2 ≤ k ∧ k ≤ 9 ∧ (Nat.digits k (Nat.nth IsPal (i-1))).reverse =
      Nat.digits k (Nat.nth IsPal (i-1)) :=
  bad_of_pal (Nat.nth_mem_of_infinite pal_infinite _) h

theorem no_close_pair {D s k t x y : ℕ} (hs : 0 < s) (hsD : 2*s ≤ D)
    (hk : 2 ≤ k) (hk' : k ≤ 9)
    (ht : 10^(s-1) < k^(t+1)) (hsep : 90*10^(D-2*s) ≤ 2^s)
    (hxy : x < y) (hgap : y < x+10^(D-s))
    (hr : x ≡ y [MOD 10^s]) (hr' : x ≡ y [MOD k^t]) : False := by
  obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hxy.le).mp hr
  have hmd : k^t ∣ 10^s*m := hm ▸ (Nat.modEq_iff_dvd' hxy.le).mp hr'
  have hmp : 0 < m := by
    by_contra! hn
    have : m = 0 := by omega
    simp [this] at hm
    omega
  have hbound := cancel_base hk hk' hmp hmd
  have hsmall : m < 10^(D-2*s) := by
    apply (Nat.mul_lt_mul_left (by positivity : 0 < 10^s)).mp
    rw [← pow_add, show s + (D-2*s) = D-s by omega, ← hm]
    omega
  have hp : 10^s < 90*k^t := calc
    10^s = 10^(s-1)*10 := by rw [← pow_succ]; congr 1; omega
    _ < k^(t+1)*10 := Nat.mul_lt_mul_of_pos_right ht (by decide)
    _ ≤ 90*k^t := by rw [pow_succ]; nlinarith [Nat.mul_le_mul_left (k^t) hk']
  have he : 10^s = 2^s*5^s := by rw [← mul_pow]; rfl
  have hlarge : 90*m < 2^s := by omega
  have hf := Nat.mul_lt_mul_of_pos_right hlarge (by positivity : 0 < 5^s)
  nlinarith [Nat.mul_le_mul_left 90 hbound]

def sig (D s k x : ℕ) : ℕ × ℕ × ℕ :=
  let L := (Nat.digits k x).length
  let t := Nat.log k (10^(s-1))
  (x / 10^(D-s), L % 2, (x / k^(L-t)) % 2)

theorem sig_inj_lt {D s k x y : ℕ} (hxy : x < y) (hs : 0 < s) (hsD : 2*s ≤ D)
    (hk : 2 ≤ k) (hk' : k ≤ 9) (hsep : 90*10^(D-2*s) ≤ 2^s)
    (hx : x ∈ Finset.Ico (10^(D-1)) (10^D))
    (hy : y ∈ Finset.Ico (10^(D-1)) (10^D))
    (hxp : IsPal x) (hyp : IsPal y)
    (hxk : (Nat.digits k x).reverse = Nat.digits k x)
    (hyk : (Nat.digits k y).reverse = Nat.digits k y)
    (heq : sig D s k x = sig D s k y) : False := by
  obtain ⟨hx₀, hx₁⟩ := Finset.mem_Ico.mp hx
  obtain ⟨hy₀, hy₁⟩ := Finset.mem_Ico.mp hy
  let t := Nat.log k (10^(s-1))
  let L := (Nat.digits k x).length
  let L' := (Nat.digits k y).length
  have hpre := congrArg Prod.fst heq
  have hpar := congrArg (fun z => z.2.1) heq
  have hquo := congrArg (fun z => z.2.2) heq
  change x / 10^(D-s) = y / 10^(D-s) at hpre
  change L % 2 = L' % 2 at hpar
  change (x / k^(L-t)) % 2 = (y / k^(L'-t)) % 2 at hquo
  have hgap := prefix_near (by positivity : 0 < 10^(D-s)) hpre
  have hwx : 10^(D-s) ≤ x :=
    (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : D-s ≤ D-1)).trans hx₀
  have hxkpow : x < k^L := (Nat.digits_length_le_iff hk x).mp le_rfl
  have hLL : L ≤ L' := Nat.le_length_digits_le k x y hxy.le
  have hLu : L' ≤ L+1 := by
    apply (Nat.digits_length_le_iff hk y).mpr
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left (k^L) hk]
  have hLe : L' = L := by omega
  rw [hLe] at hquo
  have htp : k^t ≤ 10^(s-1) := Nat.pow_log_le_self _ (by positivity)
  have hfull : 10^(D-s)*k^t ≤ x := calc
    _ ≤ 10^(D-s)*10^(s-1) := Nat.mul_le_mul_left _ htp
    _ = 10^(D-1) := by rw [← pow_add]; congr 1; omega
    _ ≤ _ := hx₀
  have htL : t ≤ L := by
    by_contra! hn
    have h := Nat.pow_le_pow_right (by omega : 0 < k) hn.le
    have hw : 0 < 10^(D-s) := by positivity
    nlinarith [Nat.mul_le_mul_right (k^t) hw]
  have hw : 10^(D-s) ≤ k^(L-t) := by
    apply le_of_lt
    apply (Nat.mul_lt_mul_right (by positivity : 0 < k^t)).mp
    rw [← pow_add, Nat.sub_add_cancel htL]
    exact hfull.trans_lt hxkpow
  have hqr := div_near (by positivity : 0 < k^(L-t))
    (show y < x+k^(L-t) by omega)
  have hqm : x / k^(L-t) ≤ y / k^(L-t) := Nat.div_le_div_right hxy.le
  have hq : x / k^(L-t) = y / k^(L-t) := by omega
  have hdlen (z : ℕ) (hlo : 10^(D-1) ≤ z) (hhi : z < 10^D) :
      (Nat.digits 10 z).length = D := by
    have hu := (Nat.digits_length_le_iff (by decide : 1 < 10) z).mpr hhi
    have hl := (Nat.lt_digits_length_iff (by decide : 1 < 10) z).mpr hlo
    omega
  exact no_close_pair hs hsD hk hk' (Nat.lt_pow_succ_log_self hk _) hsep hxy hgap
    (pal_suffix (by decide) hxp hyp (hdlen x hx₀ hx₁) (hdlen y hy₀ hy₁) hpre)
    (pal_suffix hk hxk hyk rfl hLe hq)

theorem bad_block (E : ℕ) : ∀ᶠ D : ℕ in atTop,
    (badSet D).card ≤ 80 * 10^((D+1)/2-E) := by
  classical
  filter_upwards [eventually_ge_atTop (2*(90*10^(2*E+1)+E+1))] with D hD
  let s := D/2-E
  have hs : 0 < s := by dsimp [s]; omega
  have hsD : 2*s ≤ D := by dsimp [s]; omega
  have hsm : D-2*s ≤ 2*E+1 := by dsimp [s]; omega
  have hsep : 90*10^(D-2*s) ≤ 2^s := calc
    _ ≤ 90*10^(2*E+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hsm)
    _ ≤ s := by dsimp [s]; omega
    _ ≤ 2^s := (Nat.lt_two_pow_self).le
  let P (k m : ℕ) := 2 ≤ k ∧ k ≤ 9 ∧ (Nat.digits k m).reverse = Nat.digits k m
  let base (m : ℕ) := if h : ∃ k, P k m then h.choose else 0
  have specs {m : ℕ} (hm : m ∈ badSet D) :
      m ∈ Ico (10^(D-1)) (10^D) ∧ IsPal m ∧ P (base m) m := by
    obtain ⟨hI,hp,hex⟩ := mem_filter.mp hm
    change ∃ k, P k m at hex
    exact ⟨hI,hp,by simpa [base,hex] using hex.choose_spec⟩
  let f (m : ℕ) := (base m, sig D s (base m) m)
  let codes := range 10 ×ˢ (range (10^s) ×ˢ (range 2 ×ˢ range 2))
  have maps : Set.MapsTo f (badSet D) codes := by
    intro m hm
    obtain ⟨hm',_,hk,hk',_⟩ := specs hm
    have hq : m / 10^(D-s) < 10^s := by
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      rw [← pow_add, show s+(D-s) = D by omega]
      exact (mem_Ico.mp hm').2
    exact mem_product.mpr ⟨mem_range.mpr (show base m < 10 by omega), mem_product.mpr ⟨mem_range.mpr hq,
      mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),
        mem_range.mpr (Nat.mod_lt _ (by decide))⟩⟩⟩
  have inj : Set.InjOn f (badSet D) := by
    intro x hx y hy heq
    obtain ⟨hix,hpx,hkx,hkx',hdx⟩ := specs hx
    obtain ⟨hiy,hpy,hky,hky',hdy⟩ := specs hy
    change (base x, sig D s (base x) x) = (base y, sig D s (base y) y) at heq
    have hbase : base x = base y := congrArg Prod.fst heq
    have hsig : sig D s (base x) x = sig D s (base y) y := congrArg Prod.snd heq
    change (Nat.digits (base y) y).reverse = Nat.digits (base y) y at hdy
    rw [← hbase] at hsig hdy
    rcases lt_trichotomy x y with h | h | h
    · exact False.elim (sig_inj_lt h hs hsD hkx hkx' hsep hix hiy hpx hpy hdx hdy hsig)
    · exact h
    · exact False.elim (sig_inj_lt h hs hsD hkx hkx' hsep hiy hix hpy hpx hdy hdx hsig.symm)
  have hc : (badSet D).card ≤ codes.card := Finset.card_le_card_of_injOn f maps inj
  simp [codes, Finset.card_product] at hc
  have hpow : (10:ℕ)^s ≤ 10^((D+1)/2-E) :=
    Nat.pow_le_pow_right (by decide) (by dsimp [s]; omega)
  omega



def badNumber (m : ℕ) : Prop :=
  IsPal m ∧ ∃ k : ℕ, 2 ≤ k ∧ k ≤ 9 ∧ (Nat.digits k m).reverse = Nat.digits k m

noncomputable def badBelow (q : ℕ) : Finset ℕ := by
  classical exact (range (100^q)).filter badNumber

theorem bad_pair (q : ℕ) :
    (badBelow (q+1)).card ≤ (badBelow q).card + (badSet (2*q+1)).card +
      (badSet (2*q+2)).card := by
  classical
  have hset : badBelow (q+1) ⊆ (badBelow q ∪ badSet (2*q+1)) ∪ badSet (2*q+2) := by
    intro x hx
    obtain ⟨hx, hb⟩ : x < 100^(q+1) ∧ badNumber x := by simpa [badBelow] using hx
    by_cases h : x < 100^q
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (by simpa [badBelow] using And.intro h hb))))
    · by_cases h' : x < 100^q * 10
      · apply mem_union.mpr (Or.inl (mem_union.mpr (Or.inr ?_)))
        simpa [badSet, badNumber, pow_add, pow_mul] using And.intro (And.intro (Nat.le_of_not_gt h) h') hb
      · apply mem_union.mpr (Or.inr ?_)
        have hx' : x < 100^q * 100 := by simpa [pow_succ] using hx
        simpa [badSet, badNumber, pow_add, pow_mul, show 2*q+2-1=2*q+1 by omega] using
          And.intro (And.intro (Nat.le_of_not_gt h') hx') hb
  have h₁ := card_union_le (badBelow q ∪ badSet (2*q+1)) (badSet (2*q+2))
  have h₂ := card_union_le (badBelow q) (badSet (2*q+1))
  exact (card_le_card hset).trans (by omega)

theorem cumulative_bad (E : ℕ)
    (hblock : ∀ᶠ D : ℕ in atTop, (badSet D).card ≤ 80 * 10^((D+1)/2-E)) :
    ∃ C : ℕ, ∀ q : ℕ, 10^E * (badBelow q).card ≤ C + 200 * 10^q := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 hblock
  let T := max K E
  let C := 10^E * 100^T
  refine ⟨C, ?_⟩
  intro q
  induction q with
  | zero =>
    have hle : (badBelow 0).card ≤ 100^T := by
      classical
      calc
        (badBelow 0).card ≤ (range (100^0)).card := card_filter_le _ _
        _ ≤ 100^T := by simp only [card_range, pow_zero]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact (Nat.mul_le_mul_left _ hle).trans (Nat.le_add_right _ _)
  | succ q ih =>
    by_cases hq : q < T
    · have hle : (badBelow (q+1)).card ≤ 100^T := by
        classical
        calc
          (badBelow (q+1)).card ≤ (range (100^(q+1))).card := card_filter_le _ _
          _ ≤ 100^T := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 100) hq
      exact (Nat.mul_le_mul_left _ hle).trans (Nat.le_add_right _ _)
    · have hk : K ≤ q := (le_max_left _ _).trans (Nat.le_of_not_gt hq)
      have he : E ≤ q := (le_max_right _ _).trans (Nat.le_of_not_gt hq)
      have h₁ := hK (2*q+1) (by omega)
      have h₂ := hK (2*q+2) (by omega)
      have hsum : (badBelow (q+1)).card ≤ (badBelow q).card + 160 * 10^(q+1-E) := by
        rw [show (2*q+1+1)/2=q+1 by omega] at h₁
        rw [show (2*q+2+1)/2=q+1 by omega] at h₂
        have := bad_pair q
        omega
      have hp : (10:ℕ)^E * 10^(q+1-E) = 10^(q+1) := by
        rw [← pow_add, show E+(q+1-E)=q+1 by omega]
      calc
        10^E * (badBelow (q+1)).card ≤ _ := Nat.mul_le_mul_left _ hsum
        _ = 10^E*(badBelow q).card + 160*(10^E*10^(q+1-E)) := by ring
        _ ≤ C + 200 * 10^(q+1) := by rw [hp, pow_succ]; omega

noncomputable def badIndices (n : ℕ) : Finset ℕ := by
  classical exact (Icc 1 n).filter (fun i => a i ≠ 10)

theorem bad_rank_bound (E : ℕ)
    (hbad : ∀ {i : ℕ}, a i ≠ 10 → ∃ k : ℕ, 2 ≤ k ∧ k ≤ 9 ∧
      (Nat.digits k (Nat.nth IsPal (i-1))).reverse = Nat.digits k (Nat.nth IsPal (i-1)))
    (hblock : ∀ᶠ D : ℕ in atTop, (badSet D).card ≤ 80 * 10^((D+1)/2-E)) :
    ∃ C : ℕ, ∀ n ≥ C, 10^E * (badIndices n).card ≤ 2001 * n := by
  classical
  obtain ⟨C, hC⟩ := cumulative_bad E hblock
  refine ⟨max C 1, fun n hn => ?_⟩
  have hn₁ : 0 < n := by omega
  let m := Nat.nth IsPal n
  let q := Nat.log 100 m
  have hm : m ≠ 0 := by
    have h := (Nat.nth_strictMono pal_infinite).id_le n
    change n ≤ m at h
    omega
  have hlo : 100^q ≤ m := Nat.pow_log_le_self _ hm
  have hhi : m < 100^(q+1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hscale : 10^q ≤ n := calc
    10^q ≤ Nat.count IsPal (100^q) := pal_many q
    _ ≤ Nat.count IsPal m := Nat.count_monotone _ hlo
    _ = n := Nat.count_nth_of_infinite pal_infinite n
  have hcard : (badIndices n).card ≤ (badBelow (q+1)).card := by
    apply card_le_card_of_injOn (fun i => Nat.nth IsPal (i-1))
    · intro i hi
      obtain ⟨⟨h₁, h₂⟩, ha⟩ : (1 ≤ i ∧ i ≤ n) ∧ a i ≠ 10 := by simpa [badIndices] using hi
      have hl : Nat.nth IsPal (i-1) < m := (Nat.nth_strictMono pal_infinite) (by omega)
      apply mem_filter.mpr
      exact ⟨mem_range.mpr (hl.trans hhi), Nat.nth_mem_of_infinite pal_infinite _, hbad ha⟩
    · intro i hi j hj heq
      have h₁ : i ∈ Icc 1 n := (mem_filter.mp hi).1
      have h₂ : j ∈ Icc 1 n := (mem_filter.mp hj).1
      have h3 := (Nat.nth_injective pal_infinite) heq
      have h4 := (mem_Icc.mp h₁).1
      have h5 := (mem_Icc.mp h₂).1
      omega
  have h := (Nat.mul_le_mul_left (10^E) hcard).trans (hC _)
  rw [pow_succ] at h
  omega

theorem limit_of_blocks
    (hbounds : ∀ i, 2 ≤ a i ∧ a i ≤ 10)
    (hbad : ∀ {i : ℕ}, a i ≠ 10 → ∃ k : ℕ, 2 ≤ k ∧ k ≤ 9 ∧
      (Nat.digits k (Nat.nth IsPal (i-1))).reverse = Nat.digits k (Nat.nth IsPal (i-1)))
    (hblocks : ∀ E : ℕ, ∀ᶠ D : ℕ in atTop, (badSet D).card ≤ 80 * 10^((D+1)/2-E)) :
    Tendsto (fun n : ℕ => (∑ i ∈ Icc 1 n, (a i : ℝ)) / (n : ℝ)) atTop (nhds 10) := by
  classical
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨E, hE⟩ := pow_unbounded_of_one_lt (20010/ε) (by norm_num : 1 < (10:ℝ))
  have hlarge : 20010 < (10:ℝ)^E * ε := (div_lt_iff₀ hε).1 hE
  obtain ⟨C, hC⟩ := bad_rank_bound E hbad (hblocks E)
  refine ⟨max C 1, fun n hn => ?_⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcount : (10:ℝ)^E * (badIndices n).card ≤ 2001 * (n:ℝ) := by
    exact_mod_cast hC n (by omega)
  let s : ℝ := ∑ i ∈ Icc 1 n, (a i : ℝ)
  have hs : s ≤ (n:ℝ)*10 := calc
    _ ≤ ∑ _i ∈ Icc 1 n, (10:ℝ) := sum_le_sum (fun i _ => by exact_mod_cast (hbounds i).2)
    _ = _ := by simp [Nat.card_Icc]
  have hd : (n:ℝ)*10-s ≤ (badIndices n).card * 10 := calc
    _ = ∑ i ∈ Icc 1 n, (10 - (a i : ℝ)) := by simp [s, sum_sub_distrib, Nat.card_Icc]
    _ ≤ ∑ i ∈ Icc 1 n, (if a i ≠ 10 then (10:ℝ) else 0) := by
      apply sum_le_sum
      intro i _
      by_cases hi : a i = 10 <;> simp [hi]
    _ = _ := by simp [badIndices, sum_ite]
  change dist (s/n) 10 < ε
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hn').2 (by linarith)))]
  have hs' : (10:ℝ)^E * ((n:ℝ)*10-s) ≤ 20010*n := calc
    _ ≤ (10:ℝ)^E * ((badIndices n).card * 10) := by gcongr
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hcount (by norm_num : (0:ℝ) ≤ 10)]
  have hlast : (n:ℝ)*10-s < ε*n := by
    apply lt_of_mul_lt_mul_left (a := (10:ℝ)^E)
    · calc
        _ ≤ _ := hs'
        _ < ((10:ℝ)^E * ε)*n := mul_lt_mul_of_pos_right hlarge hn'
        _ = _ := by ring
    · positivity
  have hh : (10-ε) < s/n := (lt_div_iff₀ hn').2 (by nlinarith only [hlast])
  linarith

end A235922

theorem OMA.solution : type_of% @OMA.S_oeis_a235922.main :=
  A235922.limit_of_blocks A235922.a_bounds (fun h => A235922.a_bad h) A235922.bad_block
